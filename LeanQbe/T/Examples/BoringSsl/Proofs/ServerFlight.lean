/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec
public import LeanQbe.T.Examples.BoringSsl.Types
public import LeanQbe.T.Examples.BoringSsl.ServerHandshake
public import LeanQbe.T.Examples.BoringSsl.FullMod
public import LeanQbe.T.Examples.BoringSsl.Proofs.Base
public import LeanQbe.T.Examples.BoringSsl.Proofs.ServerHandshake
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# BoringSSL TLS 1.3 Server Flight, ClientFinished & FSM (`Proofs/ServerFlight`)

Companion module to `Proofs/ServerHandshake` completing FrameCalc V2.9 verification (`<= std3`,
`0` ISA imports, pure `framecalc`) of `ServerHandshake.lean` (`ssl/tls13_server.cc`):
1. Exact ServerHello / HRR record emission (`bssl_emit_tls13_sh_rec_wp`) for X25519 & P-256.
2. `srv_send_hrr_wp`, `srv_install_hs_keys_wp`, `srv_install_app_write_wp`, and
   `bssl_srv_send_flight_wp` (ECDHE, key schedule via `.callInd`, single-CCS, sealed flight).
3. Critical RFC 8446 §7.1 `srv_fin_verify_and_switch_wp` (constant-time ClientFinished MAC,
   transcript update strictly BEFORE `bssl_tls13_derive_resumption_secret`, `.callInd` read-key
   switch, and zeroization of all 5 ephemeral secret buffers).
4. `bssl_tls13_server_fin_step_{dead,done,ccs,step}_wp` and top-level
   `bssl_tls13_server_step_{dead,done,step}_wp` refining `Spec.tls13ServerStep`.
5. Concrete non-vacuous witnesses (`*_nonvacuous`) and `#assert_std3` audits.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.ServerFlight

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native LeanQbe.T.SemExt
open LeanQbe.T.Examples.BoringSsl.Spec LeanQbe.T.Examples.BoringSsl.Types
open LeanQbe.T.Examples.BoringSsl.ServerHandshake LeanQbe.T.Examples.BoringSsl.FullMod
open LeanQbe.T.Examples.BoringSsl.Proofs.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.ServerHandshake
open scoped LeanQbe.T.FC

public section

attribute [local grind =] u16BeBytes_length u24BeBytes_length

/-! ## 1. Byte-List Bridges, Disjointness & ServerHello / HRR Emission -/

private theorem bytes_split_n (p : BitVec 64) (bs : List UInt8) (k : Nat)
    (hk : k ≤ bs.length) (hmax : bs.length ≤ 2 ^ 64) :
    bytes p bs = (bytes p (bs.take k) ⋆ bytes (p + BitVec.ofNat 64 k) (bs.drop k)) := by
  change Eq (bs.At p) = _
  conv => lhs; rw [← List.take_append_drop k bs]
  rw [Mem.At_append_sep _ _ _ (by simp [List.length_take, List.length_drop]; omega),
      List.length_take_of_le hk]; rfl

public theorem bytes_append_eq (p : BitVec 64) (a b : List UInt8)
    (hmax : a.length + b.length ≤ 2 ^ 64) :
    (bytes p a ⋆ bytes (p + BitVec.ofNat 64 a.length) b) = bytes p (a ++ b) := by
  change _ = Eq ((a ++ b).At p)
  rw [Mem.At_append_sep a b p hmax]; rfl

private theorem bytes_cell1 (p : BitVec 64) (b : UInt8) :
    cell (t := i8) p b.toBitVec = bytes p [b] :=
  (byte_At_eq_cell_i8 p b).symm

@[expose] public def bytesList (p : BitVec 64) : List (List UInt8) → (Mem 64 → Prop)
  | [] => emp
  | a :: tl => bytes p a ⋆ bytesList (p + BitVec.ofNat 64 a.length) tl

public theorem bytesList_eq (p : BitVec 64) (ls : List (List UInt8))
    (h : ls.flatten.length ≤ 2 ^ 64) : bytesList p ls = bytes p ls.flatten := by
  induction ls generalizing p with
  | nil => exact (FC.bytes_nil p).symm
  | cons a tl ih =>
    simp only [bytesList, List.flatten_cons, List.length_append] at h ⊢
    rw [ih (p + BitVec.ofNat 64 a.length) (by omega), bytes_append_eq p a tl.flatten h]

private theorem sh_and_hrr (sidLen : Nat) (hsid : sidLen ≤ 32) (isHrr : Bool) :
    (BitVec.ofNat 64 sidLen ||| (if isHrr then 0x100#64 else 0#64)) &&& 0xff#64 =
      BitVec.ofNat 64 sidLen ∧
    BitVec.setWidth 8
      (((BitVec.ofNat 64 sidLen ||| (if isHrr then 0x100#64 else 0#64)) >>>
        (BitVec.toNat (BitVec.signExtend 64 8#32) % 64)) &&& 1#64) =
      (if isHrr then 1#8 else 0#8) := by
  have h255 : ∀ i, (255 : Nat).testBit i = decide (i < 8) := fun i => by
    rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  have h256 : ∀ k, k < 8 → (256 : Nat).testBit k = false := fun k hk => by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_two_pow]; simp [show 8 ≠ k by omega]
  have h1 : ∀ k, k ≠ 0 → (1 : Nat).testBit k = false := fun k hk => by
    rw [show (1 : Nat) = 2 ^ 0 from rfl, Nat.testBit_two_pow]; simp [Ne.symm hk]
  refine ⟨BitVec.eq_of_getLsbD_eq fun i hi => ?_, BitVec.eq_of_getLsbD_eq fun i hi => ?_⟩
  · cases isHrr <;> simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ofNat,
      hi, decide_true, Bool.true_and, ↓reduceIte, h255]
    · by_cases h8 : i < 8
      · simp [h8]
      · simp [h8, Nat.testBit_lt_two_pow (show sidLen < 2 ^ i by
          have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega); omega)]
    · by_cases h8 : i < 8
      · simp [h8, h256 i h8]
      · simp [h8, Nat.testBit_lt_two_pow (show sidLen < 2 ^ i by
          have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega); omega)]
  · rw [show BitVec.toNat (BitVec.signExtend 64 8#32) % 64 = 8 from by decide]
    cases isHrr <;> simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_ofNat,
      hi, decide_true, Bool.true_and, ↓reduceIte, show i < 64 by omega, show 8 + i < 64 by omega]
    · by_cases h0 : i = 0
      · subst h0; simp [Nat.testBit_lt_two_pow (show sidLen < 2 ^ 8 by omega)]
      · simp [h1 i h0]
    · by_cases h0 : i = 0
      · subst h0; simp [Nat.testBit_lt_two_pow (show sidLen < 2 ^ 8 by omega),
          show (256 : Nat).testBit 8 = true by decide]
      · simp [h1 i h0]

private def regionList (p : BitVec 64) : List Nat → (Mem 64 → Prop)
  | [] => emp
  | k :: ks => region p k ⋆ regionList (p + BitVec.ofNat 64 k) ks

private theorem regionList_eq (p : BitVec 64) (ks : List Nat) (h : ks.sum ≤ 2 ^ 64) :
    regionList p ks = region p ks.sum := by
  induction ks generalizing p with
  | nil => exact region_zero.symm
  | cons k ks ih =>
    simp only [regionList, List.sum_cons] at h ⊢
    rw [ih (p + BitVec.ofNat 64 k) (by omega), ← region_split h]

public theorem wpRoInd_intro_disj {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {e : Expr Val Cont rs} {m : Mem 64}
    (h : m.inter ro.mem = ∅) (k : m.inter ro.mem = ∅ → wpRoInd ro Γ Ψ Q X e m) :
    wpRoInd ro Γ Ψ Q X e m := k h

private theorem sh_body64_eq (sidLen k : Nat) :
    40#64 + BitVec.ofNat 64 sidLen + BitVec.ofNat 64 k = BitVec.ofNat 64 (40 + sidLen + k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]

private theorem sh_sid8_eq (sidLen : Nat) (hsid : sidLen ≤ 32) :
    BitVec.setWidth 8 (BitVec.ofNat 64 sidLen) = (UInt8.ofNat sidLen).toBitVec := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : sidLen < 256)]

private theorem sh_tail_norm (p : BitVec 64) (sidLen k : Nat) (hsid : sidLen ≤ 32) :
    (BitVec.setWidth 8 (BitVec.ofNat 64 sidLen) = (UInt8.ofNat sidLen).toBitVec) ∧
    (40#64 + BitVec.ofNat 64 sidLen + BitVec.ofNat 64 k = BitVec.ofNat 64 (40 + sidLen + k)) ∧
    (p + 5#64 + (4#64 + BitVec.ofNat 64 (40 + sidLen + k)) =
      p + BitVec.ofNat 64 (5 + (4 + (40 + sidLen + k)))) ∧
    (BitVec.setWidth 16 (4#64 + BitVec.ofNat 64 (40 + sidLen + k)) =
      BitVec.ofNat 16 (4 + (40 + sidLen + k))) := by
  refine ⟨sh_sid8_eq sidLen hsid, sh_body64_eq sidLen k, ?_, ?_⟩
  · simp only [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.add_mod_mod, Nat.mod_add_mod]
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 16 ∣ 2 ^ 64)]

private theorem cell_i8_eq_bytes (p : BitVec 64) (v : BitVec 8) :
    cell (t := i8) p v = bytes p [UInt8.ofBitVec v] := by
  have h : v = (UInt8.ofBitVec v).toBitVec := rfl
  rw [h, bytes_cell1]

private theorem step1_bytes (p : BitVec 64) (bs : List UInt8) (h1 : 1 ≤ bs.length)
    (hm : bs.length ≤ 2 ^ 64) :
    ∃ (b : UInt8) (tl : List UInt8), tl.length = bs.length - 1 ∧
      bytes p bs = (cell (t := i8) p b.toBitVec ⋆ bytes (p + 1#64) tl) := by
  match bs, h1 with
  | b :: tl, _ => exact ⟨b, tl, rfl, bytes_cons_eq_cell_i8 p b tl (by simp at hm; omega)⟩

private theorem stepN_bytes (p : BitVec 64) (bs : List UInt8) (k : Nat)
    (hk : k ≤ bs.length) (hm : bs.length ≤ 2 ^ 64) :
    ∃ (a tl : List UInt8), a.length = k ∧ tl.length = bs.length - k ∧
      bytes p bs = (bytes p a ⋆ bytes (p + BitVec.ofNat 64 k) tl) :=
  ⟨bs.take k, bs.drop k, List.length_take_of_le hk, List.length_drop, bytes_split_n p bs k hk hm⟩

private def shPrefBytes (msgLen : BitVec 16) (bodyLen : BitVec 64) (rand32 sid : List UInt8) :
    List UInt8 :=
  [22, 3, 3] ++ u16BeBytes msgLen ++ [2] ++ u24BeBytes bodyLen ++ [3, 3] ++
    rand32 ++ [UInt8.ofNat sid.length] ++ sid

private theorem shPrefBytes_length (msgLen : BitVec 16) (bodyLen : BitVec 64)
    (rand32 sid : List UInt8) (hrand : rand32.length = 32) :
    (shPrefBytes msgLen bodyLen rand32 sid).length = 44 + sid.length := by
  simp [shPrefBytes, u16BeBytes, u24BeBytes, hrand]; omega

private theorem sh_split_phase1 (p : BitVec 64) (oldOut : List UInt8) (sidLen sufLen : Nat)
    (hsid : sidLen ≤ 32) (hsuf : sufLen ≤ 100) (hLen : oldOut.length = 44 + sidLen + sufLen) :
    ∃ (b0 b1 b2 b4 b6 b7 b9 : UInt8) (o3 o5 o8 o10 oSuf : List UInt8),
      o3.length = 2 ∧ o5.length = 3 ∧ o8.length = 32 ∧ o10.length = sidLen ∧
      oSuf.length = sufLen ∧
      bytes p oldOut =
        (cell (t := i8) p b0.toBitVec ⋆ (cell (t := i8) (p + 1#64) b1.toBitVec ⋆
         (cell (t := i8) (p + 2#64) b2.toBitVec ⋆ (bytes (p + 3#64) o3 ⋆
         (cell (t := i8) (p + 5#64) b4.toBitVec ⋆ (bytes (p + 6#64) o5 ⋆
         (cell (t := i8) (p + 9#64) b6.toBitVec ⋆ (cell (t := i8) (p + 10#64) b7.toBitVec ⋆
         (bytes (p + 11#64) o8 ⋆ (cell (t := i8) (p + 43#64) b9.toBitVec ⋆
         (bytes (p + 44#64) o10 ⋆ bytes (p + 44#64 + BitVec.ofNat 64 sidLen) oSuf))))))))))) := by
  obtain ⟨b0, r1, hr1, h0⟩ := step1_bytes p oldOut (by omega) (by omega)
  obtain ⟨b1, r2, hr2, h1⟩ := step1_bytes _ r1 (by omega) (by omega)
  obtain ⟨b2, r3, hr3, h2⟩ := step1_bytes _ r2 (by omega) (by omega)
  obtain ⟨o3, r4, ho3, hr4, h3⟩ := stepN_bytes _ r3 2 (by omega) (by omega)
  obtain ⟨b4, r5, hr5, h4⟩ := step1_bytes _ r4 (by omega) (by omega)
  obtain ⟨o5, r6, ho5, hr6, h5⟩ := stepN_bytes _ r5 3 (by omega) (by omega)
  obtain ⟨b6, r7, hr7, h6⟩ := step1_bytes _ r6 (by omega) (by omega)
  obtain ⟨b7, r8, hr8, h7⟩ := step1_bytes _ r7 (by omega) (by omega)
  obtain ⟨o8, r9, ho8, hr9, h8⟩ := stepN_bytes _ r8 32 (by omega) (by omega)
  obtain ⟨b9, r10, hr10, h9⟩ := step1_bytes _ r9 (by omega) (by omega)
  obtain ⟨o10, r11, ho10, hr11, h10⟩ := stepN_bytes _ r10 sidLen (by omega) (by omega)
  refine ⟨b0, b1, b2, b4, b6, b7, b9, o3, o5, o8, o10, r11, ho3, ho5, ho8, ho10, by omega, ?_⟩
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  simp only [BitVec.add_assoc,
    show (1#64 : BitVec 64) + 1#64 = 2#64 from rfl, show (2#64 : BitVec 64) + 1#64 = 3#64 from rfl,
    show (3#64 : BitVec 64) + 2#64 = 5#64 from rfl, show (5#64 : BitVec 64) + 1#64 = 6#64 from rfl,
    show (6#64 : BitVec 64) + 3#64 = 9#64 from rfl, show (9#64 : BitVec 64) + 1#64 = 10#64 from rfl,
    show (10#64 : BitVec 64) + 1#64 = 11#64 from rfl,
    show (11#64 : BitVec 64) + 32#64 = 43#64 from rfl,
    show (43#64 : BitVec 64) + 1#64 = 44#64 from rfl]

private theorem sh_region_phase1 (p : BitVec 64) (sidLen sufLen : Nat)
    (hsid : sidLen ≤ 32) (hsuf : sufLen ≤ 100) :
    region p (44 + sidLen + sufLen) =
      regionList p [1, 1, 1, 2, 1, 3, 1, 1, 32, 1, sidLen, sufLen] := by
  have hsum : ([1, 1, 1, 2, 1, 3, 1, 1, 32, 1, sidLen, sufLen] : List Nat).sum =
      44 + sidLen + sufLen := by simp only [List.sum_cons, List.sum_nil]; omega
  rw [← hsum]; exact (regionList_eq p _ (by omega)).symm

private theorem sh_split_phase2_sh (p : BitVec 64) (bs : List UInt8) (ksLen : Nat)
    (hks : ksLen ≤ 65) (hLen : bs.length = 19 + ksLen) :
    ∃ (b12 : UInt8) (o11 o13 o14 o15 o16 o17 t0 t1 t2 t3 : List UInt8),
      o11.length = 2 ∧ o13.length = 2 ∧ o14.length = 2 ∧ o15.length = 2 ∧ o16.length = 2 ∧
      o17.length = 2 ∧ t0.length = 2 ∧ t1.length = 2 ∧ t2.length = 2 ∧ t3.length = ksLen ∧
      bytes p bs =
        (bytes p o11 ⋆ (cell (t := i8) (p + 2#64) b12.toBitVec ⋆ (bytes (p + 3#64) o13 ⋆
         (bytes (p + 5#64) o14 ⋆ (bytes (p + 7#64) o15 ⋆ (bytes (p + 9#64) o16 ⋆
         (bytes (p + 11#64) o17 ⋆ (bytes (p + 13#64) t0 ⋆ (bytes (p + 15#64) t1 ⋆
         (bytes (p + 17#64) t2 ⋆ bytes (p + 19#64) t3)))))))))) := by
  obtain ⟨o11, r1, ho11, hr1, h0⟩ := stepN_bytes p bs 2 (by omega) (by omega)
  obtain ⟨b12, r2, hr2, h1⟩ := step1_bytes _ r1 (by omega) (by omega)
  obtain ⟨o13, r3, ho13, hr3, h2⟩ := stepN_bytes _ r2 2 (by omega) (by omega)
  obtain ⟨o14, r4, ho14, hr4, h3⟩ := stepN_bytes _ r3 2 (by omega) (by omega)
  obtain ⟨o15, r5, ho15, hr5, h4⟩ := stepN_bytes _ r4 2 (by omega) (by omega)
  obtain ⟨o16, r6, ho16, hr6, h5⟩ := stepN_bytes _ r5 2 (by omega) (by omega)
  obtain ⟨o17, r7, ho17, hr7, h6⟩ := stepN_bytes _ r6 2 (by omega) (by omega)
  obtain ⟨t0, r8, ht0, hr8, h7⟩ := stepN_bytes _ r7 2 (by omega) (by omega)
  obtain ⟨t1, r9, ht1, hr9, h8⟩ := stepN_bytes _ r8 2 (by omega) (by omega)
  obtain ⟨t2, r10, ht2, hr10, h9⟩ := stepN_bytes _ r9 2 (by omega) (by omega)
  refine ⟨b12, o11, o13, o14, o15, o16, o17, t0, t1, t2, r10,
    ho11, ho13, ho14, ho15, ho16, ho17, ht0, ht1, ht2, by omega, ?_⟩
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  simp only [BitVec.add_assoc,
    show (2#64 : BitVec 64) + 1#64 = 3#64 from rfl, show (3#64 : BitVec 64) + 2#64 = 5#64 from rfl,
    show (5#64 : BitVec 64) + 2#64 = 7#64 from rfl, show (7#64 : BitVec 64) + 2#64 = 9#64 from rfl,
    show (9#64 : BitVec 64) + 2#64 = 11#64 from rfl,
    show (11#64 : BitVec 64) + 2#64 = 13#64 from rfl,
    show (13#64 : BitVec 64) + 2#64 = 15#64 from rfl,
    show (15#64 : BitVec 64) + 2#64 = 17#64 from rfl,
    show (17#64 : BitVec 64) + 2#64 = 19#64 from rfl]

private theorem sh_split_phase2_hrr (p : BitVec 64) (bs : List UInt8) (hLen : bs.length = 17) :
    ∃ (b12 : UInt8) (o11 o13 o14 o15 o16 o17 t0 t1 : List UInt8),
      o11.length = 2 ∧ o13.length = 2 ∧ o14.length = 2 ∧ o15.length = 2 ∧
      o16.length = 2 ∧ o17.length = 2 ∧ t0.length = 2 ∧ t1.length = 2 ∧
      bytes p bs =
        (bytes p o11 ⋆ (cell (t := i8) (p + 2#64) b12.toBitVec ⋆ (bytes (p + 3#64) o13 ⋆
         (bytes (p + 5#64) o14 ⋆ (bytes (p + 7#64) o15 ⋆ (bytes (p + 9#64) o16 ⋆
         (bytes (p + 11#64) o17 ⋆ (bytes (p + 13#64) t0 ⋆ bytes (p + 15#64) t1)))))))) := by
  obtain ⟨o11, r1, ho11, hr1, h0⟩ := stepN_bytes p bs 2 (by omega) (by omega)
  obtain ⟨b12, r2, hr2, h1⟩ := step1_bytes _ r1 (by omega) (by omega)
  obtain ⟨o13, r3, ho13, hr3, h2⟩ := stepN_bytes _ r2 2 (by omega) (by omega)
  obtain ⟨o14, r4, ho14, hr4, h3⟩ := stepN_bytes _ r3 2 (by omega) (by omega)
  obtain ⟨o15, r5, ho15, hr5, h4⟩ := stepN_bytes _ r4 2 (by omega) (by omega)
  obtain ⟨o16, r6, ho16, hr6, h5⟩ := stepN_bytes _ r5 2 (by omega) (by omega)
  obtain ⟨o17, r7, ho17, hr7, h6⟩ := stepN_bytes _ r6 2 (by omega) (by omega)
  obtain ⟨t0, r8, ht0, hr8, h7⟩ := stepN_bytes _ r7 2 (by omega) (by omega)
  refine ⟨b12, o11, o13, o14, o15, o16, o17, t0, r8,
    ho11, ho13, ho14, ho15, ho16, ho17, ht0, by omega, ?_⟩
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [BitVec.add_assoc,
    show (2#64 : BitVec 64) + 1#64 = 3#64 from rfl, show (3#64 : BitVec 64) + 2#64 = 5#64 from rfl,
    show (5#64 : BitVec 64) + 2#64 = 7#64 from rfl, show (7#64 : BitVec 64) + 2#64 = 9#64 from rfl,
    show (9#64 : BitVec 64) + 2#64 = 11#64 from rfl,
    show (11#64 : BitVec 64) + 2#64 = 13#64 from rfl,
    show (13#64 : BitVec 64) + 2#64 = 15#64 from rfl]

private theorem sh_pack_phase1_eq (p : BitVec 64) (msgLen : BitVec 16) (bodyLen : BitVec 64)
    (rand32 sid : List UInt8) (hrand : rand32.length = 32) (hsid : sid.length ≤ 32) :
    bytesList p [[22], [3], [3], u16BeBytes msgLen, [2], u24BeBytes bodyLen,
      [3], [3], rand32, [UInt8.ofNat sid.length], sid] =
      bytes p (shPrefBytes msgLen bodyLen rand32 sid) := by
  have hfl : ([[22], [3], [3], u16BeBytes msgLen, [2], u24BeBytes bodyLen,
      [3], [3], rand32, [UInt8.ofNat sid.length], sid] : List (List UInt8)).flatten =
      shPrefBytes msgLen bodyLen rand32 sid := by simp [shPrefBytes, List.append_assoc]
  rw [← hfl]; exact bytesList_eq p _ (by rw [hfl, shPrefBytes_length _ _ _ _ hrand]; omega)

private theorem sh_pack_phase1_cells (p : BitVec 64) (msgLen : BitVec 16) (bodyLen : BitVec 64)
    (rand32 sid : List UInt8) (hrand : rand32.length = 32) (hsid : sid.length ≤ 32) :
    (cell (t := i8) p 22#8 ⋆ cell (t := i8) (p + 1#64) 3#8 ⋆ cell (t := i8) (p + 2#64) 3#8 ⋆
     bytes (p + 3#64) (u16BeBytes msgLen) ⋆ cell (t := i8) (p + 5#64) 2#8 ⋆
     bytes (p + 6#64) (u24BeBytes bodyLen) ⋆ cell (t := i8) (p + 9#64) 3#8 ⋆
     cell (t := i8) (p + 10#64) 3#8 ⋆ bytes (p + 11#64) rand32 ⋆
     cell (t := i8) (p + 43#64) (UInt8.ofNat sid.length).toBitVec ⋆ bytes (p + 44#64) sid) =
      bytes p (shPrefBytes msgLen bodyLen rand32 sid) := by
  rw [← sh_pack_phase1_eq p msgLen bodyLen rand32 sid hrand hsid]
  dsimp only [bytesList]
  simp only [u16BeBytes_length, u24BeBytes_length, hrand, List.length_singleton, cell_i8_eq_bytes,
    BitVec.add_assoc, sep_emp, sep_assoc,
    show (1#64 : BitVec 64) + 1#64 = 2#64 from rfl, show (2#64 : BitVec 64) + 1#64 = 3#64 from rfl,
    show (3#64 : BitVec 64) + 2#64 = 5#64 from rfl, show (5#64 : BitVec 64) + 1#64 = 6#64 from rfl,
    show (6#64 : BitVec 64) + 3#64 = 9#64 from rfl, show (9#64 : BitVec 64) + 1#64 = 10#64 from rfl,
    show (10#64 : BitVec 64) + 1#64 = 11#64 from rfl,
    show (11#64 : BitVec 64) + 32#64 = 43#64 from rfl,
    show (43#64 : BitVec 64) + 1#64 = 44#64 from rfl]
  rfl

private theorem sh_emit_two_part (grp cipher : BitVec 16) (isHrr : Bool)
    (sid rand32 pubX pubP : List UInt8) :
    let g := if grp == 0x0017#16 then 0x0017#16 else 0x001d#16
    let kp := if g == 0x0017#16 then 65 else 32
    let el := if isHrr then 12 else 14 + kp
    let bl := 40 + sid.length + el
    emitShRecBytes grp cipher isHrr sid rand32 pubX pubP =
      shPrefBytes (BitVec.ofNat 16 (4 + bl)) (BitVec.ofNat 64 bl) rand32 sid ++
      ([u16BeBytes cipher, [0], u16BeBytes (BitVec.ofNat 16 el),
        u16BeBytes 0x002b#16, u16BeBytes 2#16, u16BeBytes 0x0304#16, u16BeBytes 0x0033#16] ++
       if isHrr then [u16BeBytes 2#16, u16BeBytes g]
       else [u16BeBytes (BitVec.ofNat 16 (4 + kp)), u16BeBytes g,
         u16BeBytes (BitVec.ofNat 16 kp), if g == 0x0017#16 then pubP else pubX]).flatten := by
  cases isHrr <;> simp [emitShRecBytes, shPrefBytes, List.append_assoc]

private theorem mk_hCpyMem (ro : RoState) (Γ : Env)
    (hM : ∀ xs m Q X, bsslMemcpyRoSpec ro xs m Q X →
      Γ "bssl_memcpy_u8" [i64, i64, i64] [] xs m Q X) :
    ∀ xs m Q X, bsslMemcpySpec xs m Q X → Γ "bssl_memcpy_u8" [i64, i64, i64] [] xs m Q X :=
  fun _ _ _ _ ⟨o, s, F, ho, hs', hm', hq⟩ => hM _ _ _ _ ⟨o, s, F, ho, hs', Or.inl ⟨hm', hq⟩⟩

private theorem mk_hCpyRo (ro : RoState) (Γ : Env)
    (hM : ∀ xs m Q X, bsslMemcpyRoSpec ro xs m Q X →
      Γ "bssl_memcpy_u8" [i64, i64, i64] [] xs m Q X)
    (randPtr : BitVec 64) (rand32 : List UInt8) (R_ro : Mem 64 → Prop)
    (hRandRo : (bytes randPtr rand32 ⋆ R_ro) ro.mem) :
    ∀ xs m Q X, (xs.2.1 = randPtr ∧ xs.2.2.1.toNat = rand32.length ∧
      ∃ (old : List UInt8) (F : Mem 64 → Prop), old.length = rand32.length ∧
        (bytes xs.1 old ⋆ F) m ∧ m.inter ro.mem = ∅ ∧
        ∀ m', (bytes xs.1 rand32 ⋆ F) m' → Q () m') →
      Γ "bssl_memcpy_u8" [i64, i64, i64] [] xs m Q X := by
  rintro ⟨d, s, n, ⟨⟩⟩ m' Q' X' ⟨rfl, hn, old, F, hold, hm', hd, hq⟩
  exact hM _ m' Q' X' ⟨old, rand32, F, by rw [hn, hold], hn.symm,
    Or.inr ⟨hm', hd, ⟨R_ro, hRandRo⟩, hq⟩⟩

private theorem sh_o10_eq_sid {sid o10 : List UInt8} (h0 : sid.length = 0)
    (ho10 : o10.length = sid.length) : o10 = sid := by
  rw [List.eq_nil_of_length_eq_zero (ho10.trans h0), List.eq_nil_of_length_eq_zero h0]

private theorem sh_mid_repack_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {e : Expr Val Cont rs} {m : Mem 64}
    (hs : SSL_HANDSHAKE) (hsPtr sidPtr outWire pos0 outPosPtr : BitVec 64)
    (rAtom R p2 : Mem 64 → Prop) (sid rand32 oSuf : List UInt8) (el : Nat)
    (hrand : rand32.length = 32) (hsidLe : sid.length ≤ 32)
    (hSp2 : bytes (outWire + pos0 + 44#64 + BitVec.ofNat 64 sid.length) oSuf = p2)
    (hPrem : (Eq (hs.At hsPtr) ⋆ bytes sidPtr sid ⋆ rAtom ⋆
       cell (t := i8) (outWire + pos0) 22#8 ⋆
       cell (t := i8) (outWire + pos0 + 1#64) 3#8 ⋆
       cell (t := i8) (outWire + pos0 + 2#64) 3#8 ⋆
       bytes (outWire + pos0 + 3#64) (u16BeBytes (BitVec.ofNat 16 (4 + (40 + sid.length + el)))) ⋆
       cell (t := i8) (outWire + pos0 + 5#64) 2#8 ⋆
       bytes (outWire + pos0 + 6#64) (u24BeBytes (BitVec.ofNat 64 (40 + sid.length + el))) ⋆
       cell (t := i8) (outWire + pos0 + 9#64) 3#8 ⋆
       cell (t := i8) (outWire + pos0 + 10#64) 3#8 ⋆
       bytes (outWire + pos0 + 11#64) rand32 ⋆
       cell (t := i8) (outWire + pos0 + 43#64) (UInt8.ofNat sid.length).toBitVec ⋆
       bytes (outWire + pos0 + 44#64) sid ⋆
       bytes (outWire + pos0 + 44#64 + BitVec.ofNat 64 sid.length) oSuf ⋆
       cell64 outPosPtr pos0 ⋆ R) m)
    (k : (Eq (hs.At hsPtr) ⋆ bytes sidPtr sid ⋆ rAtom ⋆
      bytes (outWire + pos0) (shPrefBytes
        (BitVec.ofNat 16 (4 + (40 + sid.length + el)))
        (BitVec.ofNat 64 (40 + sid.length + el)) rand32 sid) ⋆
      p2 ⋆ cell64 outPosPtr pos0 ⋆ R) m → wpRoInd ro Γ Ψ Q X e m) :
    wpRoInd ro Γ Ψ Q X e m := by
  apply k
  rw [← sh_pack_phase1_cells (outWire + pos0) _ _ rand32 sid hrand hsidLe, ← hSp2]
  framecalc using hPrem

private theorem sh_bytes_eq_pref_list (p : BitVec 64) (bs : List UInt8)
    (msgLen : BitVec 16) (bodyLen : BitVec 64) (rand32 sid : List UInt8)
    (tail : List (List UInt8)) (el : Nat)
    (hsid : sid.length ≤ 32) (hel : el ≤ 100) (hrand : rand32.length = 32)
    (hBlen : bs.length = 5 + (4 + (40 + sid.length + el)))
    (hEmit : bs = shPrefBytes msgLen bodyLen rand32 sid ++ tail.flatten) :
    bytes p bs =
      (bytes p (shPrefBytes msgLen bodyLen rand32 sid) ⋆
        bytesList (p + BitVec.ofNat 64 (44 + sid.length)) tail) := by
  have htl : tail.flatten.length = el + 5 := by
    have h := hEmit ▸ hBlen
    rw [List.length_append, shPrefBytes_length _ _ _ _ hrand] at h; omega
  rw [hEmit, ← bytes_append_eq p _ _ (by rw [← List.length_append, ← hEmit, hBlen]; omega),
    shPrefBytes_length _ _ _ _ hrand, ← bytesList_eq _ _ (by omega)]

private theorem sh_sext_5 : BitVec.signExtend 64 (5 : BitVec 32) = 5#64 := rfl
private theorem sh_el65 : (14 : BitVec 64) + 65 = BitVec.ofNat 64 (14 + 65) := rfl
private theorem sh_el32 : (14 : BitVec 64) + 32 = BitVec.ofNat 64 (14 + 32) := rfl
private theorem sh_sw16_43 : BitVec.setWidth 16 (43 : BitVec 32) = 43#16 := rfl
private theorem sh_sw16_2 : BitVec.setWidth 16 (2 : BitVec 32) = 2#16 := rfl
private theorem sh_sw16_772 : BitVec.setWidth 16 (772 : BitVec 32) = 772#16 := rfl
private theorem sh_sw16_51 : BitVec.setWidth 16 (51 : BitVec 32) = 51#16 := rfl

set_option maxHeartbeats 300000 in
private theorem bssl_emit_sh_p256_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hPut16 : ∀ xs m Q X, chpPutU16Spec xs m Q X → Γ "chp_put_u16" [i64, i16] [] xs m Q X)
    (hPut24 : ∀ xs m Q X, chpPutU24Spec xs m Q X → Γ "chp_put_u24" [i64, i64] [] xs m Q X)
    (hMemcpy : ∀ xs m Q X, bsslMemcpyRoSpec ro xs m Q X →
      Γ "bssl_memcpy_u8" [i64, i64, i64] [] xs m Q X)
    (hsPtr sidPtr randPtr outWire outPosPtr pos0 : BitVec 64)
    (hs : SSL_HANDSHAKE) (hgrp : hs.selected_group = 0x0017#16)
    (sid rand32 : List UInt8) (hsidLe : sid.length ≤ 32) (hrand : rand32.length = 32)
    (R : Mem 64 → Prop) (m : Mem 64) (oldOut : List UInt8)
    (hOldLen : oldOut.length = (emitShRecBytes hs.selected_group hs.cipher_id false sid rand32
      (arrBytes hs.ecdhe_public) (arrBytes hs.ecdhe_public_p256)).length)
    (hm : (Eq (hs.At hsPtr) ⋆ bytes sidPtr sid ⋆ bytes randPtr rand32 ⋆
      bytes (outWire + pos0) oldOut ⋆ cell64 outPosPtr pos0 ⋆ R) m) (Q : Post [i32]) (X : XPost)
    (hQ : let bs := emitShRecBytes hs.selected_group hs.cipher_id false sid rand32
            (arrBytes hs.ecdhe_public) (arrBytes hs.ecdhe_public_p256)
          ∀ m', (Eq (hs.At hsPtr) ⋆ bytes sidPtr sid ⋆ bytes randPtr rand32 ⋆
            bytes (outWire + pos0) bs ⋆
            cell64 outPosPtr (pos0 + BitVec.ofNat 64 bs.length) ⋆ R) m' → Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_emit_tls13_sh_rec_body
      (hsPtr, sidPtr, BitVec.ofNat 64 sid.length ||| 0#64, randPtr, outWire, outPosPtr, ())
      m Q X := by
  have hCpyMem := mk_hCpyMem ro Γ hMemcpy
  obtain ⟨hAnd, hHrrBit⟩ := sh_and_hrr sid.length hsidLe false
  simp only [Bool.false_eq_true, ↓reduceIte] at hAnd hHrrBit
  have hAnd255 : (BitVec.ofNat 64 sid.length ||| 0#64) &&& (255 : BitVec 64) =
      BitVec.ofNat 64 sid.length := hAnd
  have hBlen : (emitShRecBytes 0x0017#16 hs.cipher_id false sid rand32
      (arrBytes hs.ecdhe_public) (arrBytes hs.ecdhe_public_p256)).length =
      5 + (4 + (40 + sid.length + (14 + 65))) := by
    simp [emitShRecBytes, u16BeBytes, u24BeBytes, hrand, arrBytes_length]; omega
  obtain ⟨b0, b1, b2, b4, b6, b7, b9, o3, o5, o8, o10, oSuf,
    ho3, ho5, ho8, ho10, hoSuf, hSp1⟩ :=
    sh_split_phase1 (outWire + pos0) oldOut sid.length (19 + 65) hsidLe (by omega)
      (by rw [hOldLen, hgrp, hBlen]; omega)
  obtain ⟨b12, o11, o13, o14, o15, o16, o17, t0, t1, t2, t3,
    ho11, ho13, ho14, ho15, ho16, ho17, ht0, ht1, ht2, ht3, hSp2⟩ :=
    sh_split_phase2_sh (outWire + pos0 + 44#64 + BitVec.ofNat 64 sid.length) oSuf 65
      (by omega) hoSuf
  have hEmit := sh_emit_two_part 0x0017#16 hs.cipher_id false sid rand32
    (arrBytes hs.ecdhe_public) (arrBytes hs.ecdhe_public_p256)
  simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hEmit
  have hNorm := sh_tail_norm pos0 sid.length (14 + 65) hsidLe
  dsimp only [Func.wpRoInd, bssl_emit_tls13_sh_rec_body]
  revert hm; intro hm; rw [hSp1] at hm; clear hSp1 hOldLen
  by_cases hsid0 : sid.length = 0
  all_goals
    sym =>
      fsteps_nogrp; fcall! hPut16; fsteps_nogrp; fcall! hPut24; fsteps_nogrp
      fcall! hCpyMem; fsteps_nogrp; try fcall! hCpyMem
      fsteps_nogrp
      ftactic =>
        refine sh_mid_repack_wp hs hsPtr sidPtr outWire pos0 outPosPtr (bytes randPtr rand32) R _
          sid rand32 oSuf (14 + 65) hrand hsidLe hSp2 ?_ ?_
        · first
            | (rename_i hmMid; rw [sh_o10_eq_sid hsid0 ho10] at hmMid
               simp only [sh_el65, hAnd, hNorm.1] at hmMid
               framecalc using hmMid)
            | (simp only [sh_el65, hAnd, hNorm.1] at hm
               framecalc using hm)
        first | clear hm | (rename_i hmOld; clear hmOld)
        intro hm1; simp only [hAnd255, sh_sext_5]
      fcall! hPut16; fsteps_nogrp; fcall! hPut16; fsteps_nogrp
      fcall! hPut16; fsteps_nogrp; fcall! hPut16; fsteps_nogrp; fcall! hPut16
      fsteps_nogrp; fcall! hPut16; fsteps_nogrp; fcall! hPut16; fsteps_nogrp
      fcall! hPut16; fsteps_nogrp; fcall! hPut16; fsteps_nogrp; fcall! hCpyMem; fsteps_nogrp
      tactic =>
        rename_i pk pk_h hpk hmFin; rw [pk_h, list_splice_id] at hmFin; rw [hgrp]
        rw [hBlen, sh_bytes_eq_pref_list _ _ _ _ _ _ _ _ hsidLe (by decide) hrand hBlen hEmit]
        dsimp only [bytesList, List.cons_append, List.nil_append, arrBytes]
        simp only [sh_el65, hNorm.2.1, hNorm.2.2.1, cell_i8_eq_bytes, u16BeBytes_length,
          List.length_singleton, sh_sw16_43, sh_sw16_2, sh_sw16_772, sh_sw16_51] at hmFin ⊢
        rw [show BitVec.toNat (65 : BitVec 64) = 65 by decide,
          SSL_HANDSHAKE.slice_ecdhe_public_p256 hs,
          show BitVec.setWidth 16 (BitVec.setWidth 32 (BitVec.setWidth 16 (23 : BitVec 32))) =
            23#16 from rfl, show BitVec.setWidth 16 ((4 : BitVec 64) + 65) = 69#16 by decide,
          show BitVec.setWidth 16 (65 : BitVec 64) = 65#16 from rfl,
          show BitVec.setWidth 16 (BitVec.ofNat 64 (14 + 65)) = 79#16 from rfl] at hmFin
        framecalc using hmFin

set_option maxHeartbeats 300000 in
private theorem bssl_emit_sh_x25519_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hPut16 : ∀ xs m Q X, chpPutU16Spec xs m Q X → Γ "chp_put_u16" [i64, i16] [] xs m Q X)
    (hPut24 : ∀ xs m Q X, chpPutU24Spec xs m Q X → Γ "chp_put_u24" [i64, i64] [] xs m Q X)
    (hMemcpy : ∀ xs m Q X, bsslMemcpyRoSpec ro xs m Q X →
      Γ "bssl_memcpy_u8" [i64, i64, i64] [] xs m Q X)
    (hsPtr sidPtr randPtr outWire outPosPtr pos0 : BitVec 64)
    (hs : SSL_HANDSHAKE) (hgrp : hs.selected_group ≠ 0x0017#16)
    (sid rand32 : List UInt8) (hsidLe : sid.length ≤ 32) (hrand : rand32.length = 32)
    (R : Mem 64 → Prop) (m : Mem 64) (oldOut : List UInt8)
    (hOldLen : oldOut.length = (emitShRecBytes hs.selected_group hs.cipher_id false sid rand32
      (arrBytes hs.ecdhe_public) (arrBytes hs.ecdhe_public_p256)).length)
    (hm : (Eq (hs.At hsPtr) ⋆ bytes sidPtr sid ⋆ bytes randPtr rand32 ⋆
      bytes (outWire + pos0) oldOut ⋆ cell64 outPosPtr pos0 ⋆ R) m) (Q : Post [i32]) (X : XPost)
    (hQ : let bs := emitShRecBytes hs.selected_group hs.cipher_id false sid rand32
            (arrBytes hs.ecdhe_public) (arrBytes hs.ecdhe_public_p256)
          ∀ m', (Eq (hs.At hsPtr) ⋆ bytes sidPtr sid ⋆ bytes randPtr rand32 ⋆
            bytes (outWire + pos0) bs ⋆
            cell64 outPosPtr (pos0 + BitVec.ofNat 64 bs.length) ⋆ R) m' → Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_emit_tls13_sh_rec_body
      (hsPtr, sidPtr, BitVec.ofNat 64 sid.length ||| 0#64, randPtr, outWire, outPosPtr, ())
      m Q X := by
  have hCpyMem := mk_hCpyMem ro Γ hMemcpy
  obtain ⟨hAnd, hHrrBit⟩ := sh_and_hrr sid.length hsidLe false
  simp only [Bool.false_eq_true, ↓reduceIte] at hAnd hHrrBit
  have hAnd255 : (BitVec.ofNat 64 sid.length ||| 0#64) &&& (255 : BitVec 64) =
      BitVec.ofNat 64 sid.length := hAnd
  have hBlen : (emitShRecBytes hs.selected_group hs.cipher_id false sid rand32
      (arrBytes hs.ecdhe_public) (arrBytes hs.ecdhe_public_p256)).length =
      5 + (4 + (40 + sid.length + (14 + 32))) := by
    simp [emitShRecBytes, beq_false_of_ne hgrp, u16BeBytes, u24BeBytes, hrand,
      arrBytes_length]; omega
  obtain ⟨b0, b1, b2, b4, b6, b7, b9, o3, o5, o8, o10, oSuf,
    ho3, ho5, ho8, ho10, hoSuf, hSp1⟩ :=
    sh_split_phase1 (outWire + pos0) oldOut sid.length (19 + 32) hsidLe (by omega)
      (by rw [hOldLen, hBlen]; omega)
  obtain ⟨b12, o11, o13, o14, o15, o16, o17, t0, t1, t2, t3,
    ho11, ho13, ho14, ho15, ho16, ho17, ht0, ht1, ht2, ht3, hSp2⟩ :=
    sh_split_phase2_sh (outWire + pos0 + 44#64 + BitVec.ofNat 64 sid.length) oSuf 32
      (by omega) hoSuf
  have hEmit := sh_emit_two_part hs.selected_group hs.cipher_id false sid rand32
    (arrBytes hs.ecdhe_public) (arrBytes hs.ecdhe_public_p256)
  simp only [beq_false_of_ne hgrp, Bool.false_eq_true, ↓reduceIte] at hEmit
  have hNorm := sh_tail_norm pos0 sid.length (14 + 32) hsidLe
  dsimp only [Func.wpRoInd, bssl_emit_tls13_sh_rec_body]
  revert hm; intro hm; rw [hSp1] at hm; clear hSp1 hOldLen
  by_cases hsid0 : sid.length = 0
  all_goals
    sym =>
      fsteps_nogrp; fcall! hPut16; fsteps_nogrp; fcall! hPut24; fsteps_nogrp
      fcall! hCpyMem; fsteps_nogrp; try fcall! hCpyMem
      fsteps_nogrp
      ftactic =>
        refine sh_mid_repack_wp hs hsPtr sidPtr outWire pos0 outPosPtr (bytes randPtr rand32) R _
          sid rand32 oSuf (14 + 32) hrand hsidLe hSp2 ?_ ?_
        · first
            | (rename_i hmMid; rw [sh_o10_eq_sid hsid0 ho10] at hmMid
               simp only [sh_el32, hAnd, hNorm.1] at hmMid
               framecalc using hmMid)
            | (simp only [sh_el32, hAnd, hNorm.1] at hm
               framecalc using hm)
        first | clear hm | (rename_i hmOld; clear hmOld)
        intro hm1; simp only [hAnd255, sh_sext_5]
      fcall! hPut16; fsteps_nogrp; fcall! hPut16; fsteps_nogrp
      fcall! hPut16; fsteps_nogrp; fcall! hPut16; fsteps_nogrp; fcall! hPut16
      fsteps_nogrp; fcall! hPut16; fsteps_nogrp; fcall! hPut16; fsteps_nogrp
      fcall! hPut16; fsteps_nogrp; fcall! hPut16; fsteps_nogrp; fcall! hCpyMem; fsteps_nogrp
      tactic =>
        rename_i pk pk_h hpk hmFin; rw [pk_h, list_splice_id] at hmFin
        rw [hBlen, sh_bytes_eq_pref_list _ _ _ _ _ _ _ _ hsidLe (by decide) hrand hBlen hEmit]
        dsimp only [bytesList, List.cons_append, List.nil_append, arrBytes]
        simp only [sh_el32, hNorm.2.1, hNorm.2.2.1, cell_i8_eq_bytes, u16BeBytes_length,
          List.length_singleton, sh_sw16_43, sh_sw16_2, sh_sw16_772, sh_sw16_51] at hmFin ⊢
        rw [show BitVec.toNat (32 : BitVec 64) = 32 by decide,
          SSL_HANDSHAKE.slice_ecdhe_public hs,
          show BitVec.setWidth 16 (BitVec.setWidth 32 (BitVec.setWidth 16 (29 : BitVec 32))) =
            29#16 from rfl, show BitVec.setWidth 16 ((4 : BitVec 64) + 32) = 36#16 by decide,
          show BitVec.setWidth 16 (32 : BitVec 64) = 32#16 from rfl,
          show BitVec.setWidth 16 (BitVec.ofNat 64 (14 + 32)) = 46#16 from rfl] at hmFin
        framecalc using hmFin

set_option maxHeartbeats 300000 in
private theorem bssl_emit_hrr_p256_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hPut16 : ∀ xs m Q X, chpPutU16Spec xs m Q X → Γ "chp_put_u16" [i64, i16] [] xs m Q X)
    (hPut24 : ∀ xs m Q X, chpPutU24Spec xs m Q X → Γ "chp_put_u24" [i64, i64] [] xs m Q X)
    (hMemcpy : ∀ xs m Q X, bsslMemcpyRoSpec ro xs m Q X →
      Γ "bssl_memcpy_u8" [i64, i64, i64] [] xs m Q X)
    (hsPtr sidPtr randPtr outWire outPosPtr pos0 : BitVec 64)
    (hs : SSL_HANDSHAKE) (hgrp : hs.selected_group = 0x0017#16)
    (sid rand32 : List UInt8) (hsidLe : sid.length ≤ 32) (hrand : rand32.length = 32)
    (R R_ro : Mem 64 → Prop) (m : Mem 64) (oldOut : List UInt8)
    (hOldLen : oldOut.length = (emitShRecBytes hs.selected_group hs.cipher_id true sid rand32
      (arrBytes hs.ecdhe_public) (arrBytes hs.ecdhe_public_p256)).length)
    (hRandRo : (bytes randPtr rand32 ⋆ R_ro) ro.mem)
    (hm : (Eq (hs.At hsPtr) ⋆ bytes sidPtr sid ⋆ emp ⋆
      bytes (outWire + pos0) oldOut ⋆ cell64 outPosPtr pos0 ⋆ R) m)
    (hDisj : ∀ m', (Eq (hs.At hsPtr) ⋆ bytes sidPtr sid ⋆
      region (outWire + pos0) oldOut.length ⋆ cell64 outPosPtr pos0 ⋆ R) m' → m'.inter ro.mem = ∅)
    (Q : Post [i32]) (X : XPost)
    (hQ : let bs := emitShRecBytes hs.selected_group hs.cipher_id true sid rand32
            (arrBytes hs.ecdhe_public) (arrBytes hs.ecdhe_public_p256)
          ∀ m', (Eq (hs.At hsPtr) ⋆ bytes sidPtr sid ⋆ emp ⋆ bytes (outWire + pos0) bs ⋆
            cell64 outPosPtr (pos0 + BitVec.ofNat 64 bs.length) ⋆ R) m' → Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_emit_tls13_sh_rec_body
      (hsPtr, sidPtr, BitVec.ofNat 64 sid.length ||| 0x100#64, randPtr, outWire, outPosPtr, ())
      m Q X := by
  have hCpyMem := mk_hCpyMem ro Γ hMemcpy
  have hCpyRo := mk_hCpyRo ro Γ hMemcpy randPtr rand32 R_ro hRandRo
  obtain ⟨hAnd, hHrrBit⟩ := sh_and_hrr sid.length hsidLe true
  simp only [↓reduceIte] at hAnd hHrrBit
  have hAnd255 : (BitVec.ofNat 64 sid.length ||| 0x100#64) &&& (255 : BitVec 64) =
      BitVec.ofNat 64 sid.length := hAnd
  have hBlen : (emitShRecBytes 0x0017#16 hs.cipher_id true sid rand32
      (arrBytes hs.ecdhe_public) (arrBytes hs.ecdhe_public_p256)).length =
      5 + (4 + (40 + sid.length + 12)) := by
    simp [emitShRecBytes, u16BeBytes, u24BeBytes, hrand]; omega
  have hOldEq : oldOut.length = 44 + sid.length + 17 := by rw [hOldLen, hgrp, hBlen]; omega
  obtain ⟨b0, b1, b2, b4, b6, b7, b9, o3, o5, o8, o10, oSuf,
    ho3, ho5, ho8, ho10, hoSuf, hSp1⟩ :=
    sh_split_phase1 (outWire + pos0) oldOut sid.length 17 hsidLe (by omega) hOldEq
  obtain ⟨b12, o11, o13, o14, o15, o16, o17, t0, t1,
    ho11, ho13, ho14, ho15, ho16, ho17, ht0, ht1, hSp2⟩ :=
    sh_split_phase2_hrr (outWire + pos0 + 44#64 + BitVec.ofNat 64 sid.length) oSuf hoSuf
  have hEmit := sh_emit_two_part 0x0017#16 hs.cipher_id true sid rand32
    (arrBytes hs.ecdhe_public) (arrBytes hs.ecdhe_public_p256)
  simp only [beq_self_eq_true, ↓reduceIte] at hEmit
  have hNorm := sh_tail_norm pos0 sid.length 12 hsidLe
  dsimp only [Func.wpRoInd, bssl_emit_tls13_sh_rec_body]
  revert hm; intro hm; rw [hSp1] at hm; clear hSp1 hOldLen
  by_cases hsid0 : sid.length = 0
  all_goals
    sym =>
      fsteps_nogrp; fcall! hPut16; fsteps_nogrp; fcall! hPut24; fsteps_nogrp
      ftactic =>
        refine wpRoInd_intro_disj ?_ fun hmd => ?_
        · refine hDisj _ ?_
          rw [hOldEq, sh_region_phase1 (outWire + pos0) sid.length 17 hsidLe (by omega)]
          dsimp only [regionList]; rename_i hmCur; framecalc using hmCur
      fcall! hCpyRo; fsteps_nogrp; try fcall! hCpyMem
      fsteps_nogrp
      ftactic =>
        refine sh_mid_repack_wp hs hsPtr sidPtr outWire pos0 outPosPtr emp R _
          sid rand32 oSuf 12 hrand hsidLe hSp2 ?_ ?_
        · first
            | (rename_i hmMid; rw [sh_o10_eq_sid hsid0 ho10] at hmMid
               simp only [hAnd, hNorm.1] at hmMid; framecalc using hmMid)
            | (simp only [hAnd, hNorm.1] at hm; framecalc using hm)
        first | clear hm | (rename_i hmOld; clear hmOld)
        intro hm1; simp only [hAnd255, sh_sext_5]
      fcall! hPut16; fsteps_nogrp; fcall! hPut16; fsteps_nogrp
      fcall! hPut16; fsteps_nogrp; fcall! hPut16; fsteps_nogrp; fcall! hPut16
      fsteps_nogrp; fcall! hPut16; fsteps_nogrp; fcall! hPut16; fsteps_nogrp
      fcall! hPut16; fsteps_nogrp
      tactic =>
        rename_i hmFin; rw [hgrp]
        rw [hBlen, sh_bytes_eq_pref_list _ _ _ _ _ _ _ _ hsidLe (by decide) hrand hBlen hEmit]
        dsimp only [bytesList, List.cons_append, List.nil_append, arrBytes]
        simp only [hNorm.2.1, hNorm.2.2.1, cell_i8_eq_bytes, u16BeBytes_length,
          List.length_singleton, sh_sw16_43, sh_sw16_2, sh_sw16_772, sh_sw16_51] at hmFin ⊢
        rw [show BitVec.setWidth 16 (BitVec.setWidth 32 (BitVec.setWidth 16 (23 : BitVec 32))) =
            23#16 from rfl, show BitVec.setWidth 16 (12 : BitVec 64) = 12#16 from rfl] at hmFin
        framecalc using hmFin

set_option maxHeartbeats 400000 in
private theorem bssl_emit_hrr_x25519_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hPut16 : ∀ xs m Q X, chpPutU16Spec xs m Q X → Γ "chp_put_u16" [i64, i16] [] xs m Q X)
    (hPut24 : ∀ xs m Q X, chpPutU24Spec xs m Q X → Γ "chp_put_u24" [i64, i64] [] xs m Q X)
    (hMemcpy : ∀ xs m Q X, bsslMemcpyRoSpec ro xs m Q X →
      Γ "bssl_memcpy_u8" [i64, i64, i64] [] xs m Q X)
    (hsPtr sidPtr randPtr outWire outPosPtr pos0 : BitVec 64)
    (hs : SSL_HANDSHAKE) (hgrp : hs.selected_group ≠ 0x0017#16)
    (sid rand32 : List UInt8) (hsidLe : sid.length ≤ 32) (hrand : rand32.length = 32)
    (R R_ro : Mem 64 → Prop) (m : Mem 64) (oldOut : List UInt8)
    (hOldLen : oldOut.length = (emitShRecBytes hs.selected_group hs.cipher_id true sid rand32
      (arrBytes hs.ecdhe_public) (arrBytes hs.ecdhe_public_p256)).length)
    (hRandRo : (bytes randPtr rand32 ⋆ R_ro) ro.mem)
    (hm : (Eq (hs.At hsPtr) ⋆ bytes sidPtr sid ⋆ emp ⋆
      bytes (outWire + pos0) oldOut ⋆ cell64 outPosPtr pos0 ⋆ R) m)
    (hDisj : ∀ m', (Eq (hs.At hsPtr) ⋆ bytes sidPtr sid ⋆
      region (outWire + pos0) oldOut.length ⋆ cell64 outPosPtr pos0 ⋆ R) m' → m'.inter ro.mem = ∅)
    (Q : Post [i32]) (X : XPost)
    (hQ : let bs := emitShRecBytes hs.selected_group hs.cipher_id true sid rand32
            (arrBytes hs.ecdhe_public) (arrBytes hs.ecdhe_public_p256)
          ∀ m', (Eq (hs.At hsPtr) ⋆ bytes sidPtr sid ⋆ emp ⋆ bytes (outWire + pos0) bs ⋆
            cell64 outPosPtr (pos0 + BitVec.ofNat 64 bs.length) ⋆ R) m' → Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_emit_tls13_sh_rec_body
      (hsPtr, sidPtr, BitVec.ofNat 64 sid.length ||| 0x100#64, randPtr, outWire, outPosPtr, ())
      m Q X := by
  have hCpyMem := mk_hCpyMem ro Γ hMemcpy
  have hCpyRo := mk_hCpyRo ro Γ hMemcpy randPtr rand32 R_ro hRandRo
  obtain ⟨hAnd, hHrrBit⟩ := sh_and_hrr sid.length hsidLe true
  simp only [↓reduceIte] at hAnd hHrrBit
  have hAnd255 : (BitVec.ofNat 64 sid.length ||| 0x100#64) &&& (255 : BitVec 64) =
      BitVec.ofNat 64 sid.length := hAnd
  have hBlen : (emitShRecBytes hs.selected_group hs.cipher_id true sid rand32
      (arrBytes hs.ecdhe_public) (arrBytes hs.ecdhe_public_p256)).length =
      5 + (4 + (40 + sid.length + 12)) := by
    by_cases h : hs.selected_group = 0x0017#16 <;>
      simp [emitShRecBytes, h, u16BeBytes, u24BeBytes, hrand] <;> omega
  have hOldEq : oldOut.length = 44 + sid.length + 17 := by rw [hOldLen, hBlen]; omega
  obtain ⟨b0, b1, b2, b4, b6, b7, b9, o3, o5, o8, o10, oSuf,
    ho3, ho5, ho8, ho10, hoSuf, hSp1⟩ :=
    sh_split_phase1 (outWire + pos0) oldOut sid.length 17 hsidLe (by omega) hOldEq
  obtain ⟨b12, o11, o13, o14, o15, o16, o17, t0, t1,
    ho11, ho13, ho14, ho15, ho16, ho17, ht0, ht1, hSp2⟩ :=
    sh_split_phase2_hrr (outWire + pos0 + 44#64 + BitVec.ofNat 64 sid.length) oSuf hoSuf
  have hEmit := sh_emit_two_part hs.selected_group hs.cipher_id true sid rand32
    (arrBytes hs.ecdhe_public) (arrBytes hs.ecdhe_public_p256)
  simp only [beq_false_of_ne hgrp, Bool.false_eq_true, ↓reduceIte] at hEmit
  have hNorm := sh_tail_norm pos0 sid.length 12 hsidLe
  dsimp only [Func.wpRoInd, bssl_emit_tls13_sh_rec_body]
  revert hm; intro hm; rw [hSp1] at hm; clear hSp1 hOldLen
  by_cases hsid0 : sid.length = 0
  all_goals
    sym =>
      fsteps_nogrp; fcall! hPut16; fsteps_nogrp; fcall! hPut24; fsteps_nogrp
      ftactic =>
        refine wpRoInd_intro_disj ?_ fun hmd => ?_
        · refine hDisj _ ?_
          rw [hOldEq, sh_region_phase1 (outWire + pos0) sid.length 17 hsidLe (by omega)]
          dsimp only [regionList]; rename_i hmCur; framecalc using hmCur
      fcall! hCpyRo; fsteps_nogrp; try fcall! hCpyMem
      fsteps_nogrp
      ftactic =>
        refine sh_mid_repack_wp hs hsPtr sidPtr outWire pos0 outPosPtr emp R _
          sid rand32 oSuf 12 hrand hsidLe hSp2 ?_ ?_
        · first
            | (rename_i hmMid; rw [sh_o10_eq_sid hsid0 ho10] at hmMid
               simp only [hAnd, hNorm.1] at hmMid; framecalc using hmMid)
            | (simp only [hAnd, hNorm.1] at hm; framecalc using hm)
        first | clear hm | (rename_i hmOld; clear hmOld)
        intro hm1; simp only [hAnd255, sh_sext_5]
      fcall! hPut16; fsteps_nogrp; fcall! hPut16; fsteps_nogrp
      fcall! hPut16; fsteps_nogrp; fcall! hPut16; fsteps_nogrp; fcall! hPut16
      fsteps_nogrp; fcall! hPut16; fsteps_nogrp; fcall! hPut16; fsteps_nogrp
      fcall! hPut16; fsteps_nogrp
      tactic =>
        rename_i hmFin
        rw [hBlen, sh_bytes_eq_pref_list _ _ _ _ _ _ _ _ hsidLe (by decide) hrand hBlen hEmit]
        dsimp only [bytesList, List.cons_append, List.nil_append, arrBytes]
        simp only [hNorm.2.1, hNorm.2.2.1, cell_i8_eq_bytes, u16BeBytes_length,
          List.length_singleton, sh_sw16_43, sh_sw16_2, sh_sw16_772, sh_sw16_51] at hmFin ⊢
        rw [show BitVec.setWidth 16 (BitVec.setWidth 32 (BitVec.setWidth 16 (29 : BitVec 32))) =
            29#16 from rfl, show BitVec.setWidth 16 (12 : BitVec 64) = 12#16 from rfl] at hmFin
        framecalc using hmFin

/-- `bssl_emit_tls13_sh_rec` writes the exact 5-byte TLS record header + ServerHello
(`isHrr = false`, `rand32` in RAM) or HelloRetryRequest (`isHrr = true`, `k_srv_hrr_random` in
`.rodata`) wire bytes (`emitShRecBytes`) for both X25519 (32B) and P-256 (65B), advancing
`*out_pos`. -/
public theorem bssl_emit_tls13_sh_rec_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hPut16 : ∀ xs m Q X, chpPutU16Spec xs m Q X → Γ "chp_put_u16" [i64, i16] [] xs m Q X)
    (hPut24 : ∀ xs m Q X, chpPutU24Spec xs m Q X → Γ "chp_put_u24" [i64, i64] [] xs m Q X)
    (hMemcpy : ∀ xs m Q X, bsslMemcpyRoSpec ro xs m Q X →
      Γ "bssl_memcpy_u8" [i64, i64, i64] [] xs m Q X)
    (hsPtr sidPtr randPtr outWire outPosPtr pos0 : BitVec 64)
    (hs : SSL_HANDSHAKE) (sid rand32 : List UInt8) (isHrr : Bool)
    (hsidLe : sid.length ≤ 32) (hrand : rand32.length = 32)
    (R : Mem 64 → Prop) (m : Mem 64) (oldOut : List UInt8)
    (hOldLen : oldOut.length =
      (emitShRecBytes hs.selected_group hs.cipher_id isHrr sid rand32
        (arrBytes hs.ecdhe_public) (arrBytes hs.ecdhe_public_p256)).length)
    (hRandRo : isHrr = true → ∃ R_ro, (bytes randPtr rand32 ⋆ R_ro) ro.mem)
    (hm : (Eq (hs.At hsPtr) ⋆ bytes sidPtr sid ⋆
      (if isHrr then emp else bytes randPtr rand32) ⋆
      bytes (outWire + pos0) oldOut ⋆ cell64 outPosPtr pos0 ⋆ R) m)
    (hDisj : isHrr = true → ∀ m', (Eq (hs.At hsPtr) ⋆ bytes sidPtr sid ⋆
      region (outWire + pos0) oldOut.length ⋆ cell64 outPosPtr pos0 ⋆ R) m' →
      m'.inter ro.mem = ∅)
    (Q : Post [i32]) (X : XPost)
    (hQ : let bs := emitShRecBytes hs.selected_group hs.cipher_id isHrr sid rand32
            (arrBytes hs.ecdhe_public) (arrBytes hs.ecdhe_public_p256)
          ∀ m', (Eq (hs.At hsPtr) ⋆ bytes sidPtr sid ⋆
            (if isHrr then emp else bytes randPtr rand32) ⋆
            bytes (outWire + pos0) bs ⋆
            cell64 outPosPtr (pos0 + BitVec.ofNat 64 bs.length) ⋆ R) m' → Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_emit_tls13_sh_rec_body
      (hsPtr, sidPtr, BitVec.ofNat 64 sid.length ||| (if isHrr then 0x100#64 else 0#64),
       randPtr, outWire, outPosPtr, ()) m Q X := by
  by_cases hgrp : hs.selected_group = 0x0017#16 <;> cases isHrr
  · exact bssl_emit_sh_p256_wp ro Γ Ψ hPut16 hPut24 hMemcpy hsPtr sidPtr randPtr outWire
      outPosPtr pos0 hs hgrp sid rand32 hsidLe hrand R m oldOut hOldLen hm Q X hQ
  · obtain ⟨R_ro, hro⟩ := hRandRo rfl
    exact bssl_emit_hrr_p256_wp ro Γ Ψ hPut16 hPut24 hMemcpy hsPtr sidPtr randPtr outWire
      outPosPtr pos0 hs hgrp sid rand32 hsidLe hrand R R_ro m oldOut hOldLen hro hm
      (hDisj rfl) Q X hQ
  · exact bssl_emit_sh_x25519_wp ro Γ Ψ hPut16 hPut24 hMemcpy hsPtr sidPtr randPtr outWire
      outPosPtr pos0 hs hgrp sid rand32 hsidLe hrand R m oldOut hOldLen hm Q X hQ
  · obtain ⟨R_ro, hro⟩ := hRandRo rfl
    exact bssl_emit_hrr_x25519_wp ro Γ Ψ hPut16 hPut24 hMemcpy hsPtr sidPtr randPtr outWire
      outPosPtr pos0 hs hgrp sid rand32 hsidLe hrand R R_ro m oldOut hOldLen hro hm
      (hDisj rfl) Q X hQ

/-! ## 2. Memory Disjointness & Server Flight Callee Specs -/

private theorem inter_union_empty {m1 m2 r : Mem 64}
    (h1 : m1.inter r = ∅) (h2 : m2.inter r = ∅) : (m1.union m2).inter r = ∅ := by
  apply Std.ExtHashMap.ext_getElem?; intro k
  have e1 := congrArg (fun x => x[k]?) h1; have e2 := congrArg (fun x => x[k]?) h2
  change ((m1 ∪ m2) ∩ r)[k]? = (∅ : Mem 64)[k]?
  change (m1 ∩ r)[k]? = (∅ : Mem 64)[k]? at e1
  change (m2 ∩ r)[k]? = (∅ : Mem 64)[k]? at e2
  simp only [Std.ExtHashMap.getElem?_inter, Std.ExtHashMap.getElem?_union,
    Std.ExtHashMap.getElem?_empty] at e1 e2 ⊢
  split at e1 <;> simp_all

private theorem inter_of_union_left {m1 m2 r : Mem 64}
    (h : (m1.union m2).inter r = ∅) : m1.inter r = ∅ := by
  apply Std.ExtHashMap.ext_getElem?; intro k
  have e := congrArg (fun x => x[k]?) h
  change (m1 ∩ r)[k]? = (∅ : Mem 64)[k]?
  change ((m1 ∪ m2) ∩ r)[k]? = (∅ : Mem 64)[k]? at e
  simp only [Std.ExtHashMap.getElem?_inter, Std.ExtHashMap.getElem?_union,
    Std.ExtHashMap.getElem?_empty] at e ⊢
  split at e
  · cases h2 : m2[k]? <;> simp_all
  · simp_all

private theorem mem_inter_empty_of_sep {P Q : Mem 64 → Prop} {r m : Mem 64}
    (hm : (P ⋆ Q) m) (hP : ∀ m1, P m1 → m1.inter r = ∅) (hQ : ∀ m2, Q m2 → m2.inter r = ∅) :
    m.inter r = ∅ := by
  obtain ⟨m1, m2, hu, _, h1, h2⟩ := sep_iff.mp hm
  rw [← hu]; exact inter_union_empty (hP m1 h1) (hQ m2 h2)

private theorem at_inter_empty_of_len_eq {p : BitVec 64} {a b : List UInt8} {r : Mem 64}
    (hl : a.length = b.length) (h : (a.At p).inter r = ∅) : (b.At p).inter r = ∅ := by
  have hs := Mem.storeBytes_sep p a.length a b (Eq r) ((a.At p).union r)
    ⟨sep_iff.mpr ⟨a.At p, r, rfl, h, rfl, rfl⟩, rfl, hl.symm⟩
  obtain ⟨m1, m2, _, hd, rfl, rfl⟩ := sep_iff.mp hs
  exact hd

/-- Callee spec for `bssl_transcript_init_hash(tr, cipher_id)`. -/
@[expose] public def bsslTrInitHashSpec (trPost : SSL_TRANSCRIPT) : Spec [i64, i16] [i32] :=
  fun (trPtr, _cid, ()) m Q _ =>
    ∃ (tr0 : SSL_TRANSCRIPT) (R : Mem 64 → Prop),
      (bytes trPtr tr0.toBytes ⋆ R) m ∧
      ∀ m', (bytes trPtr trPost.toBytes ⋆ R) m' → Q (1#32, ()) m'

/-- Callee spec for `bssl_transcript_update(tr, data, len)`. -/
@[expose] public def bsslTrUpdateSpec (trPost : SSL_TRANSCRIPT) : Spec [i64, i64, i64] [i32] :=
  fun (trPtr, _data, _len, ()) m Q _ =>
    ∃ (tr0 : SSL_TRANSCRIPT) (R : Mem 64 → Prop),
      (bytes trPtr tr0.toBytes ⋆ R) m ∧
      ∀ m', (bytes trPtr trPost.toBytes ⋆ R) m' → Q (1#32, ()) m'

/-- Callee spec for `bssl_transcript_update_for_hrr(tr)`. -/
@[expose] public def bsslTrHrrSpec (trPost : SSL_TRANSCRIPT) : Spec [i64] [i32] :=
  fun (trPtr, ()) m Q _ =>
    ∃ (tr0 : SSL_TRANSCRIPT) (R : Mem 64 → Prop),
      (bytes trPtr tr0.toBytes ⋆ R) m ∧
      ∀ m', (bytes trPtr trPost.toBytes ⋆ R) m' → Q (1#32, ()) m'

/-- Callee spec for `fsm_fail(ctx, alert)` / `flt_fail(ctx, alert)`. -/
@[expose] public def bsslCtxFailSpec (alert : BitVec 32) (hsDead : SSL_HANDSHAKE) :
    Spec [i64, i32] [i32] :=
  fun (ctxPtr, al, ()) m Q _ =>
    al = alert ∧ ∃ (ctx0 : SSL_SERVER_CTX) (R : Mem 64 → Prop),
      (Eq (ctx0.At ctxPtr) ⋆ R) m ∧
      ∀ m', (Eq (((ctx0.set_hs hsDead).set_srv_state 255#32).At ctxPtr) ⋆ R) m' →
        Q (-alert, ()) m'

/-- Callee spec for `bssl_tls13_fail_emit(hs, alert, out, out_len, allow_plain)`. -/
@[expose] public def bsslFailEmitSpec (hsDead : SSL_HANDSHAKE) (alertLen : BitVec 64) :
    Spec [i64, i32, i64, i64, i8] [i32] :=
  fun (hsPtr, alert, _out, outLenPtr, _allowP, ()) m Q _ =>
    ∃ (hs0 : SSL_HANDSHAKE) (ol0 : BitVec 64) (R : Mem 64 → Prop),
      (Eq (hs0.At hsPtr) ⋆ cell64 outLenPtr ol0 ⋆ R) m ∧
      ∀ m', (Eq (hsDead.At hsPtr) ⋆ cell64 outLenPtr alertLen ⋆ R) m' → Q (-alert, ()) m'

/-- Callee spec for `bssl_emit_tls13_sh_rec` advancing `*out_pos` by `recLen`. -/
@[expose] public def bsslEmitShRecCallSpec (recLen : BitVec 64) (randExpect : BitVec 64) :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (_hs, _sid, _slh, randP, _outW, outPosP, ()) m Q _ =>
    randP = randExpect ∧ ∃ (pos0 : BitVec 64) (R : Mem 64 → Prop),
      (cell64 outPosP pos0 ⋆ R) m ∧
      ∀ m', (cell64 outPosP (pos0 + recLen) ⋆ R) m' → Q (1#32, ()) m'

/-- Indirect `.callInd` spec for `SSL_PROTOCOL_METHOD.{set_read_state,set_write_state}`. -/
@[expose] public def bsslSetStateIndSpec (secOff : BitVec 64) (hsPost : SSL_HANDSHAKE) :
    Spec [i64, i64, i64] [i32] :=
  fun (hsPtr, secPtr, _len, ()) m Q _ =>
    secPtr = hsPtr + secOff ∧ ∃ (hs0 : SSL_HANDSHAKE) (R : Mem 64 → Prop),
      (Eq (hs0.At hsPtr) ⋆ R) m ∧
      ∀ m', (Eq (hsPost.At hsPtr) ⋆ R) m' → Q (1#32, ()) m'

private theorem sep_of_eq_m {P Q : Mem 64 → Prop} {m m1 : Mem 64}
    (hm : P m) (h : (Eq m ⋆ Q) m1) : (P ⋆ Q) m1 := by
  obtain ⟨mL, mR, hu, hd, hL, hR⟩ := sep_iff.mp h
  exact sep_iff.mpr ⟨mL, mR, hu, hd, hL ▸ hm, hR⟩

private theorem cell64_inter_empty_of_stack {p v : BitVec 64} {bs : List UInt8} {r m2 : Mem 64}
    (hd : (bs.At p).inter r = ∅) (hl : bs.length = 8) (hm2 : cell64 p v m2) : m2.inter r = ∅ := by
  rw [← hm2]; exact at_inter_empty_of_len_eq (by rw [hl, Int.toBytes_length]) hd

private theorem set_hs_transcript_idem (c : SSL_SERVER_CTX) (t1 t2 : SSL_TRANSCRIPT) :
    (c.set_hs_transcript t1).set_hs_transcript t2 = c.set_hs_transcript t2 := rfl

private theorem bytes6_cells (p : BitVec 64) (b0 b1 b2 b3 b4 b5 : UInt8) :
    bytes p [b0, b1, b2, b3, b4, b5] =
      (cell (t := i8) p b0.toBitVec ⋆ cell (t := i8) (p + 1#64) b1.toBitVec ⋆
       cell (t := i8) (p + 2#64) b2.toBitVec ⋆ cell (t := i8) (p + 3#64) b3.toBitVec ⋆
       cell (t := i8) (p + 4#64) b4.toBitVec ⋆ cell (t := i8) (p + 5#64) b5.toBitVec) := by
  rw [bytes_cons_eq_cell_i8 p b0 [b1, b2, b3, b4, b5] (by simp),
    bytes_cons_eq_cell_i8 (p + 1#64) b1 [b2, b3, b4, b5] (by simp),
    bytes_cons_eq_cell_i8 (p + 1#64 + 1#64) b2 [b3, b4, b5] (by simp),
    bytes_cons_eq_cell_i8 (p + 1#64 + 1#64 + 1#64) b3 [b4, b5] (by simp),
    bytes_cons_eq_cell_i8 (p + 1#64 + 1#64 + 1#64 + 1#64) b4 [b5] (by simp),
    bytes_cons_eq_cell_i8 (p + 1#64 + 1#64 + 1#64 + 1#64 + 1#64) b5 [] (by simp),
    bytes_nil_eq_emp, sep_emp]
  simp only [BitVec.add_assoc, sep_assoc]; rfl

private theorem ccs6_split (p : BitVec 64) (old : List UInt8) (hl : old.length = 6) :
    ∃ (b0 b1 b2 b3 b4 b5 : UInt8),
      bytes p old = (cell (t := i8) p b0.toBitVec ⋆ cell (t := i8) (p + 1#64) b1.toBitVec ⋆
        cell (t := i8) (p + 2#64) b2.toBitVec ⋆ cell (t := i8) (p + 3#64) b3.toBitVec ⋆
        cell (t := i8) (p + 4#64) b4.toBitVec ⋆ cell (t := i8) (p + 5#64) b5.toBitVec) := by
  match old, hl with
  | [b0, b1, b2, b3, b4, b5], _ => exact ⟨b0, b1, b2, b3, b4, b5, bytes6_cells p ..⟩

private theorem ccs6_join (p : BitVec 64) :
    (cell (t := i8) p 20#8 ⋆ cell (t := i8) (p + 1#64) 3#8 ⋆ cell (t := i8) (p + 2#64) 3#8 ⋆
     cell (t := i8) (p + 3#64) 0#8 ⋆ cell (t := i8) (p + 4#64) 1#8 ⋆
     cell (t := i8) (p + 5#64) 1#8) = bytes p [20, 3, 3, 0, 1, 1] :=
  (bytes6_cells p 20 3 3 0 1 1).symm

/-! ## 2. Server HRR (`srv_send_hrr`) & Server Flight (`bssl_srv_send_flight`) -/

/-- `srv_send_hrr` rejects a second HRR (`srv_state == 1 → -47`), otherwise runs
`bssl_transcript_init_hash → update(CH1) → update_for_hrr`, resolves `.rodata` `k_srv_hrr_random`,
emits HRR + single 6-byte CCS (`hs->ccs_sent := 1`), and sets `hrr_received := 1`, `srv_state := 1`.
-/
public theorem srv_send_hrr_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hrrRandPtr : BitVec 64) (hHrrRo : ro.addr "k_srv_hrr_random" = some hrrRandPtr)
    (tr1 tr2 tr3 tr4 : SSL_TRANSCRIPT) (hsDead : SSL_HANDSHAKE) (hrrRecLen : BitVec 64)
    (hFail : ∀ xs m Q X, bsslCtxFailSpec 47#32 hsDead xs m Q X →
      Γ "fsm_fail" [i64, i32] [i32] xs m Q X)
    (hInitH : ∀ xs m Q X, bsslTrInitHashSpec tr1 xs m Q X →
      Γ "bssl_transcript_init_hash" [i64, i16] [i32] xs m Q X)
    (hUpd1 : ∀ xs m Q X, (bsslTrUpdateSpec tr2 xs m Q X ∨ bsslTrUpdateSpec tr4 xs m Q X) →
      Γ "bssl_transcript_update" [i64, i64, i64] [i32] xs m Q X)
    (hHrrTr : ∀ xs m Q X, bsslTrHrrSpec tr3 xs m Q X →
      Γ "bssl_transcript_update_for_hrr" [i64] [i32] xs m Q X)
    (hEmit : ∀ xs m Q X, bsslEmitShRecCallSpec hrrRecLen hrrRandPtr xs m Q X →
      Γ "bssl_emit_tls13_sh_rec" [i64, i64, i64, i64, i64, i64] [i32] xs m Q X)
    (ctxPtr chPtr chTotal sidPtr outPtr outLenPtr : BitVec 64)
    (ctx : SSL_SERVER_CTX) (ccsOld : List UInt8) (hccsLen : ccsOld.length = 6)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (ctx.At ctxPtr) ⋆ cell64 outLenPtr 0#64 ⋆ bytes (outPtr + hrrRecLen) ccsOld ⋆ R) m)
    (Q : Post [i32]) (X : XPost)
    (hQ : if ctx.srv_state = 1#32 then
        ∀ m', (Eq ((((ctx.set_in_len 0#64).set_hs hsDead).set_srv_state 255#32).At ctxPtr) ⋆
          cell64 outLenPtr 0#64 ⋆ bytes (outPtr + hrrRecLen) ccsOld ⋆ R) m' → Q (-47#32, ()) m'
      else
        let emitCcs := ctx.send_ccs ≠ 0#32 ∧ ctx.hs.ccs_sent = 0#8
        let ccsBs := if emitCcs then [20, 3, 3, 0, 1, 1] else ccsOld
        let outFin := if emitCcs then hrrRecLen + 6#64 else hrrRecLen
        let c1 := (ctx.set_in_len 0#64).set_hs_transcript tr4
        let c2 := if emitCcs then c1.set_hs_ccs_sent 1#8 else c1
        let cF := (c2.set_hs_hrr_received 1#8).set_srv_state 1#32
        ∀ m', (Eq (cF.At ctxPtr) ⋆ cell64 outLenPtr outFin ⋆
          bytes (outPtr + hrrRecLen) ccsBs ⋆ R) m' → Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ srv_send_hrr_body
      (ctxPtr, chPtr, chTotal, sidPtr, outPtr, outLenPtr, ()) m Q X := by
  have hU2 : ∀ xs m Q X, bsslTrUpdateSpec tr2 xs m Q X →
      Γ "bssl_transcript_update" [i64, i64, i64] [i32] xs m Q X :=
    fun _ _ _ _ h => hUpd1 _ _ _ _ (Or.inl h)
  have hU4 : ∀ xs m Q X, bsslTrUpdateSpec tr4 xs m Q X →
      Γ "bssl_transcript_update" [i64, i64, i64] [i32] xs m Q X :=
    fun _ _ _ _ h => hUpd1 _ _ _ _ (Or.inr h)
  dsimp only [Func.wpRoInd, srv_send_hrr_body]
  by_cases hst : ctx.srv_state = 1#32
  · rw [ite_eq_left hst] at hQ
    sym => fsteps_nogrp; fcall! hFail; fsteps_nogrp; tactic => framecalc
  · rw [ite_eq_right hst] at hQ; dsimp only at hQ
    obtain ⟨b0, b1, b2, b3, b4, b5, hCcsSp⟩ := ccs6_split (outPtr + hrrRecLen) ccsOld hccsLen
    by_cases hccs : ctx.send_ccs ≠ 0#32 ∧ ctx.hs.ccs_sent = 0#8
    · rw [hCcsSp] at hm; simp only [ite_eq_left hccs] at hQ
      have hsc : ctx.send_ccs ≠ 0#32 := hccs.1
      have hcs : ctx.hs.ccs_sent = 0#8 := hccs.2
      sym =>
        fsteps_nogrp; fcall! hInitH; fsteps_nogrp; fcall! hU2; fsteps_nogrp; fcall! hHrrTr
        fsteps_nogrp; fcall! hEmit; ftactic => simp only [BitVec.zero_add] at *
        fsteps_nogrp; fcall! hU4; fsteps_nogrp
        tactic => simp only [set_hs_transcript_idem] at *; rw [← ccs6_join]; framecalc
    · simp only [ite_eq_right hccs] at hQ
      by_cases hsc : ctx.send_ccs = 0#32
      · sym =>
          fsteps_nogrp; fcall! hInitH; fsteps_nogrp; fcall! hU2; fsteps_nogrp; fcall! hHrrTr
          fsteps_nogrp; fcall! hEmit; ftactic => simp only [BitVec.zero_add] at *
          fsteps_nogrp; fcall! hU4; fsteps_nogrp
          tactic => simp only [set_hs_transcript_idem] at *; framecalc
      · have hcs : ctx.hs.ccs_sent ≠ 0#8 := fun h => hccs ⟨hsc, h⟩
        sym =>
          fsteps_nogrp; fcall! hInitH; fsteps_nogrp; fcall! hU2; fsteps_nogrp; fcall! hHrrTr
          fsteps_nogrp; fcall! hEmit; ftactic => simp only [BitVec.zero_add] at *
          fsteps_nogrp; fcall! hU4; fsteps_nogrp
          tactic => simp only [set_hs_transcript_idem] at *; framecalc

/-- `srv_install_hs_keys` runs `init_key_schedule → advance_key_schedule(&ecdhe_shared, 32) →
derive_handshake_secrets` and installs handshake keys via `.callInd` on `.data.rel.ro`
`hs->method->set_write_state` and `hs->method->set_read_state`. -/
public theorem srv_install_hs_keys_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (pmPtr : BitVec 64) (pm : SSL_PROTOCOL_METHOD) (R_ro : Mem 64 → Prop)
    (hro : (Eq (pm.At pmPtr) ⋆ R_ro) ro.mem)
    (hs1 hs2 hs3 hs4 hs5 : SSL_HANDSHAKE)
    (hPm1 : hs3.method = pmPtr) (hPm2 : hs4.method = pmPtr)
    (hInit : ∀ xs m Q X, (∃ (h0 : SSL_HANDSHAKE) (R : Mem 64 → Prop),
        (Eq (h0.At xs.1) ⋆ R) m ∧ ∀ m', (Eq (hs1.At xs.1) ⋆ R) m' → Q (1#32, ()) m') →
      Γ "bssl_tls13_init_key_schedule" [i64, i64, i64] [i32] xs m Q X)
    (hAdv : ∀ xs m Q X, (xs.2.1 = xs.1 + 2168#64 ∧ xs.2.2.1 = 32#64 ∧
        ∃ (h0 : SSL_HANDSHAKE) (R : Mem 64 → Prop),
        (Eq (h0.At xs.1) ⋆ R) m ∧ ∀ m', (Eq (hs2.At xs.1) ⋆ R) m' → Q (1#32, ()) m') →
      Γ "bssl_tls13_advance_key_schedule" [i64, i64, i64] [i32] xs m Q X)
    (hDer : ∀ xs m Q X, (∃ (h0 : SSL_HANDSHAKE) (R : Mem 64 → Prop),
        (Eq (h0.At xs.1) ⋆ R) m ∧ ∀ m', (Eq (hs3.At xs.1) ⋆ R) m' → Q (1#32, ()) m') →
      Γ "bssl_tls13_derive_handshake_secrets" [i64] [i32] xs m Q X)
    (hSetW : ∀ xs m Q X, bsslSetStateIndSpec 1656#64 hs4 xs m Q X →
      Ψ pm.set_write_state [i64, i64, i64] [i32] xs m Q X)
    (hSetR : ∀ xs m Q X, bsslSetStateIndSpec 1608#64 hs5 xs m Q X →
      Ψ pm.set_read_state [i64, i64, i64] [i32] xs m Q X)
    (hsPtr : BitVec 64) (hs0 : SSL_HANDSHAKE) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (hs0.At hsPtr) ⋆ R) m)
    (hDisj : ∀ (h : SSL_HANDSHAKE) m', (Eq (h.At hsPtr) ⋆ R) m' → m'.inter ro.mem = ∅)
    (Q : Post [i32]) (X : XPost) (hQ : ∀ m', (Eq (hs5.At hsPtr) ⋆ R) m' → Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ srv_install_hs_keys_body (hsPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, srv_install_hs_keys_body]
  sym =>
    fsteps_nogrp; fcall! hInit; fsteps_nogrp; fcall! hAdv; fsteps_nogrp; fcall! hDer
    ftactic => refine wpRoInd_intro_disj ?_ fun hmd1 => ?_; · refine hDisj hs3 _ ?_; framecalc
    fsteps_nogrp; ftactic => simp only [hPm1, bv64_sext_zero_raw, BitVec.add_zero] at *
    fsteps_nogrp; fcall_ind! hSetW
    ftactic => refine wpRoInd_intro_disj ?_ fun hmd2 => ?_; · refine hDisj hs4 _ ?_; framecalc
    fsteps_nogrp; ftactic => simp only [hPm2, bv64_sext_zero_raw, BitVec.add_zero] at *
    fsteps_nogrp; fcall_ind! hSetR; fsteps_nogrp; tactic => framecalc

/-- `srv_install_app_write` zeroes `expected_verify_data`, advances the key schedule, derives
application traffic secrets, and installs `server_traffic_secret_0` via `.callInd` on
`.data.rel.ro` `hs->method->set_write_state`. -/
public theorem srv_install_app_write_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (pmPtr : BitVec 64) (pm : SSL_PROTOCOL_METHOD) (R_ro : Mem 64 → Prop)
    (hro : (Eq (pm.At pmPtr) ⋆ R_ro) ro.mem)
    (hs1 hs2 hs3 : SSL_HANDSHAKE) (hPm : hs2.method = pmPtr)
    (hMemzero : ∀ xs m Q X, bsslMemzeroSpec xs m Q X →
      Γ "bssl_memzero_u8" [i64, i64] [] xs m Q X)
    (hAdv : ∀ xs m Q X, (xs.2.1 = xs.1 + 1992#64 ∧ ∃ (h0 : SSL_HANDSHAKE) (R : Mem 64 → Prop),
        (Eq (h0.At xs.1) ⋆ R) m ∧ ∀ m', (Eq (hs1.At xs.1) ⋆ R) m' → Q (1#32, ()) m') →
      Γ "bssl_tls13_advance_key_schedule" [i64, i64, i64] [i32] xs m Q X)
    (hDer : ∀ xs m Q X, (∃ (h0 : SSL_HANDSHAKE) (R : Mem 64 → Prop),
        (Eq (h0.At xs.1) ⋆ R) m ∧ ∀ m', (Eq (hs2.At xs.1) ⋆ R) m' → Q (1#32, ()) m') →
      Γ "bssl_tls13_derive_application_secrets" [i64] [i32] xs m Q X)
    (hSetW : ∀ xs m Q X, bsslSetStateIndSpec 1752#64 hs3 xs m Q X →
      Ψ pm.set_write_state [i64, i64, i64] [i32] xs m Q X)
    (hsPtr : BitVec 64) (hs0 : SSL_HANDSHAKE) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (hs0.At hsPtr) ⋆ R) m)
    (hDisj : ∀ (h : SSL_HANDSHAKE) m', (Eq (h.At hsPtr) ⋆ R) m' → m'.inter ro.mem = ∅)
    (Q : Post [i32]) (X : XPost) (hQ : ∀ m', (Eq (hs3.At hsPtr) ⋆ R) m' → Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ srv_install_app_write_body (hsPtr, ()) m Q X := by
  have hZ48 := memzero_const_spec Γ 48 hMemzero
  dsimp only [Func.wpRoInd, srv_install_app_write_body]
  sym =>
    fsteps_nogrp; fcall! hZ48; fsteps_nogrp; fcall! hAdv; fsteps_nogrp; fcall! hDer
    ftactic => refine wpRoInd_intro_disj ?_ fun hmd => ?_; · refine hDisj hs2 _ ?_; framecalc
    fsteps_nogrp; ftactic => simp only [hPm, bv64_sext_zero_raw] at *
    fsteps_nogrp; fcall_ind! hSetW; fsteps_nogrp; tactic => framecalc

set_option maxHeartbeats 500000 in
/-- `bssl_srv_send_flight` runs ECDHE (X25519 or P-256), emits ServerHello, updates the
transcript, emits a single 6-byte CCS iff `send_ccs ≠ 0 ∧ ccs_sent == 0`, installs handshake keys,
emits sealed `{EE, Cert, CV (Ed25519), ServerFinished}`, installs application write keys, and
transitions to `BSSL_SRV_READ_CLIENT_FINISHED (4)`. -/
public theorem bssl_srv_send_flight_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hsEcdhe hsHsK hsAppW : SSL_HANDSHAKE) (tr1 tr2 tr3 : SSL_TRANSCRIPT)
    (ctxEe ctxCv ctxFin : SSL_SERVER_CTX) (shRecLen finLen : BitVec 64)
    (hEcdhe : ∀ xs m Q X, (∃ (h0 : SSL_HANDSHAKE) (R : Mem 64 → Prop),
        (Eq (h0.At xs.1) ⋆ R) m ∧ ∀ m', (Eq (hsEcdhe.At xs.1) ⋆ R) m' → Q (1#32, ()) m') →
      Γ "srv_compute_ecdhe" [i64] [i32] xs m Q X)
    (hEmitSh : ∀ xs m Q X, bsslEmitShRecCallSpec shRecLen (xs.1 + 2072#64) xs m Q X →
      Γ "bssl_emit_tls13_sh_rec" [i64, i64, i64, i64, i64, i64] [i32] xs m Q X)
    (hInitH : ∀ xs m Q X, bsslTrInitHashSpec tr1 xs m Q X →
      Γ "bssl_transcript_init_hash" [i64, i16] [i32] xs m Q X)
    (hUpd : ∀ xs m Q X, (bsslTrUpdateSpec tr2 xs m Q X ∨ bsslTrUpdateSpec tr3 xs m Q X) →
      Γ "bssl_transcript_update" [i64, i64, i64] [i32] xs m Q X)
    (hHsK : ∀ xs m Q X, (∃ (h0 : SSL_HANDSHAKE) (R : Mem 64 → Prop),
        (Eq (h0.At xs.1) ⋆ R) m ∧ ∀ m', (Eq (hsHsK.At xs.1) ⋆ R) m' → Q (1#32, ()) m') →
      Γ "srv_install_hs_keys" [i64] [i32] xs m Q X)
    (hEe : ∀ xs m Q X, (∃ (c0 : SSL_SERVER_CTX) (ol : BitVec 64) (R : Mem 64 → Prop),
        (Eq (c0.At xs.1) ⋆ cell64 xs.2.2.1 ol ⋆ R) m ∧
        ∀ m', (Eq (ctxEe.At xs.1) ⋆ cell64 xs.2.2.1 ol ⋆ R) m' → Q (1#32, ()) m') →
      Γ "srv_emit_ee_cert" [i64, i64, i64, i64] [i32] xs m Q X)
    (hCv : ∀ xs m Q X, (∃ (c0 : SSL_SERVER_CTX) (ol : BitVec 64) (R : Mem 64 → Prop),
        (Eq (c0.At xs.1) ⋆ cell64 xs.2.2.1 ol ⋆ R) m ∧
        ∀ m', (Eq (ctxCv.At xs.1) ⋆ cell64 xs.2.2.1 ol ⋆ R) m' → Q (1#32, ()) m') →
      Γ "srv_emit_cv" [i64, i64, i64, i64] [i32] xs m Q X)
    (hFin : ∀ xs m Q X, (∃ (c0 : SSL_SERVER_CTX) (ol : BitVec 64) (R : Mem 64 → Prop),
        (Eq (c0.At xs.1) ⋆ cell64 xs.2.2.1 ol ⋆ R) m ∧
        ∀ m', (Eq (ctxFin.At xs.1) ⋆ cell64 xs.2.2.1 finLen ⋆ R) m' → Q (1#32, ()) m') →
      Γ "srv_emit_fin" [i64, i64, i64, i64] [i32] xs m Q X)
    (hAppW : ∀ xs m Q X, (∃ (h0 : SSL_HANDSHAKE) (R : Mem 64 → Prop),
        (Eq (h0.At xs.1) ⋆ R) m ∧ ∀ m', (Eq (hsAppW.At xs.1) ⋆ R) m' → Q (1#32, ()) m') →
      Γ "srv_install_app_write" [i64] [i32] xs m Q X)
    (ctxPtr chPtr chLen outWire outLenPtr outCap : BitVec 64)
    (ctx : SSL_SERVER_CTX) (ccsOld : List UInt8) (hccsLen : ccsOld.length = 6)
    (hCap : 256 ≤ outCap.toNat ∧ 2048 ≤ hsEcdhe.work_cap.toNat ∧
      shRecLen.toNat + 6 ≤ outCap.toNat ∧ shRecLen.toNat + 6 < 2 ^ 64)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (ctx.At ctxPtr) ⋆ cell64 outLenPtr 0#64 ⋆
      bytes (outWire + shRecLen) ccsOld ⋆ R) m)
    (Q : Post [i32]) (X : XPost)
    (hQ : let emitCcs := ctx.send_ccs ≠ 0#32 ∧ hsEcdhe.ccs_sent = 0#8
          let ccsBs := if emitCcs then [20, 3, 3, 0, 1, 1] else ccsOld
          let ctxF := ((((ctxFin.set_hs hsAppW).set_hs_state 7#32).set_hs_wait
            3#32).set_srv_state 4#32)
          ∀ m', (Eq (ctxF.At ctxPtr) ⋆ cell64 outLenPtr finLen ⋆
            bytes (outWire + shRecLen) ccsBs ⋆ R) m' → Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_srv_send_flight_body
      (ctxPtr, chPtr, chLen, outWire, outLenPtr, outCap, ()) m Q X := by
  have hU2 : ∀ xs m Q X, bsslTrUpdateSpec tr2 xs m Q X →
      Γ "bssl_transcript_update" [i64, i64, i64] [i32] xs m Q X :=
    fun _ _ _ _ h => hUpd _ _ _ _ (Or.inl h)
  have hU3 : ∀ xs m Q X, bsslTrUpdateSpec tr3 xs m Q X →
      Γ "bssl_transcript_update" [i64, i64, i64] [i32] xs m Q X :=
    fun _ _ _ _ h => hUpd _ _ _ _ (Or.inr h)
  obtain ⟨hCap1, hWcap, hCcsCap, hCcsNoOv⟩ := hCap
  have hAddCcs : (shRecLen + 6#64).toNat ≤ outCap.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by simp; omega)]; exact hCcsCap
  dsimp only [Func.wpRoInd, bssl_srv_send_flight_body]
  dsimp only at hQ
  by_cases hst0 : ctx.srv_state = 0#32
  all_goals
    by_cases hccs : ctx.send_ccs ≠ 0#32 ∧ hsEcdhe.ccs_sent = 0#8
    · simp only [ite_eq_left hccs] at hQ
      obtain ⟨b0, b1, b2, b3, b4, b5, hCcsSp⟩ := ccs6_split (outWire + shRecLen) ccsOld hccsLen
      have hsc : ctx.send_ccs ≠ 0#32 := hccs.1
      have hcs : hsEcdhe.ccs_sent = 0#8 := hccs.2
      rw [hCcsSp] at hm
      sym =>
        fsteps_nogrp; fcall! hEcdhe; fsteps_nogrp; fcall! hEmitSh
        ftactic => simp only [BitVec.zero_add] at *
        fsteps_nogrp; try (fcall! hInitH; fsteps_nogrp)
        fcall! hU2; fsteps_nogrp; fcall! hU3; fsteps_nogrp
        fcall! hHsK; fsteps_nogrp; fcall! hEe; fsteps_nogrp; fcall! hCv; fsteps_nogrp
        fcall! hFin; fsteps_nogrp; fcall! hAppW; fsteps_nogrp
        tactic => rw [← ccs6_join]; framecalc
    · simp only [ite_eq_right hccs] at hQ
      by_cases hsc : ctx.send_ccs = 0#32
      · sym =>
          fsteps_nogrp; fcall! hEcdhe; fsteps_nogrp; fcall! hEmitSh
          ftactic => simp only [BitVec.zero_add] at *
          fsteps_nogrp; try (fcall! hInitH; fsteps_nogrp)
          fcall! hU2; fsteps_nogrp; fcall! hU3; fsteps_nogrp
          fcall! hHsK; fsteps_nogrp; fcall! hEe; fsteps_nogrp; fcall! hCv; fsteps_nogrp
          fcall! hFin; fsteps_nogrp; fcall! hAppW; fsteps_nogrp
          tactic => framecalc
      · have hcs : hsEcdhe.ccs_sent ≠ 0#8 := fun h => hccs ⟨hsc, h⟩
        sym =>
          fsteps_nogrp; fcall! hEcdhe; fsteps_nogrp; fcall! hEmitSh
          ftactic => simp only [BitVec.zero_add] at *
          fsteps_nogrp; try (fcall! hInitH; fsteps_nogrp)
          fcall! hU2; fsteps_nogrp; fcall! hU3; fsteps_nogrp
          fcall! hHsK; fsteps_nogrp; fcall! hEe; fsteps_nogrp; fcall! hCv; fsteps_nogrp
          fcall! hFin; fsteps_nogrp; fcall! hAppW; fsteps_nogrp
          tactic => framecalc

/-! ## 3. ClientFinished RFC 8446 §7.1 Ordering & Top-Level Server FSM -/

/-- Callee spec for `bssl_tls13_finished_mac(hs, &expected_verify_data[0], &exp_len[0], 0)`. -/
@[expose] public def bsslFinMacHsSpec (macArr : C0Arr (BitVec 8) 48) :
    Spec [i64, i64, i64, i32] [i32] :=
  fun (hsPtr, outP, outLenP, isSrv, ()) m Q _ =>
    isSrv = 0#32 ∧ outP = hsPtr + 1992#64 ∧
    ∃ (hs0 : SSL_HANDSHAKE) (ol0 : BitVec 64) (R : Mem 64 → Prop),
      (Eq (hs0.At hsPtr) ⋆ cell64 outLenP ol0 ⋆ R) m ∧
      ∀ m', (Eq ((hs0.set_expected_verify_data macArr).At hsPtr) ⋆
        cell64 outLenP (BitVec.setWidth 64 hs0.hash_len) ⋆ R) m' → Q (1#32, ()) m'

/-- Callee spec for `bssl_tls13_derive_resumption_secret(hs)` explicitly requiring that
`hs.transcript = trRequired` (ClientFinished hashed into `hs->transcript` BEFORE resumption
secret derivation per RFC 8446 §7.1!). -/
@[expose] public def bsslDeriveResumpAfterSpec (trRequired : SSL_TRANSCRIPT)
    (hsPost : SSL_HANDSHAKE) : Spec [i64] [i32] :=
  fun (hsPtr, ()) m Q _ =>
    ∃ (hs0 : SSL_HANDSHAKE) (R : Mem 64 → Prop),
      hs0.transcript = trRequired ∧ (Eq (hs0.At hsPtr) ⋆ R) m ∧
      ∀ m', (Eq (hsPost.At hsPtr) ⋆ R) m' → Q (1#32, ()) m'

private def bsslCtMemeqEvdSpec (hs : SSL_HANDSHAKE) (msgPtr : BitVec 64)
    (verifyData : List UInt8) : Spec [i64, i64, i64] [i64] :=
  fun (a, b, n, ()) m Q _ =>
    a = msgPtr + 4#64 ∧ n.toNat = hs.hash_len.toNat ∧ verifyData.length = hs.hash_len.toNat ∧
    hs.hash_len.toNat ≤ 48 ∧ ∃ (hsPtr : BitVec 64) (R : Mem 64 → Prop),
      b = hsPtr + 1992#64 ∧ (Eq (hs.At hsPtr) ⋆ bytes (msgPtr + 4#64) verifyData ⋆ R) m ∧
      Q (if verifyData == (arrBytes hs.expected_verify_data).take hs.hash_len.toNat
         then 1#64 else 0#64, ()) m

private theorem memeq_evd_spec (Γ : Env) (hs : SSL_HANDSHAKE) (msgPtr : BitVec 64)
    (verifyData : List UInt8)
    (h : ∀ xs m Q X, bsslCtMemeqSpec xs m Q X → Γ "bssl_ct_memeq" [i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, bsslCtMemeqEvdSpec hs msgPtr verifyData xs m Q X →
      Γ "bssl_ct_memeq" [i64, i64, i64] [i64] xs m Q X := by
  rintro ⟨a, b, n, ⟨⟩⟩ m Q X ⟨rfl, hn, hvLen, hle, hsPtr, R, rfl, hm, hQ⟩
  let refMac := (arrBytes hs.expected_verify_data).take hs.hash_len.toNat
  have hrefLen : refMac.length = hs.hash_len.toNat :=
    List.length_take_of_le (by rw [arrBytes_length]; omega)
  have hhsTake : (hs.toBytes.drop 1992).take hs.hash_len.toNat = refMac := by
    have h2 : List.take hs.hash_len.toNat (List.drop 1992 hs.toBytes) =
        List.take hs.hash_len.toNat (List.take 48 (List.drop 1992 hs.toBytes)) := by
      rw [List.take_take, Nat.min_eq_left hle]
    rw [h2, SSL_HANDSHAKE.slice_expected_verify_data hs]; rfl
  have hf := sep_slice_focus hsPtr hs.toBytes 2752 1992 hs.hash_len.toNat
    (bytes (msgPtr + 4#64) verifyData ⋆ R) m (SSL_HANDSHAKE.toBytes_length hs) (by omega)
    (by decide) (by fperm hm)
  rw [hhsTake] at hf
  exact h _ m Q X ⟨verifyData, refMac, _, by rw [hn, hvLen], by rw [hn, hrefLen],
    by framecalc using hf, hQ⟩

/-- **CRITICAL RFC 8446 §7.1 ORDERING & SECRET-WIPE THEOREM**:
`srv_fin_verify_and_switch` verifies the ClientFinished MAC in constant time (`-51` on mismatch),
zeroes `expected_verify_data` unconditionally, hashes ClientFinished into `hs->transcript`
**strictly BEFORE** calling `bssl_tls13_derive_resumption_secret` (enforced by
`bsslDeriveResumpAfterSpec trAfterCF`), switches `read_aead` to `client_traffic_secret_0` via
`.callInd hs->method->set_read_state`, **zeroes all 5 ephemeral secret buffers** (`secret`,
`client_handshake_secret`, `server_handshake_secret`, `ecdhe_private`, `ecdhe_shared` to
`zeroArr`), and sets `finished_verified := 1`, `in_handshake := 0`, `state := 14`, `wait := 1`. -/
public theorem srv_fin_verify_and_switch_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (pmPtr : BitVec 64) (pm : SSL_PROTOCOL_METHOD) (R_ro : Mem 64 → Prop)
    (hro : (Eq (pm.At pmPtr) ⋆ R_ro) ro.mem)
    (macArr : C0Arr (BitVec 8) 48) (trAfterCF : SSL_TRANSCRIPT)
    (hsRes hsSw hsDead : SSL_HANDSHAKE) (alertLen : BitVec 64)
    (hPmRes : hsRes.method = pmPtr)
    (hFinMac : ∀ xs m Q X, bsslFinMacHsSpec macArr xs m Q X →
      Γ "bssl_tls13_finished_mac" [i64, i64, i64, i32] [i32] xs m Q X)
    (hMemeq : ∀ xs m Q X, bsslCtMemeqSpec xs m Q X →
      Γ "bssl_ct_memeq" [i64, i64, i64] [i64] xs m Q X)
    (hMemzero : ∀ xs m Q X, bsslMemzeroSpec xs m Q X →
      Γ "bssl_memzero_u8" [i64, i64] [] xs m Q X)
    (hFailEmit : ∀ xs m Q X, bsslFailEmitSpec hsDead alertLen xs m Q X →
      Γ "bssl_tls13_fail_emit" [i64, i32, i64, i64, i8] [i32] xs m Q X)
    (hTrUpd : ∀ xs m Q X, bsslTrUpdateSpec trAfterCF xs m Q X →
      Γ "bssl_transcript_update" [i64, i64, i64] [i32] xs m Q X)
    (hDerRes : ∀ xs m Q X, bsslDeriveResumpAfterSpec trAfterCF hsRes xs m Q X →
      Γ "bssl_tls13_derive_resumption_secret" [i64] [i32] xs m Q X)
    (hSetR : ∀ xs m Q X, bsslSetStateIndSpec 1704#64 hsSw xs m Q X →
      Ψ pm.set_read_state [i64, i64, i64] [i32] xs m Q X)
    (hsPtr msgPtr ptLen outPtr outLenPtr : BitVec 64)
    (hs : SSL_HANDSHAKE) (verifyData : List UInt8) (ol0 : BitVec 64)
    (hHlenLe : hs.hash_len.toNat ≤ 48) (hVdLen : verifyData.length = hs.hash_len.toNat)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (hs.At hsPtr) ⋆ bytes (msgPtr + 4#64) verifyData ⋆ cell64 outLenPtr ol0 ⋆ R) m)
    (hDisj : ∀ m', (Eq (hsRes.At hsPtr) ⋆ bytes (msgPtr + 4#64) verifyData ⋆
      cell64 outLenPtr ol0 ⋆ R) m' → m'.inter ro.mem = ∅)
    (Q : Post [i32]) (X : XPost)
    (hQ : if verifyData = (arrBytes macArr).take hs.hash_len.toNat then
        let hsW := ((((((((hsSw.set_secret (zeroArr 48)).set_client_handshake_secret
          (zeroArr 48)).set_server_handshake_secret (zeroArr 48)).set_ecdhe_private
          (zeroArr 32)).set_ecdhe_shared (zeroArr 32)).set_finished_verified 1#8).set_in_handshake
          0#8).set_state 14#32).set_wait 1#32
        ∀ m', (Eq (hsW.At hsPtr) ⋆ bytes (msgPtr + 4#64) verifyData ⋆ cell64 outLenPtr ol0 ⋆ R) m' →
          hsW.secret = zeroArr 48 ∧ hsW.client_handshake_secret = zeroArr 48 ∧
          hsW.server_handshake_secret = zeroArr 48 ∧ hsW.ecdhe_private = zeroArr 32 ∧
          hsW.ecdhe_shared = zeroArr 32 ∧ hsW.finished_verified = 1#8 ∧
          hsW.in_handshake = 0#8 ∧ hsW.state = 14#32 ∧ hsW.wait = 1#32 →
          Q (1#32, ()) m'
      else
        ∀ m', (Eq (hsDead.At hsPtr) ⋆ bytes (msgPtr + 4#64) verifyData ⋆
          cell64 outLenPtr alertLen ⋆ R) m' → Q (-51#32, ()) m') :
    Func.wpRoInd ro Γ Ψ srv_fin_verify_and_switch_body
      (hsPtr, msgPtr, ptLen, outPtr, outLenPtr, ()) m Q X := by
  have hZ48 := memzero_const_spec Γ 48 hMemzero
  have hZ32 := memzero_const_spec Γ 32 hMemzero
  have hMeq := memeq_evd_spec Γ (hs.set_expected_verify_data macArr) msgPtr verifyData hMemeq
  have hHl64 : (BitVec.setWidth 64 hs.hash_len).toNat =
      (hs.set_expected_verify_data macArr).hash_len.toNat := by
    simp [SSL_HANDSHAKE.set_expected_verify_data]; have := hs.hash_len.isLt; omega
  have hHlEvd : (hs.set_expected_verify_data macArr).hash_len = hs.hash_len := rfl
  dsimp only [Func.wpRoInd, srv_fin_verify_and_switch_body]
  by_cases hmatch : verifyData = (arrBytes macArr).take hs.hash_len.toNat
  · rw [ite_eq_left hmatch] at hQ
    let hsW := ((((((((hsSw.set_secret (zeroArr 48)).set_client_handshake_secret
      (zeroArr 48)).set_server_handshake_secret (zeroArr 48)).set_ecdhe_private
      (zeroArr 32)).set_ecdhe_shared (zeroArr 32)).set_finished_verified
      1#8).set_in_handshake 0#8).set_state 14#32).set_wait 1#32
    have hQ' : ∀ m', (Eq (hsW.At hsPtr) ⋆ bytes (msgPtr + 4#64) verifyData ⋆
        cell64 outLenPtr ol0 ⋆ R) m' → Q (1#32, ()) m' :=
      fun m' hm' => hQ m' hm' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    clear hQ
    sym =>
      fsteps_nogrp
      ftactic =>
        rename_i hmSt; have hmSt' := sep_of_eq_m hm hmSt; clear hmSt
        simp only [bv64_sext_zero_raw, BitVec.zero_mul, BitVec.add_zero]
      fcall! hFinMac; fsteps_nogrp; fcall! hMeq
      ftactic => simp only [show (hs.set_expected_verify_data macArr).expected_verify_data =
        macArr from rfl, show (hs.set_expected_verify_data macArr).hash_len = hs.hash_len from
        rfl, hmatch, beq_self_eq_true, ↓reduceIte]
      fsteps_nogrp; fcall! hZ48; fsteps_nogrp; fcall! hTrUpd; fsteps_nogrp
      fcall! hDerRes
      ftactic =>
        refine wpRoInd_intro_disj ?_ fun hmd => ?_
        · refine mem_inter_empty_of_sep
            (P := Eq (hsRes.At hsPtr) ⋆ bytes (msgPtr + 4#64) verifyData ⋆
              cell64 outLenPtr ol0 ⋆ R)
            (Q := cell64 _ (BitVec.setWidth 64 hs.hash_len)) (by framecalc)
            hDisj (fun m2 hm2 => cell64_inter_empty_of_stack (by assumption) (by assumption) hm2)
      fsteps_nogrp; ftactic => simp only [hPmRes, bv64_sext_zero_raw, BitVec.add_zero] at *
      fsteps_nogrp; fcall_ind! hSetR; fsteps_nogrp
      fcall! hZ48; fsteps_nogrp; fcall! hZ48; fsteps_nogrp; fcall! hZ48; fsteps_nogrp
      fcall! hZ32; fsteps_nogrp; fcall! hZ32; fsteps_nogrp
      tactic => first | framecalc | refine stackalloc_exit (H := _) (by framecalc) hQ'
  · rw [ite_eq_right hmatch] at hQ
    sym =>
      fsteps_nogrp
      ftactic =>
        rename_i hmSt; have hmSt' := sep_of_eq_m hm hmSt; clear hmSt
        simp only [bv64_sext_zero_raw, BitVec.zero_mul, BitVec.add_zero]
      fcall! hFinMac; fsteps_nogrp; fcall! hMeq
      ftactic => simp only [show (hs.set_expected_verify_data macArr).expected_verify_data =
        macArr from rfl, show (hs.set_expected_verify_data macArr).hash_len = hs.hash_len from
        rfl, beq_false_of_ne hmatch, Bool.false_eq_true, ↓reduceIte]
      fsteps_nogrp; fcall! hZ48; fsteps_nogrp; fcall! hFailEmit; fsteps_nogrp
      tactic => first | framecalc | refine stackalloc_exit (H := _) (by framecalc) hQ

/-- `bssl_tls13_server_fin_step` absorbs `DEAD` (`hs.dead ≠ 0 ∨ hs.state = 255`) with `-80`. -/
public theorem bssl_tls13_server_fin_step_dead_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hsPtr inPtr inLen outPtr outLenPtr : BitVec 64) (hs : SSL_HANDSHAKE) (ol0 : BitVec 64)
    (hdead : hs.dead ≠ 0#8 ∨ hs.state = 255#32) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr ol0 ⋆ R) m) (Q : Post [i32]) (X : XPost)
    (hQ : ∀ m', (Eq ((hs.set_wait 0#32).At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R) m' →
      Q (-80#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls13_server_fin_step_body
      (hsPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls13_server_fin_step_body]
  by_cases hd : hs.dead ≠ 0#8
  · sym => fsteps_nogrp; tactic => framecalc
  · have hd0 : hs.dead = 0#8 := Classical.not_not.mp hd
    have hst : hs.state = 255#32 := hdead.resolve_left hd
    sym => fsteps_nogrp; tactic => framecalc

/-- `bssl_tls13_server_fin_step` returns `1` immediately when `hs.dead = 0 ∧ hs.state = 14`. -/
public theorem bssl_tls13_server_fin_step_done_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hsPtr inPtr inLen outPtr outLenPtr : BitVec 64) (hs : SSL_HANDSHAKE) (ol0 : BitVec 64)
    (hlive : hs.dead = 0#8) (hdone : hs.state = 14#32) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr ol0 ⋆ R) m) (Q : Post [i32]) (X : XPost)
    (hQ : ∀ m', (Eq ((hs.set_wait 1#32).At hsPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R) m' →
      Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls13_server_fin_step_body
      (hsPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls13_server_fin_step_body]
  sym => fsteps_nogrp; tactic => framecalc

/-- `bssl_tls13_server_fin_step` enforces ChangeCipherSpec (`in[0] = 20`): bad version `in[1] ≠ 3`
emits `-70`, valid 6B CCS below cap `32` increments `empty_record_count`/`consec_ccs_count` and
returns `2`, and CCS at cap `≥ 32` emits encrypted fatal alert `-10`. -/
public theorem bssl_tls13_server_fin_step_ccs_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hsDead : SSL_HANDSHAKE) (alertLen : BitVec 64)
    (hFailEmit : ∀ xs m Q X, bsslFailEmitSpec hsDead alertLen xs m Q X →
      Γ "bssl_tls13_fail_emit" [i64, i32, i64, i64, i8] [i32] xs m Q X)
    (hsPtr inPtr outPtr outLenPtr : BitVec 64) (hs : SSL_HANDSHAKE) (ol0 : BitVec 64)
    (hlive : hs.dead = 0#8) (hnd : hs.state ≠ 255#32) (hnd2 : hs.state ≠ 14#32)
    (hinNN : inPtr ≠ 0#64) (houtNN : outPtr ≠ 0#64)
    (b1 b2 : UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr ol0 ⋆ bytes inPtr [20, b1, b2, 0, 1, 1] ⋆ R) m)
    (Q : Post [i32]) (X : XPost)
    (hQ : if b1 ≠ 3 then
        ∀ m', (Eq (hsDead.At hsPtr) ⋆ cell64 outLenPtr alertLen ⋆
          bytes inPtr [20, b1, b2, 0, 1, 1] ⋆ R) m' → Q (-70#32, ()) m'
      else if hs.empty_record_count.toNat < 32 then
        let c1 := hs.empty_record_count + 1#8
        ∀ m', (Eq (((hs.set_empty_record_count c1).set_consec_ccs_count c1).At hsPtr) ⋆
          cell64 outLenPtr 0#64 ⋆ bytes inPtr [20, b1, b2, 0, 1, 1] ⋆ R) m' → Q (2#32, ()) m'
      else
        ∀ m', (Eq (hsDead.At hsPtr) ⋆ cell64 outLenPtr alertLen ⋆
          bytes inPtr [20, b1, b2, 0, 1, 1] ⋆ R) m' → Q (-10#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls13_server_fin_step_body
      (hsPtr, inPtr, 6#64, outPtr, outLenPtr, ()) m Q X := by
  have hInNe : inPtr.toNat ≠ 0 := fun h => hinNN (BitVec.eq_of_toNat_eq h)
  have hOutNe : outPtr.toNat ≠ 0 := fun h => houtNN (BitVec.eq_of_toNat_eq h)
  have hSp := bytes6_cells inPtr 20 b1 b2 0 1 1
  rw [hSp] at hm
  dsimp only [Func.wpRoInd, bssl_tls13_server_fin_step_body]
  by_cases hb1 : b1 ≠ 3
  · rw [ite_eq_left hb1] at hQ
    have hb1Bv : b1.toBitVec ≠ 3#8 := fun h => hb1 (UInt8.toBitVec_inj.mp h)
    sym => fsteps_nogrp; fcall! hFailEmit; fsteps_nogrp; tactic => rw [hSp]; framecalc
  · rw [ite_eq_right hb1] at hQ
    have hb1Eq : b1 = 3 := Classical.not_not.mp hb1; subst hb1Eq
    by_cases hcap : hs.empty_record_count.toNat < 32
    · rw [ite_eq_left hcap] at hQ
      sym => fsteps_nogrp; tactic => rw [hSp]; framecalc
    · rw [ite_eq_right hcap] at hQ
      sym => fsteps_nogrp; fcall! hFailEmit; fsteps_nogrp; tactic => rw [hSp]; framecalc

/-- `bssl_tls13_server_fin_step` rejects null pointers or short records (`in_len < 5`) with
encrypted fatal alert `-50` (`decode_error`). -/
public theorem bssl_tls13_server_fin_step_step_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hsDead : SSL_HANDSHAKE) (alertLen : BitVec 64)
    (hFailEmit : ∀ xs m Q X, bsslFailEmitSpec hsDead alertLen xs m Q X →
      Γ "bssl_tls13_fail_emit" [i64, i32, i64, i64, i8] [i32] xs m Q X)
    (hsPtr inPtr inLen outPtr outLenPtr : BitVec 64) (hs : SSL_HANDSHAKE) (ol0 : BitVec 64)
    (hlive : hs.dead = 0#8) (hnd : hs.state ≠ 255#32) (hnd2 : hs.state ≠ 14#32)
    (hShort : inPtr = 0#64 ∨ outPtr = 0#64 ∨ inLen.toNat < 5)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (hs.At hsPtr) ⋆ cell64 outLenPtr ol0 ⋆ R) m) (Q : Post [i32]) (X : XPost)
    (hQ : ∀ m', (Eq (hsDead.At hsPtr) ⋆ cell64 outLenPtr alertLen ⋆ R) m' → Q (-50#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls13_server_fin_step_body
      (hsPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls13_server_fin_step_body]
  by_cases hin0 : inPtr = 0#64
  · subst hin0; sym => fsteps_nogrp; fcall! hFailEmit; fsteps_nogrp; tactic => framecalc
  · have hInNe : inPtr.toNat ≠ 0 := fun h => hin0 (BitVec.eq_of_toNat_eq h)
    by_cases hout0 : outPtr = 0#64
    · subst hout0; sym => fsteps_nogrp; fcall! hFailEmit; fsteps_nogrp; tactic => framecalc
    · have hOutNe : outPtr.toNat ≠ 0 := fun h => hout0 (BitVec.eq_of_toNat_eq h)
      have hlt : inLen.toNat < 5 := (hShort.resolve_left hin0).resolve_left hout0
      sym => fsteps_nogrp; fcall! hFailEmit; fsteps_nogrp; tactic => framecalc

/-- Refinement invariant linking concrete `SSL_SERVER_CTX` to `Spec.ServerHandshakeSpecState`. -/
@[expose] public def ServerCtxRefines (ctx : SSL_SERVER_CTX)
    (st : Spec.ServerHandshakeSpecState) : Prop :=
  match st.srvState with
  | .srvReadClientHello => ctx.srv_state = 0#32 ∧ ctx.hs.dead = 0#8
  | .srvReadClientHelloAfterHrr =>
      ctx.srv_state = 1#32 ∧ ctx.hs.dead = 0#8 ∧ ctx.hs.hrr_received ≠ 0#8
  | .srvSendServerHello => ctx.srv_state = 2#32 ∧ ctx.hs.dead = 0#8
  | .srvSendServerFlight => ctx.srv_state = 3#32 ∧ ctx.hs.dead = 0#8
  | .srvReadClientFinished => ctx.srv_state = 4#32 ∧ ctx.hs.dead = 0#8
  | .srvDone => ctx.srv_state = 5#32 ∧ ctx.hs.dead = 0#8 ∧ ctx.hs.finished_verified = 1#8
  | .srvDead => ctx.srv_state = 255#32 ∨ ctx.hs.dead ≠ 0#8

/-- `bssl_tls13_server_step` absorbs `DEAD` (`hs.dead ≠ 0 ∨ ctx.srv_state = 255`) with `-80`,
explicitly refining `Spec.srv_dead_absorbing` (`Spec.tls13ServerStep st ev = st`). -/
public theorem bssl_tls13_server_step_dead_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (ctxPtr inPtr inLen outPtr outLenPtr : BitVec 64) (ctx : SSL_SERVER_CTX)
    (st : Spec.ServerHandshakeSpecState) (ev : Spec.ServerHsEvent) (ol0 : BitVec 64)
    (hStDead : st.srvState = .srvDead) (href : ServerCtxRefines ctx st)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (ctx.At ctxPtr) ⋆ cell64 outLenPtr ol0 ⋆ R) m) (Q : Post [i32]) (X : XPost)
    (hQ : ∀ m', (Eq ((ctx.set_hs_wait 0#32).At ctxPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R) m' →
      Spec.tls13ServerStep st ev = st ∧ ServerCtxRefines (ctx.set_hs_wait 0#32) st →
      Q (-80#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls13_server_step_body
      (ctxPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X := by
  have hAbs := Spec.srv_dead_absorbing st ev hStDead
  have hDead : ctx.srv_state = 255#32 ∨ ctx.hs.dead ≠ 0#8 := by
    simpa [ServerCtxRefines, hStDead] using href
  have hRef' : ServerCtxRefines (ctx.set_hs_wait 0#32) st := by
    rw [ServerCtxRefines, hStDead]; exact hDead
  have hQ' := fun m' hm' => hQ m' hm' ⟨hAbs, hRef'⟩; clear hQ
  dsimp only [Func.wpRoInd, bssl_tls13_server_step_body]
  by_cases hd : ctx.hs.dead ≠ 0#8
  · sym => fsteps_nogrp; tactic => framecalc
  · have hd0 : ctx.hs.dead = 0#8 := Classical.not_not.mp hd
    have hst : ctx.srv_state = 255#32 := hDead.resolve_right hd
    sym => fsteps_nogrp; tactic => framecalc

/-- `bssl_tls13_server_step` returns `1` immediately in `BSSL_SRV_DONE (5)`. -/
public theorem bssl_tls13_server_step_done_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (ctxPtr inPtr inLen outPtr outLenPtr : BitVec 64) (ctx : SSL_SERVER_CTX) (ol0 : BitVec 64)
    (hlive : ctx.hs.dead = 0#8) (hdone : ctx.srv_state = 5#32)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (ctx.At ctxPtr) ⋆ cell64 outLenPtr ol0 ⋆ R) m) (Q : Post [i32]) (X : XPost)
    (hQ : ∀ m', (Eq ((ctx.set_hs_wait 1#32).At ctxPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R) m' →
      Q (1#32, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls13_server_step_body
      (ctxPtr, inPtr, inLen, outPtr, outLenPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls13_server_step_body]
  sym => fsteps_nogrp; tactic => framecalc

/-- `bssl_tls13_server_step` in `BSSL_SRV_READ_CLIENT_FINISHED (4)` dispatches through `.callInd`
on `.data.rel.ro` `hs->method->do_handshake`, transitioning `srv_state` to `DONE (5)` on verified
ClientFinished (`hs.state = 14`) or `DEAD (255)` on error, refining `Spec.tls13ServerStep`. -/
public theorem bssl_tls13_server_step_step_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (pmPtr : BitVec 64) (pm : SSL_PROTOCOL_METHOD) (R_ro : Mem 64 → Prop)
    (hro : (Eq (pm.At pmPtr) ⋆ R_ro) ro.mem)
    (hsPost : SSL_HANDSHAKE) (rc : BitVec 32) (olPost : BitVec 64)
    (hU16 : ∀ xs m Q X, chpU16Spec xs m Q X → Γ "fsm_u16" [i64] [i16] xs m Q X)
    (hDoHs : ∀ xs m Q X, (∃ (h0 : SSL_HANDSHAKE) (ol0 : BitVec 64) (R : Mem 64 → Prop),
        (Eq (h0.At xs.1) ⋆ cell64 xs.2.2.2.2.1 ol0 ⋆ R) m ∧
        ∀ m', (Eq (hsPost.At xs.1) ⋆ cell64 xs.2.2.2.2.1 olPost ⋆ R) m' → Q (rc, ()) m') →
      Ψ pm.do_handshake [i64, i64, i64, i64, i64] [i32] xs m Q X)
    (ctxPtr inPtr outPtr outLenPtr : BitVec 64) (ctx : SSL_SERVER_CTX) (ol0 : BitVec 64)
    (b0 b1 b2 : UInt8) (bodyLen : BitVec 16) (body : List UInt8)
    (hSt4 : ctx.srv_state = 4#32) (hlive : ctx.hs.dead = 0#8) (hPm : ctx.hs.method = pmPtr)
    (hinNN : inPtr ≠ 0#64) (hbl : body.length = bodyLen.toNat)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (ctx.At ctxPtr) ⋆ cell64 outLenPtr ol0 ⋆
      bytes inPtr ([b0, b1, b2] ++ u16BeBytes bodyLen ++ body) ⋆ R) m)
    (hDisj : ∀ m', (Eq (ctx.At ctxPtr) ⋆ cell64 outLenPtr 0#64 ⋆
      bytes inPtr ([b0, b1, b2] ++ u16BeBytes bodyLen ++ body) ⋆ R) m' → m'.inter ro.mem = ∅)
    (Q : Post [i32]) (X : XPost)
    (hQ : let ctx1 := ctx.set_hs hsPost
          let ctxF :=
            if rc = 1#32 ∧ hsPost.state = 14#32 then ctx1.set_srv_state 5#32
            else if BitVec.slt rc 0#32 then ctx1.set_srv_state 255#32
            else ctx1
          ∀ m', (Eq (ctxF.At ctxPtr) ⋆ cell64 outLenPtr olPost ⋆
            bytes inPtr ([b0, b1, b2] ++ u16BeBytes bodyLen ++ body) ⋆ R) m' → Q (rc, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_tls13_server_step_body
      (ctxPtr, inPtr, BitVec.ofNat 64 (5 + bodyLen.toNat), outPtr, outLenPtr, ()) m Q X := by
  have hInNe : inPtr.toNat ≠ 0 := fun h => hinNN (BitVec.eq_of_toNat_eq h)
  have hSext3 : BitVec.signExtend 64 (3 : BitVec 32) = 3#64 := rfl
  have hBe : beU16 [UInt8.ofNat (bodyLen.toNat / 256), UInt8.ofNat (bodyLen.toNat % 256)] 0 =
      bodyLen := by simpa [beU16, u16BeBytes] using beU16_u16BeBytes bodyLen
  have hInSp : bytes inPtr ([b0, b1, b2] ++ u16BeBytes bodyLen ++ body) =
      (bytes inPtr [b0, b1, b2] ⋆
        bytes (inPtr + 3#64)
          [UInt8.ofNat (bodyLen.toNat / 256), UInt8.ofNat (bodyLen.toNat % 256)] ⋆
        bytes (inPtr + 5#64) body) := by
    have hL1 := bytes_append_eq inPtr [b0, b1, b2] (u16BeBytes bodyLen ++ body)
      (by simp [u16BeBytes, hbl]; have := bodyLen.isLt; omega)
    have hL2 := bytes_append_eq (inPtr + 3#64) (u16BeBytes bodyLen) body
      (by simp [u16BeBytes, hbl]; have := bodyLen.isLt; omega)
    rw [List.append_assoc, ← hL1,
      show BitVec.ofNat 64 [b0, b1, b2].length = 3#64 from rfl, ← hL2,
      show BitVec.ofNat 64 (u16BeBytes bodyLen).length = 2#64 from rfl, BitVec.add_assoc,
      show (3#64 : BitVec 64) + 2#64 = 5#64 from rfl, sep_assoc]; rfl
  have hLenLt : 5 + bodyLen.toNat < 2 ^ 64 := by have := bodyLen.isLt; omega
  have hIn5 : 5 ≤ (BitVec.ofNat 64 (5 + bodyLen.toNat)).toNat := by
    simp [Nat.mod_eq_of_lt hLenLt]
  have h5Add : 5#64 + BitVec.setWidth 64 bodyLen = BitVec.ofNat 64 (5 + bodyLen.toNat) := by
    apply BitVec.eq_of_toNat_eq; have := bodyLen.isLt
    simp [Nat.mod_eq_of_lt hLenLt, Nat.mod_eq_of_lt (by omega : bodyLen.toNat < 2 ^ 64)]
  rw [hInSp] at hm
  dsimp only [Func.wpRoInd, bssl_tls13_server_step_body]
  dsimp only at hQ
  by_cases hOk : rc = 1#32 ∧ hsPost.state = 14#32
  · rw [ite_eq_left hOk] at hQ
    have hrc1 : rc = 1#32 := hOk.1; have hst14 : hsPost.state = 14#32 := hOk.2
    sym =>
      fsteps_nogrp; ftactic => simp only [hSext3]
      fcall! hU16; ftactic => simp only [hBe, h5Add] at *
      ftactic =>
        refine wpRoInd_intro_disj ?_ fun hmd => ?_; · refine hDisj _ ?_; rw [hInSp]; framecalc
      fsteps_nogrp; ftactic => simp only [hPm] at *
      fsteps_nogrp; fcall_ind! hDoHs; fsteps_nogrp
      tactic => rw [hInSp]; framecalc
  · rw [ite_eq_right hOk] at hQ
    by_cases hNeg : BitVec.slt rc 0#32 = true
    · rw [ite_eq_left hNeg] at hQ
      have hRcNe1 : rc ≠ 1#32 := by intro h; subst h; simp at hNeg
      sym =>
        fsteps_nogrp; ftactic => simp only [hSext3]
        fcall! hU16; ftactic => simp only [hBe, h5Add] at *
        ftactic =>
          refine wpRoInd_intro_disj ?_ fun hmd => ?_; · refine hDisj _ ?_; rw [hInSp]; framecalc
        fsteps_nogrp; ftactic => simp only [hPm] at *
        fsteps_nogrp; fcall_ind! hDoHs; fsteps_nogrp
        tactic => rw [hInSp]; framecalc
    · rw [ite_eq_right hNeg] at hQ
      have hNotNeg : BitVec.slt rc 0#32 = false := Bool.eq_false_iff.mpr hNeg
      by_cases hrc1 : rc = 1#32
      · have hstNe : hsPost.state ≠ 14#32 := fun h => hOk ⟨hrc1, h⟩
        sym =>
          fsteps_nogrp; ftactic => simp only [hSext3]
          fcall! hU16; ftactic => simp only [hBe, h5Add] at *
          ftactic =>
            refine wpRoInd_intro_disj ?_ fun hmd => ?_
            · refine hDisj _ ?_; rw [hInSp]; framecalc
          fsteps_nogrp; ftactic => simp only [hPm] at *
          fsteps_nogrp; fcall_ind! hDoHs; fsteps_nogrp
          tactic => rw [hInSp]; framecalc
      · sym =>
          fsteps_nogrp; ftactic => simp only [hSext3]
          fcall! hU16; ftactic => simp only [hBe, h5Add] at *
          ftactic =>
            refine wpRoInd_intro_disj ?_ fun hmd => ?_
            · refine hDisj _ ?_; rw [hInSp]; framecalc
          fsteps_nogrp; ftactic => simp only [hPm] at *
          fsteps_nogrp; fcall_ind! hDoHs; fsteps_nogrp
          tactic => rw [hInSp]; framecalc

/-! ## 4. Concrete Non-Vacuous Witnesses & `#assert_std3` Audits -/

/-- Concrete non-vacuous witness: 40-byte `.data.rel.ro` `SSL_PROTOCOL_METHOD` table resolution
and `roMethodField_load` for `set_read_state`, `set_write_state`, `do_handshake`. -/
public theorem bssl_srv_method_relro_nonvacuous :
    ∃ (ro : RoState) (p : BitVec 64) (pm : SSL_PROTOCOL_METHOD),
      ro.addr "k_bssl_tls13_server_method__ro_bytes" = some p ∧
      Func.wpRoInd ro (fun _ _ _ _ _ _ _ => False) (fun _ _ _ _ _ _ _ => False)
        bssl_tls13_server_protocol_method_body () ∅ (fun r _ => r = (p, ()))
        (fun _ _ _ _ => False) ∧
      loadVal (roLoadMem ro.mem ∅) i64 (p + BitVec.ofInt 64 16) = some pm.set_read_state ∧
      loadVal (roLoadMem ro.mem ∅) i64 (p + BitVec.ofInt 64 24) = some pm.set_write_state ∧
      loadVal (roLoadMem ro.mem ∅) i64 (p + BitVec.ofInt 64 32) = some pm.do_handshake := by
  let pm : SSL_PROTOCOL_METHOD :=
    ⟨0#8, 0#8, 0x0304#16, 0#32, 0x1000#64, 0x2000#64, 0x3000#64, 0x4000#64⟩
  let p : BitVec 64 := 0x8000#64
  let ro : RoState :=
    { addr := fun s => if s == "k_bssl_tls13_server_method__ro_bytes" then some p else none,
      mem := pm.At p }
  have hro : (Eq (pm.At p) ⋆ emp) ro.mem := by rw [sep_emp]
  have hEmpty : (∅ : Mem 64).inter ro.mem = ∅ := by
    apply Std.ExtHashMap.ext_getElem?; intro k
    change ((∅ : Mem 64) ∩ ro.mem)[k]? = (∅ : Mem 64)[k]?
    simp
  have hl := bssl_srv_method_relro_loads ro p pm emp ∅ hEmpty hro
  exact ⟨ro, p, pm, rfl,
    bssl_tls13_server_protocol_method_wp ro _ _ p rfl ∅ _ _ rfl, hl.1, hl.2.1, hl.2.2⟩

/-- Concrete non-vacuous witness: 10-byte truncated ClientHello rejected with `-50` (`decode_error`)
via `bssl_parse_tls13_ch_raw_wp` and `chpParseChCoreSpec_short`. -/
public theorem bssl_srv_ch_reject_nonvacuous :
    let body := List.replicate 10 (0 : UInt8)
    chpParseChCoreSpec body = .err (-50#32) ∧
    (∃ (m : Mem 64) (Γ : Env),
      Func.wpRoInd RoState.empty Γ (fun _ _ _ _ _ _ _ => False) bssl_parse_tls13_ch_raw_body
        (0x1000#64, 10#64, 0x100a#64, 0x102a#64, 0x1032#64, 0x1052#64, ()) m
        (fun r _ => r = (-50#32, ())) (fun _ _ _ _ => False)) := by
  let body := List.replicate 10 (0 : UInt8)
  let z32 := List.replicate 32 (0 : UInt8)
  let z8 := Int.toBytes 8 (0#64).toInt
  have hsh : chpParseChCoreSpec body = .err (-50#32) := chpParseChCoreSpec_short body (by decide)
  let Γ : Env := fun f as bs xs m Q X =>
    if h : f = "chp_parse_ch_core" ∧ as = [i64, i64, i64, i64, i64, i64] ∧ bs = [i32] then
      chpParseChCoreCallSpec body (h.2.1 ▸ xs) m (h.2.2 ▸ Q) X
    else False
  let allBs := body ++ z32 ++ z8 ++ z32 ++ z8
  refine ⟨hsh, allBs.At 0x1000#64, Γ, ?_⟩
  have hcore : ∀ xs m Q X, chpParseChCoreCallSpec body xs m Q X →
      Γ "chp_parse_ch_core" [i64, i64, i64, i64, i64, i64] [i32] xs m Q X :=
    fun _ _ _ _ h => by simp [Γ, h]
  have hm : (bytes 0x1000#64 body ⋆ bytes 0x100a#64 z32 ⋆ cell64 0x102a#64 0#64 ⋆
      bytes 0x1032#64 z32 ⋆ cell64 0x1052#64 0#64 ⋆ emp) (allBs.At 0x1000#64) := by
    have heq := bytesList_eq 0x1000#64 [body, z32, z8, z32, z8] (by decide)
    have hfl : [body, z32, z8, z32, z8].flatten = allBs := by simp [allBs]
    rw [hfl] at heq
    have hm1 : bytesList 0x1000#64 [body, z32, z8, z32, z8] (allBs.At 0x1000#64) := by
      rw [heq]; rfl
    dsimp only [bytesList] at hm1
    simp only [show body.length = 10 by decide, show z32.length = 32 by decide,
      show z8.length = 8 by decide,
      show (0x1000#64 : BitVec 64) + BitVec.ofNat 64 10 = 0x100a#64 by decide,
      show (0x100a#64 : BitVec 64) + BitVec.ofNat 64 32 = 0x102a#64 by decide,
      show (0x102a#64 : BitVec 64) + BitVec.ofNat 64 8 = 0x1032#64 by decide,
      show (0x1032#64 : BitVec 64) + BitVec.ofNat 64 32 = 0x1052#64 by decide] at hm1
    framecalc using hm1
  refine bssl_parse_tls13_ch_raw_wp RoState.empty Γ _ body hcore
    0x1000#64 10#64 0x100a#64 0x102a#64 0x1032#64 0x1052#64 rfl (by decide) z32 z32 0#64 0#64
    (by decide) (by decide) emp _ hm _ _ ?_
  rw [hsh]; exact ⟨by decide, fun _ _ _ _ _ _ _ => rfl⟩

/-- Concrete non-vacuous witness: `srv_fin_verify_and_switch_wp` verifies a concrete ClientFinished
MAC, hashes ClientFinished before `derive_resumption_secret`, invokes `.callInd set_read_state`,
and wipes all 5 ephemeral secret buffers to `zeroArr`. -/
public theorem bssl_srv_fin_verify_wipe_nonvacuous :
    ∃ (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) (m : Mem 64),
      Func.wpRoInd ro Γ Ψ srv_fin_verify_and_switch_body
        (0x10000#64, 0x10abc#64, 36#64, 0x20000#64, 0x10ae0#64, ()) m
        (fun r m' => r = (1#32, ()) ∧
          ∃ hsF : SSL_HANDSHAKE,
            hsF.secret = zeroArr 48 ∧ hsF.client_handshake_secret = zeroArr 48 ∧
            hsF.server_handshake_secret = zeroArr 48 ∧ hsF.ecdhe_private = zeroArr 32 ∧
            hsF.ecdhe_shared = zeroArr 32 ∧ hsF.finished_verified = 1#8 ∧
            hsF.in_handshake = 0#8 ∧ hsF.state = 14#32 ∧ hsF.wait = 1#32 ∧
            (Eq (hsF.At 0x10000#64) ⋆ bytes 0x10ac0#64 (List.replicate 32 0) ⋆
              cell64 0x10ae0#64 0#64 ⋆ emp) m')
        (fun _ _ _ _ => False) := by
  let pm : SSL_PROTOCOL_METHOD :=
    ⟨0#8, 0#8, 0x0304#16, 0#32, 0x100#64, 0x200#64, 0x300#64, 0x400#64⟩
  let ro : RoState := { addr := fun _ => none, mem := pm.At 0x80000#64 }
  let hs0 : SSL_HANDSHAKE := (hsZero.set_hash_len 32#8).set_method 0x80000#64
  let trCF : SSL_TRANSCRIPT := hs0.transcript
  let vd : List UInt8 := List.replicate 32 0
  let z8 : List UInt8 := Int.toBytes 8 (0#64).toInt
  have hHs0Hlen : hs0.hash_len = 32#8 := rfl
  have hHs0Meth : hs0.method = 0x80000#64 := rfl
  let Γ : Env := fun f as bs xs m Q X =>
    if h1 : f = "bssl_tls13_finished_mac" ∧ as = [i64, i64, i64, i32] ∧ bs = [i32] then
      bsslFinMacHsSpec (zeroArr 48) (h1.2.1 ▸ xs) m (h1.2.2 ▸ Q) X
    else if h2 : f = "bssl_ct_memeq" ∧ as = [i64, i64, i64] ∧ bs = [i64] then
      bsslCtMemeqSpec (h2.2.1 ▸ xs) m (h2.2.2 ▸ Q) X
    else if h3 : f = "bssl_memzero_u8" ∧ as = [i64, i64] ∧ bs = [] then
      bsslMemzeroSpec (h3.2.1 ▸ xs) m (h3.2.2 ▸ Q) X
    else if h4 : f = "bssl_tls13_fail_emit" ∧ as = [i64, i32, i64, i64, i8] ∧ bs = [i32] then
      bsslFailEmitSpec hs0 0#64 (h4.2.1 ▸ xs) m (h4.2.2 ▸ Q) X
    else if h5 : f = "bssl_transcript_update" ∧ as = [i64, i64, i64] ∧ bs = [i32] then
      bsslTrUpdateSpec trCF (h5.2.1 ▸ xs) m (h5.2.2 ▸ Q) X
    else if h6 : f = "bssl_tls13_derive_resumption_secret" ∧ as = [i64] ∧ bs = [i32] then
      bsslDeriveResumpAfterSpec trCF hs0 (h6.2.1 ▸ xs) m (h6.2.2 ▸ Q) X
    else False
  let Ψ : CodeSpecEnv := fun fp as bs xs m Q X =>
    if h : fp = 0x200#64 ∧ as = [i64, i64, i64] ∧ bs = [i32] then
      bsslSetStateIndSpec 1704#64 hs0 (h.2.1 ▸ xs) m (h.2.2 ▸ Q) X
    else False
  let allBs := hs0.toBytes ++ vd ++ z8
  have hAllLen : allBs.length = 2792 := by
    simp only [allBs, List.length_append, SSL_HANDSHAKE.toBytes_length, vd, List.length_replicate,
      show z8.length = 8 by decide]
  have hro : (Eq (pm.At 0x80000#64) ⋆ emp) ro.mem := by rw [sep_emp]
  have hListEq : bytesList 0x10000#64 [hs0.toBytes, vd, z8] = bytes 0x10000#64 allBs := by
    have heq := bytesList_eq 0x10000#64 [hs0.toBytes, vd, z8]
      (by simp [SSL_HANDSHAKE.toBytes_length, vd, show z8.length = 8 by decide])
    simpa [allBs] using heq
  have hm : (Eq (hs0.At 0x10000#64) ⋆ bytes (0x10abc#64 + 4#64) vd ⋆
      cell64 0x10ae0#64 0#64 ⋆ emp) (allBs.At 0x10000#64) := by
    have hm1 : bytesList 0x10000#64 [hs0.toBytes, vd, z8] (allBs.At 0x10000#64) := by
      rw [hListEq]; rfl
    dsimp only [bytesList] at hm1
    simp only [SSL_HANDSHAKE.toBytes_length, show vd.length = 32 by decide,
      show (0x10000#64 : BitVec 64) + BitVec.ofNat 64 2752 = 0x10ac0#64 by decide,
      show (0x10ac0#64 : BitVec 64) + BitVec.ofNat 64 32 = 0x10ae0#64 by decide,
      show (0x10abc#64 : BitVec 64) + 4#64 = 0x10ac0#64 by decide] at hm1 ⊢
    framecalc using hm1
  have hDisj : ∀ m', (Eq (hs0.At 0x10000#64) ⋆ bytes (0x10abc#64 + 4#64) vd ⋆
      cell64 0x10ae0#64 0#64 ⋆ emp) m' → m'.inter ro.mem = ∅ := by
    intro m' hm'
    have hEqM : m' = allBs.At 0x10000#64 := by
      have h1 : bytes 0x10000#64 allBs m' := by
        rw [← hListEq]; dsimp only [bytesList]
        simp only [SSL_HANDSHAKE.toBytes_length, show vd.length = 32 by decide,
          show (0x10000#64 : BitVec 64) + BitVec.ofNat 64 2752 = 0x10ac0#64 by decide,
          show (0x10ac0#64 : BitVec 64) + BitVec.ofNat 64 32 = 0x10ae0#64 by decide]
        rw [show (0x10abc#64 : BitVec 64) + 4#64 = 0x10ac0#64 by decide] at hm'
        framecalc using hm'
      exact h1.symm
    rw [hEqM]
    let gap := List.replicate (0x80000 - 0x10000 - 2792) (0 : UInt8)
    have hGapLen : gap.length = 0x80000 - 0x10000 - 2792 := List.length_replicate
    have hSelf : Eq (((allBs ++ gap) ++ pm.toBytes).At 0x10000#64)
        (((allBs ++ gap) ++ pm.toBytes).At 0x10000#64) := rfl
    rw [Mem.At_append_sep (allBs ++ gap) pm.toBytes 0x10000#64
        (by rw [List.length_append, hAllLen, hGapLen, SSL_PROTOCOL_METHOD.toBytes_length]; omega),
      Mem.At_append_sep allBs gap 0x10000#64 (by rw [hAllLen, hGapLen]; omega)] at hSelf
    obtain ⟨mL, mR, _, hdLR, hmL, hmR⟩ := sep_iff.mp hSelf
    obtain ⟨mA, mG, huAG, _, hmA, _⟩ := sep_iff.mp hmL
    have hpmAddr :
        (0x10000#64 : BitVec 64) + BitVec.ofNat 64 (allBs ++ gap).length = 0x80000#64 := by
      rw [List.length_append, hAllLen, hGapLen]; decide
    rw [hpmAddr] at hmR
    have hD1 : mA.inter mR = ∅ := inter_of_union_left (huAG ▸ hdLR)
    rw [← hmA, ← hmR] at hD1; exact hD1
  refine ⟨ro, Γ, Ψ, allBs.At 0x10000#64, ?_⟩
  refine srv_fin_verify_and_switch_wp ro Γ Ψ 0x80000#64 pm emp hro (zeroArr 48) trCF hs0 hs0 hs0
    0#64 hHs0Meth (fun _ _ _ _ h => by simp [Γ, h]) (fun _ _ _ _ h => by simp [Γ, h])
    (fun _ _ _ _ h => by simp [Γ, h]) (fun _ _ _ _ h => by simp [Γ, h])
    (fun _ _ _ _ h => by simp [Γ, h]) (fun _ _ _ _ h => by simp [Γ, h])
    (fun _ _ _ _ h => by dsimp only [Ψ, pm]; simp [h]) 0x10000#64 0x10abc#64 36#64 0x20000#64
    0x10ae0#64 hs0 vd 0#64 (by rw [hHs0Hlen]; decide) (by rw [hHs0Hlen]; decide) emp _ hm hDisj
    _ _ ?_
  have hEqVd : vd = (arrBytes (zeroArr 48)).take hs0.hash_len.toNat := by
    rw [arrBytes_zeroArr, hHs0Hlen]; decide
  rw [ite_eq_left hEqVd]
  dsimp only
  intro m' hm' hw
  exact ⟨rfl, _, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
    hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2,
    by rw [show (0x10abc#64 : BitVec 64) + 4#64 = 0x10ac0#64 by decide] at hm'; exact hm'⟩

/-- Concrete non-vacuous witness: `bssl_tls13_server_step_dead_wp` absorbs a concrete dead
`SSL_SERVER_CTX` with `-80` while matching `Spec.srv_dead_absorbing`. -/
public theorem bssl_srv_dead_absorbing_nonvacuous (ev : Spec.ServerHsEvent) :
    let ctx : SSL_SERVER_CTX :=
      { hs := hsZero.set_dead 1#8, cred := ⟨0#64, 0#64, zeroArr 32, zeroArr 32⟩,
        rbio := 0#64, wbio := 0#64, srv_state := 255#32, send_ccs := 1#32,
        in_buf := 0#64, in_len := 0#64, in_cap := 0#64 }
    let st : Spec.ServerHandshakeSpecState :=
      ⟨.srvDead, .hsError, 80, false, false, none, [], BoringTranscript.empty, none⟩
    Spec.tls13ServerStep st ev = st ∧ ServerCtxRefines ctx st ∧
    (∃ m : Mem 64,
      Func.wpRoInd RoState.empty (fun _ _ _ _ _ _ _ => False) (fun _ _ _ _ _ _ _ => False)
        bssl_tls13_server_step_body (0x10000#64, 0#64, 0#64, 0#64, 0x10b40#64, ()) m
        (fun r _ => r = (-80#32, ())) (fun _ _ _ _ => False)) := by
  let ctx : SSL_SERVER_CTX :=
    { hs := hsZero.set_dead 1#8, cred := ⟨0#64, 0#64, zeroArr 32, zeroArr 32⟩,
      rbio := 0#64, wbio := 0#64, srv_state := 255#32, send_ccs := 1#32,
      in_buf := 0#64, in_len := 0#64, in_cap := 0#64 }
  let st : Spec.ServerHandshakeSpecState :=
    ⟨.srvDead, .hsError, 80, false, false, none, [], BoringTranscript.empty, none⟩
  let z8 : List UInt8 := Int.toBytes 8 (0#64).toInt
  have hRef : ServerCtxRefines ctx st := Or.inl rfl
  refine ⟨Spec.srv_dead_absorbing st ev rfl, hRef, (ctx.toBytes ++ z8).At 0x10000#64, ?_⟩
  have hm : (Eq (ctx.At 0x10000#64) ⋆ cell64 0x10b40#64 0#64 ⋆ emp)
      ((ctx.toBytes ++ z8).At 0x10000#64) := by
    have heq := bytes_append_eq 0x10000#64 ctx.toBytes z8
      (by simp [SSL_SERVER_CTX.toBytes_length, show z8.length = 8 by decide])
    have hm1 : (bytes 0x10000#64 ctx.toBytes ⋆
        bytes (0x10000#64 + BitVec.ofNat 64 ctx.toBytes.length) z8)
        ((ctx.toBytes ++ z8).At 0x10000#64) := by rw [heq]; rfl
    simp only [SSL_SERVER_CTX.toBytes_length,
      show (0x10000#64 : BitVec 64) + BitVec.ofNat 64 2880 = 0x10b40#64 by decide] at hm1
    framecalc using hm1
  exact bssl_tls13_server_step_dead_wp RoState.empty _ _ 0x10000#64 0#64 0#64 0#64 0x10b40#64
    ctx st ev 0#64 rfl hRef emp _ hm _ _ (fun _ _ _ => rfl)

#assert_std3 bytes_append_eq
#assert_std3 bytesList_eq
#assert_std3 wpRoInd_intro_disj
#assert_std3 bssl_emit_tls13_sh_rec_wp
#assert_std3 srv_send_hrr_wp
#assert_std3 srv_install_hs_keys_wp
#assert_std3 srv_install_app_write_wp
#assert_std3 bssl_srv_send_flight_wp
#assert_std3 srv_fin_verify_and_switch_wp
#assert_std3 bssl_tls13_server_fin_step_dead_wp
#assert_std3 bssl_tls13_server_fin_step_done_wp
#assert_std3 bssl_tls13_server_fin_step_ccs_wp
#assert_std3 bssl_tls13_server_fin_step_step_wp
#assert_std3 bssl_tls13_server_step_dead_wp
#assert_std3 bssl_tls13_server_step_done_wp
#assert_std3 bssl_tls13_server_step_step_wp
#assert_std3 bssl_srv_method_relro_nonvacuous
#assert_std3 bssl_srv_ch_reject_nonvacuous
#assert_std3 bssl_srv_fin_verify_wipe_nonvacuous
#assert_std3 bssl_srv_dead_absorbing_nonvacuous

end

end LeanQbe.T.Examples.BoringSsl.Proofs.ServerFlight
