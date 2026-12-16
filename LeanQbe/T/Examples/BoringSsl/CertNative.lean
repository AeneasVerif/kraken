/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Cert
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.RodataLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# Native `.data.rel.ro` Method-Table & Two-Stage `.callInd` Certificates (`BoringSsl.CertNative`)

Architecture-free (`0` ISA imports, `0` `sorry`/`admit`/`native_decide`/`bv_decide`/custom axioms,
`<= std3`) continuation of `BoringSsl.Cert` proving closed `QbeCallSpecRoAt` certificates on
`bsslTls13NativeMod` by extracting `k_bssl_tls13_method__ro_bytes` directly from
`RoConformsAt bsslTls13NativeMod ro`:
- `bsslExpectFlightFnAddr_native_callSpec` (`bssl_native_expect_flight_fnaddr`, `Expr.fnAddr`)
- `bsslExpectFlightInd_native_callSpec` (`bssl_native_expect_flight_ind`,
  `.data.rel.ro` + `callInd`)
- `bsslHsProbe_native_callSpec` (`bssl_native_hs_probe`, 2-stage `.data.rel.ro` + `2x callInd`
  covering both live `BSSL_STATE_DONE` completion `1` and fail-closed `dead ≠ 0` `-80`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.BoringSsl.CertNative

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Native.Std3Guard
open LeanQbe.T.Examples.BoringSsl
open LeanQbe.T.Examples.BoringSsl.DirectCtx
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslX509
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Handshake
open LeanQbe.T.Examples.BoringSsl.Src.Full
open LeanQbe.T.Examples.BoringSsl.Cert
open scoped LeanQbe.T.FC

private theorem bssl_tls13_protocol_method_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (mPtr : BitVec 64) (haddr : ro.addr "k_bssl_tls13_method__ro_bytes" = some mPtr)
    (m : Mem 64) (Q : Post [i64]) (X : XPost) (hQ : Q (mPtr, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_protocol_method_body () m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls13_protocol_method_body, wpRoInd, vals, Arg.val]
  exact ⟨mPtr, haddr, hQ⟩

private theorem bssl_default_x509_method_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (xPtr : BitVec 64) (haddr : ro.addr "k_bssl_x509_method__ro_bytes" = some xPtr)
    (m : Mem 64) (Q : Post [i64]) (X : XPost) (hQ : Q (xPtr, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_default_x509_method_body () m Q X := by
  dsimp only [Func.wpRoInd, bssl_default_x509_method_body, wpRoInd, vals, Arg.val]
  exact ⟨xPtr, haddr, hQ⟩

private theorem bssl_x509_verify_peer_cert_reject_short_wp (ro : RoState) (Γ : Env)
    (Ψ : CodeSpecEnv) (hsPtr msgPtr len : BitVec 64) (m : Mem 64) (hshort : len.toNat < 10)
    (Q : Post [i32]) (X : XPost) (hQ : Q (0#32, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_x509_verify_peer_cert_body (hsPtr, msgPtr, len, ()) m Q X := by
  unfold Func.wpRoInd bssl_x509_verify_peer_cert_body
  refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl ?_ ?_)
  · intro _; exact hQ
  · intro _
    refine FC.Head.head_wpRoInd_let (FC.Head.head_wpRoInd_jnz rfl ?_ ?_)
    · intro _; exact hQ
    · intro hfalse
      dsimp only [vals, Arg.val, liftCmp, CmpOp.evalBits] at hfalse
      simp only [BitVec.ult, decide_eq_false_iff_not] at hfalse
      have h10 : (10 : BitVec 64).toNat = 10 := rfl
      omega

private theorem u64ToLeBytes_len (v : BitVec 64) : (u64ToLeBytes v).length = 8 := rfl

private theorem div_mod_step (n k : Nat) :
    (n / 2 ^ (k + 8)) * 256 + (n / 2 ^ k) % 256 = n / 2 ^ k := by
  rw [Nat.pow_add, show (2 : Nat) ^ 8 = 256 from rfl, ← Nat.div_div_eq_div_mul, Nat.mul_comm,
    Nat.div_add_mod]

private theorem int_ofBytes_u64ToLeBytes (v : BitVec 64) :
    Int.ofBytes (u64ToLeBytes v) = (v.toNat : Int) := by
  have hlt : v.toNat < 2 ^ 64 := v.isLt
  have h255 : ∀ n : Nat, n &&& 0xFF = n % 256 := fun n => Nat.and_two_pow_sub_one_eq_mod n 8
  have hu8 : ∀ n : Nat, (UInt8.ofNat n).toNat = n % 256 := fun n => by simp
  have hnil : Int.ofBytes [] = 0 := rfl
  simp only [u64ToLeBytes, h255, Nat.shiftRight_eq_div_pow, Int.ofBytes_cons, hnil, hu8]
  generalize v.toNat = n at hlt ⊢
  have h8 : n / 2 ^ 56 % 256 = n / 2 ^ 56 := by
    apply Nat.mod_eq_of_lt
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 56)]
    have h64 : 256 * 2 ^ 56 = 2 ^ 64 := by
      rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add]
    omega
  have h7 := div_mod_step n 48
  have h6 := div_mod_step n 40
  have h5 := div_mod_step n 32
  have h4 := div_mod_step n 24
  have h3 := div_mod_step n 16
  have h2 := div_mod_step n 8
  have h1 : n / 2 ^ 8 * 256 + n % 256 = n := by
    rw [show (2 : Nat) ^ 8 = 256 from rfl, Nat.mul_comm, Nat.div_add_mod]
  have hnat : ((((((((0 * 256 + n / 2 ^ 56 % 256 % 256) * 256 +
      n / 2 ^ 48 % 256 % 256) * 256 + n / 2 ^ 40 % 256 % 256) * 256 +
      n / 2 ^ 32 % 256 % 256) * 256 + n / 2 ^ 24 % 256 % 256) * 256 +
      n / 2 ^ 16 % 256 % 256) * 256 + n / 2 ^ 8 % 256 % 256) * 256 +
      n % 256 % 256) = n := by
    simp only [Nat.mod_mod, Nat.zero_mul, Nat.zero_add]
    rw [h8, h7, h6, h5, h4, h3, h2, h1]
  have hcast : ∀ a b : Nat, (a : Int) * 256 + (b : Int) = ((a * 256 + b : Nat) : Int) :=
    fun a b => by rw [Int.natCast_add, Int.natCast_mul]; rfl
  rw [show (0 : Int) = ((0 : Nat) : Int) from rfl]
  repeat rw [hcast]
  exact congrArg Int.ofNat hnat

private theorem loadVal_i64_u64ToLeBytes {p v : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (Eq ((u64ToLeBytes v).At p) ⋆ R) m) :
    loadVal m i64 p = some v := by
  have hli : m.loadInt p 8 = some (Int.ofBytes (u64ToLeBytes v)) :=
    Mem.loadInt_sep (u64ToLeBytes v) p 8 R m h rfl (by decide)
  unfold loadVal
  change (m.loadInt p 8).bind (fun i => some (BitVec.ofInt 64 i)) = some v
  rw [hli, Option.bind_some, int_ofBytes_u64ToLeBytes]
  congr 1
  exact BitVec.eq_of_toNat_eq (by simp)

private theorem loadVal_toBytes_i64_self (p v : BitVec 64) (R : Mem 64 → Prop) (M : Mem 64)
    (h : (Eq (Int.toBytes 8 v.toInt |>.At p) ⋆ R) M) : loadVal M i64 p = some v := by
  have hv := loadVal_toBytes_bits (n := 64) (by decide) h
  rwa [BitVec.ofInt_toInt] at hv

private theorem cert_ui8_toBytes_toInt (b : UInt8) :
    Int.toBytes 1 b.toBitVec.toInt = [b] := by
  by_cases hlt : 2 * b.toBitVec.toNat < 2 ^ 8
  · rw [BitVec.toInt_eq_toNat_of_lt hlt]
    exact cert_ui8_toBytes_one b
  · simp only [BitVec.toInt, hlt, ↓reduceIte]
    dsimp only [Int.toBytes, Int.take]
    have hb : b.toNat < 256 := b.toNat_lt
    have hbt : b.toBitVec.toNat = b.toNat := by simp
    rw [hbt] at hlt ⊢
    rw [show ((2 ^ 8 : Nat) : Int) = 256 from rfl, show (2 : Int) ^ 8 = 256 from rfl]
    have hsub : ((b.toNat : Int) - 256) % 256 = (b.toNat : Int) := by omega
    rw [hsub, Int.toNat_natCast]
    change [UInt8.ofNat b.toNat] = [b]
    rw [UInt8.ofNat_toNat]

private theorem rodataMemAt_mem_extract {roAddr : RoEnv} {ca : CodeAddrEnv} :
    ∀ (ds : List RodataDef) (d : RodataDef), d ∈ ds →
    ∀ {R : Mem 64 → Prop} {m : Mem 64},
      (rodataMemAt roAddr ca ds ⋆ R) m →
      ∃ p bs R', roAddr d.name = some p ∧ d.evalBytesAt roAddr ca = some bs ∧
        (Eq (bs.At p) ⋆ R') m
  | [], _, hd, _, _, _ => nomatch hd
  | _ :: ds, d, hd, R, m, hm => by
    dsimp only [rodataMemAt] at hm
    obtain ⟨m1, m2, hu, hd0, ⟨p, bs, ha, he, _, _, _, hInner⟩, hR⟩ := sep_iff.mp hm
    cases hd with
    | head =>
      have h12 : ((Eq (bs.At p) ⋆ rodataMemAt roAddr ca ds) ⋆ R) m :=
        sep_iff.mpr ⟨m1, m2, hu, hd0, hInner, hR⟩
      exact ⟨p, bs, rodataMemAt roAddr ca ds ⋆ R, ha, he, by fperm h12⟩
    | tail _ htail =>
      have h12 : (rodataMemAt roAddr ca ds ⋆ (Eq (bs.At p) ⋆ R)) m := by
        have h0 : ((Eq (bs.At p) ⋆ rodataMemAt roAddr ca ds) ⋆ R) m :=
          sep_iff.mpr ⟨m1, m2, hu, hd0, hInner, hR⟩
        fperm h0
      exact rodataMemAt_mem_extract ds d htail h12

private def kTls13MethodRodata : RodataDef :=
  { name := "k_bssl_tls13_method__ro_bytes"
    items :=
      [ .bytes ⟨#[0, 0, 4, 3, 0, 0, 0, 0]⟩
      , .fnPtr "bssl_tls13_expect_flight"
      , .fnPtr "bssl_tls13_set_read_state"
      , .fnPtr "bssl_tls13_set_write_state"
      , .fnPtr "bssl_tls13_client_step" ]
    align := 8
    isGlobal := false }

private theorem kTls13MethodRodata_mem_native :
    kTls13MethodRodata ∈ bsslTls13NativeMod.rodata := by
  dsimp only [bsslTls13NativeMod, bsslTls13FullMod, bsslTls13AllRodata, bssl_hs_fsm_rodata]
  simp only [List.mem_append]
  left; left; left; left; right; left; right
  dsimp only [Ssl.Tls13Client.bssl_tls13_client_rodata]
  repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem

private theorem bsslTls13Method_from_ro (ro : RoState)
    (hconf : RoConformsAt bsslTls13NativeMod ro) :
    ∃ mPtr fpExp fpStep,
      ro.addr "k_bssl_tls13_method__ro_bytes" = some mPtr ∧
      ro.codeAddr "bssl_tls13_expect_flight" = some fpExp ∧
      ro.codeAddr "bssl_tls13_client_step" = some fpStep ∧
      (∀ m : Mem 64, ro.mem.inter m = ∅ →
        loadVal (roLoadMem ro.mem m) i64 (mPtr + BitVec.ofInt 64 8) = some fpExp ∧
        loadVal (roLoadMem ro.mem m) i64 (mPtr + BitVec.ofInt 64 32) = some fpStep) := by
  obtain ⟨_, Rro, hroMem⟩ := hconf
  obtain ⟨mPtr, bs, R', hmAddr, hmEval, hSep⟩ :=
    rodataMemAt_mem_extract bsslTls13NativeMod.rodata kTls13MethodRodata
      kTls13MethodRodata_mem_native hroMem
  simp only [kTls13MethodRodata, RodataDef.evalBytesAt, RodataItem.listEvalBytesAt,
    RodataItem.evalBytesAt, bind, Option.bind, pure] at hmEval
  cases hExp : ro.codeAddr "bssl_tls13_expect_flight" with
  | none => simp [hExp] at hmEval
  | some fpExp =>
    rw [hExp] at hmEval; simp only [Option.map_some] at hmEval
    cases hRead : ro.codeAddr "bssl_tls13_set_read_state" with
    | none => simp [hRead] at hmEval
    | some fpR =>
      rw [hRead] at hmEval; simp only [Option.map_some] at hmEval
      cases hWrite : ro.codeAddr "bssl_tls13_set_write_state" with
      | none => simp [hWrite] at hmEval
      | some fpW =>
        rw [hWrite] at hmEval; simp only [Option.map_some] at hmEval
        cases hStep : ro.codeAddr "bssl_tls13_client_step" with
        | none => simp [hStep] at hmEval
        | some fpStep =>
          rw [hStep] at hmEval
          simp only [Option.map_some, List.append_nil, Option.some.injEq] at hmEval
          subst hmEval
          let hdr : List UInt8 := [0, 0, 4, 3, 0, 0, 0, 0]
          have hhdr_len : hdr.length = 8 := rfl
          have hs1 := Mem.At_append_sep hdr (u64ToLeBytes fpExp ++ (u64ToLeBytes fpR ++
            (u64ToLeBytes fpW ++ u64ToLeBytes fpStep))) mPtr (by
              simp only [List.length_append, hhdr_len, u64ToLeBytes_len]; omega)
          have hs2 := Mem.At_append_sep (u64ToLeBytes fpExp) (u64ToLeBytes fpR ++
            (u64ToLeBytes fpW ++ u64ToLeBytes fpStep)) (mPtr + 8#64) (by
              simp only [List.length_append, u64ToLeBytes_len]; omega)
          have hs3 := Mem.At_append_sep (u64ToLeBytes fpR) (u64ToLeBytes fpW ++
            u64ToLeBytes fpStep) (mPtr + 16#64) (by
              simp only [List.length_append, u64ToLeBytes_len]; omega)
          have hs4 := Mem.At_append_sep (u64ToLeBytes fpW) (u64ToLeBytes fpStep)
            (mPtr + 24#64) (by simp only [u64ToLeBytes_len]; omega)
          rw [hhdr_len] at hs1
          rw [u64ToLeBytes_len] at hs2 hs3 hs4
          have h1 : (Eq ((hdr ++ (u64ToLeBytes fpExp ++ (u64ToLeBytes fpR ++
              (u64ToLeBytes fpW ++ u64ToLeBytes fpStep)))).At mPtr) ⋆ R') ro.mem := by
            dsimp only [hdr]
            simpa [List.append_assoc] using hSep
          have h16 : (mPtr + 8#64) + 8#64 = mPtr + 16#64 := by rw [BitVec.add_assoc]; rfl
          have h24 : (mPtr + 16#64) + 8#64 = mPtr + 24#64 := by rw [BitVec.add_assoc]; rfl
          have h32 : (mPtr + 24#64) + 8#64 = mPtr + 32#64 := by rw [BitVec.add_assoc]; rfl
          rw [hs1, hs2, h16, hs3, h24, hs4, h32] at h1
          have hExp_sep : (Eq ((u64ToLeBytes fpExp).At (mPtr + 8#64)) ⋆
              (Eq (hdr.At mPtr) ⋆ Eq ((u64ToLeBytes fpR).At (mPtr + 16#64)) ⋆
                Eq ((u64ToLeBytes fpW).At (mPtr + 24#64)) ⋆
                Eq ((u64ToLeBytes fpStep).At (mPtr + 32#64)) ⋆ R')) ro.mem := by
            fperm h1
          have hStep_sep : (Eq ((u64ToLeBytes fpStep).At (mPtr + 32#64)) ⋆
              (Eq (hdr.At mPtr) ⋆ Eq ((u64ToLeBytes fpExp).At (mPtr + 8#64)) ⋆
                Eq ((u64ToLeBytes fpR).At (mPtr + 16#64)) ⋆
                Eq ((u64ToLeBytes fpW).At (mPtr + 24#64)) ⋆ R')) ro.mem := by
            fperm h1
          refine ⟨mPtr, fpExp, fpStep, hmAddr, rfl, rfl, fun m hdisj => ?_⟩
          have hDisjM : m.inter ro.mem = ∅ := disjoint_symm hdisj
          constructor
          · rw [show BitVec.ofInt 64 8 = 8#64 from rfl]
            exact loadVal_roLoadMem_of_ro hDisjM (loadVal_i64_u64ToLeBytes hExp_sep)
          · rw [show BitVec.ofInt 64 32 = 32#64 from rfl]
            exact loadVal_roLoadMem_of_ro hDisjM (loadVal_i64_u64ToLeBytes hStep_sep)

private def kX509MethodRodata : RodataDef :=
  { name := "k_bssl_x509_method__ro_bytes"
    items :=
      [ .fnPtr "bssl_x509_check_ca"
      , .fnPtr "bssl_x509_cert_clear"
      , .fnPtr "bssl_x509_cert_free"
      , .fnPtr "bssl_x509_session_clear"
      , .fnPtr "bssl_x509_verify_peer_cert" ]
    align := 8
    isGlobal := false }

private theorem kX509MethodRodata_mem_native :
    kX509MethodRodata ∈ bsslTls13NativeMod.rodata := by
  dsimp only [bsslTls13NativeMod, bsslTls13FullMod, bsslTls13AllRodata, bssl_hs_fsm_rodata]
  simp only [List.mem_append]
  left; left; left; left; right; left; left; left
  dsimp only [Ssl.SslX509.bssl_ssl_x509_rodata]
  repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem

private theorem bsslX509Method_from_ro (ro : RoState)
    (hconf : RoConformsAt bsslTls13NativeMod ro) :
    ∃ xmPtr fpVp,
      ro.addr "k_bssl_x509_method__ro_bytes" = some xmPtr ∧
      ro.codeAddr "bssl_x509_verify_peer_cert" = some fpVp ∧
      (∀ m : Mem 64, ro.mem.inter m = ∅ →
        loadVal (roLoadMem ro.mem m) i64 (xmPtr + BitVec.ofInt 64 32) = some fpVp) := by
  obtain ⟨_, Rro, hroMem⟩ := hconf
  obtain ⟨xmPtr, bs, R', hmAddr, hmEval, hSep⟩ :=
    rodataMemAt_mem_extract bsslTls13NativeMod.rodata kX509MethodRodata
      kX509MethodRodata_mem_native hroMem
  simp only [kX509MethodRodata, RodataDef.evalBytesAt, RodataItem.listEvalBytesAt,
    RodataItem.evalBytesAt, bind, Option.bind, pure] at hmEval
  cases hCa : ro.codeAddr "bssl_x509_check_ca" with
  | none => simp [hCa] at hmEval
  | some fpCa =>
    rw [hCa] at hmEval; simp only [Option.map_some] at hmEval
    cases hCc : ro.codeAddr "bssl_x509_cert_clear" with
    | none => simp [hCc] at hmEval
    | some fpCc =>
      rw [hCc] at hmEval; simp only [Option.map_some] at hmEval
      cases hCf : ro.codeAddr "bssl_x509_cert_free" with
      | none => simp [hCf] at hmEval
      | some fpCf =>
        rw [hCf] at hmEval; simp only [Option.map_some] at hmEval
        cases hSc : ro.codeAddr "bssl_x509_session_clear" with
        | none => simp [hSc] at hmEval
        | some fpSc =>
          rw [hSc] at hmEval; simp only [Option.map_some] at hmEval
          cases hVp : ro.codeAddr "bssl_x509_verify_peer_cert" with
          | none => simp [hVp] at hmEval
          | some fpVp =>
            rw [hVp] at hmEval
            simp only [Option.map_some, List.append_nil, Option.some.injEq] at hmEval
            subst hmEval
            have hs1 := Mem.At_append_sep (u64ToLeBytes fpCa) (u64ToLeBytes fpCc ++
              (u64ToLeBytes fpCf ++ (u64ToLeBytes fpSc ++ u64ToLeBytes fpVp))) xmPtr (by
                simp only [List.length_append, u64ToLeBytes_len]; omega)
            have hs2 := Mem.At_append_sep (u64ToLeBytes fpCc) (u64ToLeBytes fpCf ++
              (u64ToLeBytes fpSc ++ u64ToLeBytes fpVp)) (xmPtr + 8#64) (by
                simp only [List.length_append, u64ToLeBytes_len]; omega)
            have hs3 := Mem.At_append_sep (u64ToLeBytes fpCf) (u64ToLeBytes fpSc ++
              u64ToLeBytes fpVp) (xmPtr + 16#64) (by
                simp only [List.length_append, u64ToLeBytes_len]; omega)
            have hs4 := Mem.At_append_sep (u64ToLeBytes fpSc) (u64ToLeBytes fpVp)
              (xmPtr + 24#64) (by simp only [u64ToLeBytes_len]; omega)
            rw [u64ToLeBytes_len] at hs1 hs2 hs3 hs4
            have h1 : (Eq ((u64ToLeBytes fpCa ++ (u64ToLeBytes fpCc ++ (u64ToLeBytes fpCf ++
                (u64ToLeBytes fpSc ++ u64ToLeBytes fpVp)))).At xmPtr) ⋆ R') ro.mem := by
              simpa [List.append_assoc] using hSep
            have h16 : (xmPtr + 8#64) + 8#64 = xmPtr + 16#64 := by rw [BitVec.add_assoc]; rfl
            have h24 : (xmPtr + 16#64) + 8#64 = xmPtr + 24#64 := by rw [BitVec.add_assoc]; rfl
            have h32 : (xmPtr + 24#64) + 8#64 = xmPtr + 32#64 := by rw [BitVec.add_assoc]; rfl
            rw [hs1, hs2, h16, hs3, h24, hs4, h32] at h1
            have hVp_sep : (Eq ((u64ToLeBytes fpVp).At (xmPtr + 32#64)) ⋆
                (Eq ((u64ToLeBytes fpCa).At xmPtr) ⋆
                  Eq ((u64ToLeBytes fpCc).At (xmPtr + 8#64)) ⋆
                  Eq ((u64ToLeBytes fpCf).At (xmPtr + 16#64)) ⋆
                  Eq ((u64ToLeBytes fpSc).At (xmPtr + 24#64)) ⋆ R')) ro.mem := by
              fperm h1
            refine ⟨xmPtr, fpVp, hmAddr, rfl, fun m hdisj => ?_⟩
            rw [show BitVec.ofInt 64 32 = 32#64 from rfl]
            exact loadVal_roLoadMem_of_ro (disjoint_symm hdisj) (loadVal_i64_u64ToLeBytes hVp_sep)

private theorem bssl_bound_of_mem_pre {M : Module} {indBudget : Nat}
    {bounds : List (Sym × Nat)} (hlen : bounds.length = M.fns.length)
    (hb_names : bounds.map Prod.fst = M.fns.map Fn.name)
    {targets : List Sym} (hb_t : bsslTargetsBounded targets indBudget bounds = true)
    {pre post : List Fn} {g f : Fn} (hsp : M.fns = pre ++ g :: post) (hf : f ∈ pre)
    (htgt : f.name ∈ targets) :
    ∃ b ≤ indBudget, (f.sig, b) ∈
      (pre.zipWith (fun q bd => (q.sig, bd))
        ((bounds.map Prod.snd).take pre.length)).reverse := by
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hf
  have hpre_le : pre.length ≤ bounds.length := by rw [hlen, hsp, List.length_append]; omega
  have htk_len : ((bounds.map Prod.snd).take pre.length).length = pre.length := by
    rw [List.length_take, List.length_map]; omega
  refine ⟨bounds[i].2, ?_, ?_⟩
  · have hnm : bounds[i].1 = f.name := by
      have hgi := congrArg (·[i]?) hb_names
      have hi_m : i < M.fns.length := by rw [hsp, List.length_append]; omega
      have hmn : M.fns[i] = f := by
        have hp : M.fns[i] = pre[i] := by simp [hsp, List.getElem_append_left hi]
        rw [hp, heq]
      simp only [List.getElem?_map, List.getElem?_eq_getElem (by omega : i < bounds.length),
        List.getElem?_eq_getElem hi_m, hmn, Option.map_some, Option.some.injEq] at hgi
      exact hgi
    have hbt := List.all_eq_true.mp hb_t bounds[i] (List.getElem_mem (by omega))
    have hc : targets.contains bounds[i].1 = true := List.contains_iff_mem.mpr (hnm ▸ htgt)
    simp only [hc, Bool.not_true, Bool.false_or] at hbt
    simpa using Nat.le_of_ble_eq_true hbt
  · rw [List.mem_reverse, List.mem_iff_getElem]
    refine ⟨i, by rw [List.length_zipWith, htk_len]; omega, ?_⟩
    simp [List.getElem_zipWith, List.getElem_take, heq]

/-- Shared prefix before `bssl_hs_fsm_fns` inside `bsslTls13FullMod.fns`. -/
private def pfxFull : List Fn :=
  bsslCryptoBaseFns ++ bssl_lc_core_fns ++ bssl_lc_evp_fns ++ bssl_rec_fns ++
  bssl_hs_prim_fns ++ bssl_hs_enc_fns ++ bssl_asym_fns

/-- Shared suffix after `bssl_hs_fsm_fns` inside `bsslTls13NativeMod.fns`. -/
private def sfxFull : List Fn :=
  bssl_wire_fns ++ bssl_srv_ch_fns ++ bssl_srv_flight_fns ++
  bssl_srv_fsm_fns ++ bsslNativeWrapperFns

private theorem native_eq_pfx_hs_sfx :
    bsslTls13NativeMod.fns = pfxFull ++ bssl_hs_fsm_fns ++ sfxFull := by
  simp only [bsslTls13NativeMod, bsslTls13FullMod, bsslTls13FullFns, bsslC0ppFns,
    pfxFull, sfxFull, List.append_assoc]

private theorem native_split_hs_at (k : Nat) (f : Fn)
    (h : bssl_hs_fsm_fns = bssl_hs_fsm_fns.take k ++ f :: bssl_hs_fsm_fns.drop (k + 1)) :
    bsslTls13NativeMod.fns =
      (pfxFull ++ bssl_hs_fsm_fns.take k) ++ f :: (bssl_hs_fsm_fns.drop (k + 1) ++ sfxFull) := by
  rw [native_eq_pfx_hs_sfx]
  have h0 := congrArg (fun mid => pfxFull ++ mid ++ sfxFull) h
  simpa only [List.append_assoc, List.cons_append] using h0

private theorem native_split_pm :
    bsslTls13NativeMod.fns =
      (pfxFull ++ bssl_hs_fsm_fns.take 42) ++ bsslTls13ProtocolMethodFn ::
      (bssl_hs_fsm_fns.drop 43 ++ sfxFull) :=
  native_split_hs_at 42 bsslTls13ProtocolMethodFn
    (by dsimp only [bsslTls13ProtocolMethodFn, bssl_hs_fsm_fns]; rfl)

private theorem native_split_hsrun :
    bsslTls13NativeMod.fns =
      (pfxFull ++ bssl_hs_fsm_fns.take 47) ++ bsslSslRunHandshakeFn ::
      (bssl_hs_fsm_fns.drop 48 ++ sfxFull) :=
  native_split_hs_at 47 bsslSslRunHandshakeFn
    (by dsimp only [bsslSslRunHandshakeFn, bssl_hs_fsm_fns]; rfl)

private theorem native_split_hsexp :
    bsslTls13NativeMod.fns =
      (pfxFull ++ bssl_hs_fsm_fns.take 46) ++ bsslHsExpectFlightFn ::
      (bssl_hs_fsm_fns.drop 47 ++ sfxFull) :=
  native_split_hs_at 46 bsslHsExpectFlightFn
    (by dsimp only [bsslHsExpectFlightFn, bssl_hs_fsm_fns]; rfl)

private theorem native_split_ef :
    bsslTls13NativeMod.fns =
      (pfxFull ++ bssl_hs_fsm_fns.take 41) ++ bsslExpectFlightFn ::
      (bssl_hs_fsm_fns.drop 42 ++ sfxFull) :=
  native_split_hs_at 41 bsslExpectFlightFn
    (by dsimp only [bsslExpectFlightFn, bssl_hs_fsm_fns]; rfl)

private theorem native_split_xm :
    bsslTls13NativeMod.fns =
      (pfxFull ++ bssl_hs_fsm_fns.take 43) ++ bsslDefaultX509MethodFn ::
      (bssl_hs_fsm_fns.drop 44 ++ sfxFull) :=
  native_split_hs_at 43 bsslDefaultX509MethodFn
    (by dsimp only [bsslDefaultX509MethodFn, bssl_hs_fsm_fns]; rfl)

private theorem native_split_vp :
    bsslTls13NativeMod.fns =
      (pfxFull ++ bssl_hs_fsm_fns.take 6) ++ bsslX509VerifyPeerCertFn ::
      (bssl_hs_fsm_fns.drop 7 ++ sfxFull) :=
  native_split_hs_at 6 bsslX509VerifyPeerCertFn
    (by dsimp only [bsslX509VerifyPeerCertFn, bssl_hs_fsm_fns]; rfl)

private theorem certNativeArenaDom_65536_to_max {abi : NativeAbi} {ins : NativeInputs}
    (h : nativeArenaDom abi 65536 ins = true) :
    nativeArenaDom abi maxNativeArenaBytes ins = true := by
  unfold nativeArenaDom NativeAbi.guardDom at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨h.1, Nat.le_trans h.2 (by unfold maxNativeArenaBytes; decide)⟩

private theorem hhsexp_mem_hsrun : bsslHsExpectFlightFn ∈ pfxFull ++ bssl_hs_fsm_fns.take 47 := by
  apply List.mem_append_right
  dsimp only [bsslHsExpectFlightFn, bssl_hs_fsm_fns, Ssl.Tls13Client.bssl_tls13_client_fns,
    Ssl.Handshake.bssl_handshake_fns]
  repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem

private theorem hef_mem_hsexp : bsslExpectFlightFn ∈ pfxFull ++ bssl_hs_fsm_fns.take 46 := by
  apply List.mem_append_right
  dsimp only [bsslExpectFlightFn, bssl_hs_fsm_fns, Ssl.Tls13Client.bssl_tls13_client_fns,
    Ssl.Handshake.bssl_handshake_fns]
  repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem

private theorem native_nd : (bsslTls13NativeMod.fns.map Fn.name).Nodup :=
  (List.nodup_append.mp (List.nodup_append.mp bsslTls13NativeMod_allNamesNodup).1).1

private theorem bssl_expect_flight_addrTaken :
    (addrTakenSyms bsslTls13NativeMod).contains "bssl_tls13_expect_flight" = true :=
  mem_addrTakenSyms_of_rodata kTls13MethodRodata_mem_native
    (List.mem_cons_of_mem _ List.mem_cons_self)

private theorem bssl_x509_verify_peer_cert_addrTaken :
    (addrTakenSyms bsslTls13NativeMod).contains "bssl_x509_verify_peer_cert" = true :=
  mem_addrTakenSyms_of_rodata kX509MethodRodata_mem_native
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))

/-- Closed native ABI certificate for `bssl_native_expect_flight_fnaddr` on `bsslTls13NativeMod`. -/
public theorem bsslExpectFlightFnAddr_native_callSpec (indBudget : Nat)
    (bounds : List (Sym × Nat))
    (hlen : bounds.length = bsslTls13NativeMod.fns.length)
    (hb_names : bounds.map Prod.fst = bsslTls13NativeMod.fns.map Fn.name)
    (hb_ef : bsslTargetsBounded ["bssl_tls13_expect_flight"] indBudget bounds = true) :
    QbeCallSpecRoAt bsslTls13NativeMod
      (bsslStratEnv bsslTls13NativeMod indBudget bounds)
      (stratifiedCodeSpecTargets bsslTls13NativeMod
        (bsslStratEnv bsslTls13NativeMod indBudget bounds)
        (addrTakenSyms bsslTls13NativeMod) indBudget bounds)
      "bssl_native_expect_flight_fnaddr"
      bsslExpectFlightAbi bsslExpectFlightDom bsslExpectFlightPost := by
  have hm_ef : bsslExpectFlightFn ∈ bsslTls13NativeMod.fns :=
    native_split_ef ▸ List.mem_append_right _ List.mem_cons_self
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hm_ef
  have hb_le : bounds[i].2 ≤ indBudget := by
    have hnm : bounds[i].1 = "bssl_tls13_expect_flight" := by
      have hgi := congrArg (·[i]?) hb_names
      simp only [List.getElem?_map, List.getElem?_eq_getElem (by omega : i < bounds.length),
        List.getElem?_eq_getElem hi, heq, Option.map_some, Option.some.injEq] at hgi
      simpa [bsslExpectFlightFn, bssl_tls13_expect_flight] using hgi
    have hbt := List.all_eq_true.mp hb_ef bounds[i] (List.getElem_mem (by omega))
    simp only [hnm, List.contains_cons, List.contains_nil, Bool.or_false,
      BEq.refl, Bool.not_true, Bool.false_or] at hbt
    simpa using Nat.le_of_ble_eq_true hbt
  have hb_mem : (bsslExpectFlightFn.sig, bounds[i].2) ∈
      ((bsslTls13NativeMod.fns.zipWith (fun g bd => (g.sig, bd))
        (bounds.map Prod.snd)).reverse.filter
          (fun e => (addrTakenSyms bsslTls13NativeMod).contains e.1.1)) := by
    refine List.mem_filter.mpr ⟨?_, bssl_expect_flight_addrTaken⟩
    rw [List.mem_reverse, List.mem_iff_getElem]
    exact ⟨i, by rw [List.length_zipWith, List.length_map, hlen]; omega, by simp [heq]⟩
  have hmem_fn : bsslNativeExpectFnAddrFn ∈ bsslTls13NativeMod.fns := by
    dsimp only [bsslTls13NativeMod]
    exact List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine ⟨bsslNativeExpectFnAddrBody, hmem_fn, by decide,
    fun _ hdom => certNativeArenaDom_65536_to_max ((Bool.and_eq_true _ _).mp
      ((Bool.and_eq_true _ _).mp hdom).1).1,
    fun ro hconf ins hdom inBufs scrBufs hin hscr _ _ m hm _ => ?_⟩
  obtain ⟨_, fpExp, _, _, hfp, _, _⟩ := bsslTls13Method_from_ro ro hconf
  exact bsslExpectFlightFnAddr_wp bsslTls13NativeMod (addrTakenSyms bsslTls13NativeMod)
    indBudget bounds native_nd hlen native_split_ef
    ⟨bounds[i].2, hb_le, hb_mem⟩ ro hconf ⟨fpExp, hfp⟩ ins hdom inBufs scrBufs hin hscr m hm

private theorem bssl_tls13_expect_flight_dead_byte_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hsPtr : BitVec 64) (deadU : UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq ([deadU].At (hsPtr + 23#64)) ⋆ R) m)
    (Q : Post [i32]) (X : XPost)
    (hQ : Q (if deadU == 0 then 1#32 else 0#32, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_expect_flight_body (hsPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls13_expect_flight_body, wpRoInd, op1, op2, Op.wp, OpCode.wp,
    vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits, i8, i32, i64]
  have hm' := hm
  rw [← cert_ui8_toBytes_one deadU] at hm'
  have hld : loadVal (roLoadMem ro.mem m) i8 (hsPtr + BitVec.ofInt 64 23) =
      some deadU.toBitVec := by
    have h23 : hsPtr + BitVec.ofInt 64 23 = hsPtr + 23#64 := rfl
    rw [h23]
    apply loadVal_roLoadMem_of_mem
    have hbv := loadVal_toBytes_bits (n := 8) (by decide) hm'
    have hnat : BitVec.ofInt 8 (deadU.toNat : Int) = deadU.toBitVec := by
      apply BitVec.eq_of_toNat_eq; simp
    rwa [hnat] at hbv
  intro ⟨J, ⟨⟩⟩ hc
  refine ⟨deadU.toBitVec, hld, ?_⟩
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, cert_ui8_zext32_eq_zero_iff]
  by_cases hz : deadU = 0
  · simp only [hz, beq_self_eq_true, ↓reduceIte] at hQ
    exact ⟨fun _ => hc.1 (1#32, ()) m hQ, fun hne => absurd hz hne⟩
  · have hzf : (deadU == 0) = false := beq_false_of_ne hz
    simp only [hzf, Bool.false_eq_true, ↓reduceIte] at hQ
    exact ⟨fun he => absurd he hz, fun _ => hc.1 (0#32, ()) m hQ⟩

private theorem replicate_append {α : Type _} (n k : Nat) (x : α) :
    List.replicate n x ++ List.replicate k x = List.replicate (n + k) x := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_add]

private theorem cert_hs_scratch_slices (p : BitVec 64) :
    Eq ((List.replicate SSL_HANDSHAKE.sizeof (0 : UInt8)).At p) =
      Eq ((List.replicate 4 (0 : UInt8)).At p) ⋆
      Eq ((List.replicate 4 (0 : UInt8)).At (p + 4#64)) ⋆
      Eq ((List.replicate 15 (0 : UInt8)).At (p + 8#64)) ⋆
      Eq ([0].At (p + 23#64)) ⋆
      Eq ((List.replicate 8 (0 : UInt8)).At (p + 24#64)) ⋆
      Eq ((List.replicate 8 (0 : UInt8)).At (p + 32#64)) ⋆
      Eq ((List.replicate (SSL_HANDSHAKE.sizeof - 40) (0 : UInt8)).At (p + 40#64)) := by
  have ⟨hhsLo, hhsHi⟩ := cert_hs_sizeof_bounds
  have hr : List.replicate SSL_HANDSHAKE.sizeof (0 : UInt8) =
      List.replicate 4 0 ++ (List.replicate 4 0 ++ (List.replicate 15 0 ++ ([0] ++
        (List.replicate 8 0 ++ (List.replicate 8 0 ++
          List.replicate (SSL_HANDSHAKE.sizeof - 40) 0))))) := by
    have h1 : ([0] : List UInt8) = List.replicate 1 (0 : UInt8) := rfl
    rw [h1]
    repeat rw [replicate_append]
    exact congrArg (fun n => List.replicate n (0 : UInt8)) (by omega)
  rw [hr]
  have hs1 := Mem.At_append_sep (List.replicate 4 (0 : UInt8))
    (List.replicate 4 0 ++ (List.replicate 15 0 ++ ([0] ++
      (List.replicate 8 0 ++ (List.replicate 8 0 ++
        List.replicate (SSL_HANDSHAKE.sizeof - 40) 0))))) p (by
      simp only [List.length_append, List.length_cons, List.length_nil,
        List.length_replicate]; omega)
  have hs2 := Mem.At_append_sep (List.replicate 4 (0 : UInt8))
    (List.replicate 15 0 ++ ([0] ++
      (List.replicate 8 0 ++ (List.replicate 8 0 ++
        List.replicate (SSL_HANDSHAKE.sizeof - 40) 0)))) (p + 4#64) (by
      simp only [List.length_append, List.length_cons, List.length_nil,
        List.length_replicate]; omega)
  have hs3 := Mem.At_append_sep (List.replicate 15 (0 : UInt8))
    ([0] ++ (List.replicate 8 0 ++ (List.replicate 8 0 ++
      List.replicate (SSL_HANDSHAKE.sizeof - 40) 0)))
    (p + 8#64) (by
      simp only [List.length_append, List.length_cons, List.length_nil,
        List.length_replicate]; omega)
  have hs4 := Mem.At_append_sep ([0] : List UInt8)
    (List.replicate 8 0 ++ (List.replicate 8 0 ++
      List.replicate (SSL_HANDSHAKE.sizeof - 40) 0)) (p + 23#64) (by
      simp only [List.length_append, List.length_cons, List.length_nil,
        List.length_replicate]; omega)
  have hs5 := Mem.At_append_sep (List.replicate 8 (0 : UInt8))
    (List.replicate 8 0 ++ List.replicate (SSL_HANDSHAKE.sizeof - 40) 0) (p + 24#64) (by
      simp only [List.length_append, List.length_replicate]; omega)
  have hs6 := Mem.At_append_sep (List.replicate 8 (0 : UInt8))
    (List.replicate (SSL_HANDSHAKE.sizeof - 40) (0 : UInt8)) (p + 32#64) (by
      simp only [List.length_replicate]; omega)
  rw [List.length_replicate] at hs1 hs2 hs3 hs5 hs6
  rw [show ([0] : List UInt8).length = 1 from rfl] at hs4
  have ha8 : (p + 4#64) + 4#64 = p + 8#64 := by rw [BitVec.add_assoc]; rfl
  have ha23 : (p + 8#64) + 15#64 = p + 23#64 := by rw [BitVec.add_assoc]; rfl
  have ha24 : (p + 23#64) + 1#64 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
  have ha32 : (p + 24#64) + 8#64 = p + 32#64 := by rw [BitVec.add_assoc]; rfl
  have ha40 : (p + 32#64) + 8#64 = p + 40#64 := by rw [BitVec.add_assoc]; rfl
  rw [hs1]; rw [show p + BitVec.ofNat 64 4 = p + 4#64 from rfl]
  rw [hs2]; rw [show BitVec.ofNat 64 4 = 4#64 from rfl, ha8]
  rw [hs3]; rw [show BitVec.ofNat 64 15 = 15#64 from rfl, ha23]
  rw [hs4]; rw [show BitVec.ofNat 64 1 = 1#64 from rfl, ha24]
  rw [hs5]; rw [show BitVec.ofNat 64 8 = 8#64 from rfl, ha32]
  rw [hs6]; rw [show BitVec.ofNat 64 8 = 8#64 from rfl, ha40]
  simp only [sep_assoc]

@[expose] public def bsslExpectFlightIndAbi : NativeAbi :=
  { args := #[.ptr 0, .scratchPtr 0]
    scratch := #[SSL_HANDSHAKE.sizeof]
    outs := #[] }

private theorem certIndArenaDom_of_expectDom {ins : NativeInputs}
    (h : bsslExpectFlightDom ins = true) :
    nativeArenaDom bsslExpectFlightIndAbi maxNativeArenaBytes ins = true := by
  have ⟨_, hhsHi⟩ := cert_hs_sizeof_bounds
  have h1 := (Bool.and_eq_true _ _).mp h
  have h0 := (Bool.and_eq_true _ _).mp h1.1
  have hsz1 : ins.size = 1 := by simpa using h0.2
  have hga := h0.1
  unfold nativeArenaDom NativeAbi.guardDom at hga ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hga ⊢
  refine ⟨by rw [hsz1]; decide, ?_⟩
  have hsum := hga.2
  simp [bsslExpectFlightAbi] at hsum
  simp only [bsslExpectFlightIndAbi, List.sum_cons, List.sum_nil]
  unfold maxNativeArenaBytes; omega

/-- Closed native ABI contract for `bssl_native_expect_flight_ind` (`hsPtr, scrPtr`):
fetches `k_bssl_tls13_method` from `.data.rel.ro`, stores `hs->method`, and dispatches
`hs_expect_flight` -> `.callInd` to `bssl_tls13_expect_flight`. -/
public theorem bsslExpectFlightInd_native_callSpec (indBudget : Nat) (bounds : List (Sym × Nat))
    (hlen : bounds.length = bsslTls13NativeMod.fns.length)
    (hb_names : bounds.map Prod.fst = bsslTls13NativeMod.fns.map Fn.name)
    (hb_ef : bsslTargetsBounded ["bssl_tls13_expect_flight"] indBudget bounds = true) :
    QbeCallSpecRoAt bsslTls13NativeMod
      (bsslStratEnv bsslTls13NativeMod indBudget bounds)
      (stratifiedCodeSpecTargets bsslTls13NativeMod
        (bsslStratEnv bsslTls13NativeMod indBudget bounds)
        (addrTakenSyms bsslTls13NativeMod) indBudget bounds)
      "bssl_native_expect_flight_ind"
      bsslExpectFlightIndAbi bsslExpectFlightDom bsslExpectFlightPost := by
  have ⟨hhsLo, _⟩ := cert_hs_sizeof_bounds
  have hmem_fn : bsslNativeExpectFlightIndFn ∈ bsslTls13NativeMod.fns := by
    dsimp only [bsslTls13NativeMod]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨bsslNativeExpectFlightIndBody, hmem_fn, by decide,
    fun _ hdom => certIndArenaDom_of_expectDom hdom, ?_⟩
  intro ro hconf ins hdom inBufs scrBufs hin hscr _ _ m hm hdisj
  have h1 := (Bool.and_eq_true _ _).mp hdom
  have h0 := (Bool.and_eq_true _ _).mp h1.1
  have hsz1 : ins.size = 1 := by simpa using h0.2
  have hhsLen := h1.2
  have hlt0 : 0 < ins.size := by omega
  obtain ⟨hinLen, hinElem⟩ := hin
  obtain ⟨hscrLen, hscrElem⟩ := hscr
  cases inBufs with
  | nil => simp [hsz1] at hinLen
  | cons b0 rest0 =>
    cases rest0 with
    | cons _ _ => simp [hsz1] at hinLen
    | nil =>
      cases scrBufs with
      | nil => simp [bsslExpectFlightIndAbi] at hscrLen
      | cons s0 restS =>
        cases restS with
        | cons _ _ => simp [bsslExpectFlightIndAbi] at hscrLen
        | nil =>
          have hb0 : b0.2 = ins[0] := hinElem 0 hlt0
          have hs0 : s0.2 = List.replicate SSL_HANDSHAKE.sizeof 0 :=
            hscrElem 0 (by simp [bsslExpectFlightIndAbi])
          have hlenB : b0.2.length = SSL_HANDSHAKE.sizeof := by
            rw [hb0]; simpa [Array.getElem?_eq_getElem hlt0] using hhsLen
          have hm1 : (Eq (b0.2.At b0.1) ⋆
              Eq ((List.replicate SSL_HANDSHAKE.sizeof (0 : UInt8)).At s0.1)) m := by
            dsimp only [arenaMem] at hm; rw [hs0, sep_emp, sep_emp] at hm; exact hm
          obtain ⟨mPtr, fpExp, _, hmAddr, hfpExp, _, hm_ro_fn⟩ :=
            bsslTls13Method_from_ro ro hconf
          let deadU := b0.2.getD 23 0
          have hm_b0 := cert_sep_slice_focus_23 b0.1 b0.2
            (Eq ((List.replicate SSL_HANDSHAKE.sizeof 0).At s0.1)) m hlenB hm1
          have htake : (b0.2.drop 23).take 1 = [deadU] := by
            have hlt : 23 < b0.2.length := by omega
            dsimp only [deadU]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
            cases hd : b0.2.drop 23 with
            | nil =>
              have hl := congrArg List.length hd
              simp only [List.length_drop, List.length_nil] at hl; omega
            | cons x _ =>
              have hhd : b0.2[23] = x := by
                have := congrArg (·[0]?) hd
                simp [List.getElem?_drop, List.getElem?_eq_getElem hlt] at this
                exact this
              simp [hhd]
          rw [htake, ← cert_ui8_toBytes_one deadU] at hm_b0
          have hld_dead : loadVal (roLoadMem ro.mem m) i8 (b0.1 + BitVec.ofInt 64 23) =
              some deadU.toBitVec := by
            have h23 : b0.1 + BitVec.ofInt 64 23 = b0.1 + 23#64 := rfl
            rw [h23]
            apply loadVal_roLoadMem_of_mem
            have hbv := loadVal_toBytes_bits (n := 8) (by decide) hm_b0
            have hnat : BitVec.ofInt 8 (deadU.toNat : Int) = deadU.toBitVec := by
              apply BitVec.eq_of_toNat_eq; simp
            rwa [hnat] at hbv
          have hm_s0 := hm1
          rw [cert_hs_scratch_slices s0.1] at hm_s0
          have hhm_d : (Eq ([0].At (s0.1 + 23#64)) ⋆
              (Eq ((List.replicate 8 (0 : UInt8)).At (s0.1 + 32#64)) ⋆
                (Eq ((List.replicate 4 0).At s0.1) ⋆ Eq ((List.replicate 4 0).At (s0.1 + 4#64)) ⋆
                  Eq ((List.replicate 15 0).At (s0.1 + 8#64)) ⋆
                  Eq ((List.replicate 8 0).At (s0.1 + 24#64)) ⋆
                  Eq ((List.replicate (SSL_HANDSHAKE.sizeof - 40) 0).At (s0.1 + 40#64)) ⋆
                  Eq (b0.2.At b0.1)))) m := by
            fperm hm_s0
          have hst_d : storeOk m i8 (s0.1 + BitVec.ofInt 64 23) := by
            rw [show BitVec.ofInt 64 23 = 23#64 from rfl]
            exact ⟨_, Mem.loadInt_sep [0] (s0.1 + 23#64) 1 _ m hhm_d rfl (by decide)⟩
          let m1 := storeMem m i8 (s0.1 + BitVec.ofInt 64 23) deadU.toBitVec
          have hm1_d : (Eq (Int.toBytes 1 deadU.toBitVec.toInt |>.At (s0.1 + 23#64)) ⋆
              (Eq ((List.replicate 8 (0 : UInt8)).At (s0.1 + 32#64)) ⋆
                (Eq ((List.replicate 4 0).At s0.1) ⋆ Eq ((List.replicate 4 0).At (s0.1 + 4#64)) ⋆
                  Eq ((List.replicate 15 0).At (s0.1 + 8#64)) ⋆
                  Eq ((List.replicate 8 0).At (s0.1 + 24#64)) ⋆
                  Eq ((List.replicate (SSL_HANDSHAKE.sizeof - 40) 0).At (s0.1 + 40#64)) ⋆
                  Eq (b0.2.At b0.1)))) m1 :=
            Mem.storeInt_sep (s0.1 + 23#64) 1 [0] _ m ⟨hhm_d, rfl⟩ deadU.toBitVec.toInt
          have hm1_meth : (Eq ((List.replicate 8 (0 : UInt8)).At (s0.1 + 32#64)) ⋆
              (Eq (Int.toBytes 1 deadU.toBitVec.toInt |>.At (s0.1 + 23#64)) ⋆
                (Eq ((List.replicate 4 0).At s0.1) ⋆ Eq ((List.replicate 4 0).At (s0.1 + 4#64)) ⋆
                  Eq ((List.replicate 15 0).At (s0.1 + 8#64)) ⋆
                  Eq ((List.replicate 8 0).At (s0.1 + 24#64)) ⋆
                  Eq ((List.replicate (SSL_HANDSHAKE.sizeof - 40) 0).At (s0.1 + 40#64)) ⋆
                  Eq (b0.2.At b0.1)))) m1 := by
            fperm hm1_d
          have hst_m : storeOk m1 i64 (s0.1 + BitVec.ofInt 64 32) := by
            rw [show BitVec.ofInt 64 32 = 32#64 from rfl]
            exact ⟨_, Mem.loadInt_sep (List.replicate 8 0) (s0.1 + 32#64) 8 _ m1 hm1_meth
              rfl (by decide)⟩
          let m2 := storeMem m1 i64 (s0.1 + BitVec.ofInt 64 32) mPtr
          have hm2_raw : (Eq (Int.toBytes 8 mPtr.toInt |>.At (s0.1 + 32#64)) ⋆
              (Eq ([deadU].At (s0.1 + 23#64)) ⋆
                (Eq ((List.replicate 4 0).At s0.1) ⋆ Eq ((List.replicate 4 0).At (s0.1 + 4#64)) ⋆
                  Eq ((List.replicate 15 0).At (s0.1 + 8#64)) ⋆
                  Eq ((List.replicate 8 0).At (s0.1 + 24#64)) ⋆
                  Eq ((List.replicate (SSL_HANDSHAKE.sizeof - 40) 0).At (s0.1 + 40#64)) ⋆
                  Eq (b0.2.At b0.1)))) m2 := by
            have h := Mem.storeInt_sep (s0.1 + 32#64) 8 (List.replicate 8 0) _ m1
              ⟨hm1_meth, rfl⟩ mPtr.toInt
            rwa [cert_ui8_toBytes_toInt deadU] at h
          have hm2_dead : (Eq ([deadU].At (s0.1 + 23#64)) ⋆
              (Eq (Int.toBytes 8 mPtr.toInt |>.At (s0.1 + 32#64)) ⋆
                (Eq ((List.replicate 4 0).At s0.1) ⋆ Eq ((List.replicate 4 0).At (s0.1 + 4#64)) ⋆
                  Eq ((List.replicate 15 0).At (s0.1 + 8#64)) ⋆
                  Eq ((List.replicate 8 0).At (s0.1 + 24#64)) ⋆
                  Eq ((List.replicate (SSL_HANDSHAKE.sizeof - 40) 0).At (s0.1 + 40#64)) ⋆
                  Eq (b0.2.At b0.1)))) m2 := by
            fperm hm2_raw
          have hdisj_m1 : m1.inter ro.mem = ∅ := by
            dsimp only [m1]
            exact storeMem_inter_eq_empty_of_disjoint (disjoint_symm hdisj) hst_d
          have hdisj_m2 : m2.inter ro.mem = ∅ := by
            dsimp only [m2]
            exact storeMem_inter_eq_empty_of_disjoint hdisj_m1 hst_m
          have hro2 := (hm_ro_fn m2 (disjoint_symm hdisj_m2)).1
          have hld_m2 : loadVal (roLoadMem ro.mem m2) i64 (s0.1 + BitVec.ofInt 64 32) =
              some mPtr := by
            rw [show BitVec.ofInt 64 32 = 32#64 from rfl]
            apply loadVal_roLoadMem_of_mem
            exact loadVal_toBytes_i64_self (s0.1 + 32#64) mPtr _ m2 hm2_raw
          obtain ⟨bd, hle, hmem_bd⟩ := bssl_bound_of_mem_pre hlen hb_names hb_ef native_split_hsexp
            hef_mem_hsexp List.mem_cons_self
          dsimp only [Func.wpRoInd, bsslNativeExpectFlightIndBody, wpRoInd, op1, op2, Op.wp,
            OpCode.wp, vals, Arg.val, lift1, lift2, i8, i64, bsslExpectFlightIndAbi,
            nativeArgs, evalNativeArg]
          refine ⟨fun r m' => r.1 = mPtr ∧ m' = m, fun _ _ _ _ => False, ?_, ?_,
            fun _ _ _ _ hf => hf⟩
          · exact bsslStratEnv_of_split native_nd hlen native_split_pm (fun _ _ _ _ =>
              bssl_tls13_protocol_method_wp ro _ _ mPtr hmAddr m _ _ ⟨rfl, rfl⟩)
          · rintro ⟨mP, ⟨⟩⟩ m' ⟨hmP, rfl⟩
            dsimp only at hmP
            subst mP
            refine ⟨deadU.toBitVec, hld_dead, hst_d, hst_m,
              fun r m'' => r.1 = (if deadU == 0 then 1#32 else 0#32) ∧ m'' = m2,
              fun _ _ _ _ => False, ?_, ?_, fun _ _ _ _ hf => hf⟩
            · refine bsslStratEnv_of_split native_nd hlen native_split_hsexp
                (fun _ acc_h hacc_h hpre_h => ?_)
              dsimp only [Func.wpRoInd, hs_expect_flight_body, wpRoInd, op1, op2, Op.wp, OpCode.wp,
                vals, Arg.val, lift1, lift2, i64]
              refine ⟨mPtr, hld_m2, fpExp, hro2,
                fun r m'' => r.1 = (if deadU == 0 then 1#32 else 0#32) ∧ m'' = m2,
                fun _ _ _ _ => False,
                Or.inr ⟨(bsslExpectFlightFn.sig, bd), by rwa [hacc_h], rfl, rfl, hle, hfpExp, ?_⟩,
                fun r m'' h => h, fun _ _ _ _ hf => hf⟩
              dsimp only [Fn.sig]
              have hpre_ef := hpre_h bsslExpectFlightFn hef_mem_hsexp
              dsimp only [bsslExpectFlightFn, bssl_tls13_expect_flight] at hpre_ef ⊢
              rw [← hpre_ef]
              exact bsslStratEnv_of_split native_nd hlen native_split_ef (fun _ _ _ _ =>
                bssl_tls13_expect_flight_dead_byte_wp ro _ _ s0.1 deadU _ m2
                  hm2_dead _ _ ⟨rfl, rfl⟩)
            · rintro ⟨r, ⟨⟩⟩ m'' ⟨hr, rfl⟩
              dsimp only at hr
              refine ⟨#[], ⟨rfl, fun _ hj => by simp at hj⟩, ?_⟩
              have hz_ext : BitVec.setWidth 64 r = (if deadU == 0 then 1#64 else 0#64) := by
                rw [hr]; split <;> rfl
              simpa only [bsslExpectFlightPost, Array.getElem?_eq_getElem hlt0, ← hb0, deadU,
                and_true] using hz_ext

@[expose] public def bsslHsProbeAbi : NativeAbi :=
  { args := #[.ptr 0, .scratchPtr 0, .scratchPtr 1]
    scratch := #[SSL_HANDSHAKE.sizeof, 8]
    outs := #[] }

@[expose] public def bsslHsProbeDom : NativeDom :=
  fun ins =>
    nativeArenaDom bsslHsProbeAbi 65536 ins &&
    decide (ins.size = 1) &&
    match ins[0]? with
    | some bs =>
      decide (bs.length = 2) &&
      (!(bs.getD 0 0 == 0) || (bs.getD 1 0 == 14))
    | none => false

@[expose] public def bsslHsProbePost : NativePost :=
  fun ins obs =>
    match ins[0]? with
    | some bs =>
      obs.rc = (if bs.getD 0 0 == 0 then 1#64 else BitVec.ofInt 64 (-80)) ∧
      obs.outs = #[]
    | none => False

/-- Closed native ABI certificate for `bssl_native_hs_probe`: exercises two-stage `.data.rel.ro`
dispatch (`k_bssl_tls13_method.expect_flight` and `do_handshake` = `bssl_tls13_client_step`)
across both live `BSSL_STATE_DONE` completion (`1`) and `dead ≠ 0` absorption (`-80`). -/
public theorem bsslHsProbe_native_callSpec (indBudget : Nat) (bounds : List (Sym × Nat))
    (hlen : bounds.length = bsslTls13NativeMod.fns.length)
    (hb_names : bounds.map Prod.fst = bsslTls13NativeMod.fns.map Fn.name)
    (hb_t : bsslTargetsBounded
      ["bssl_tls13_expect_flight", "bssl_x509_verify_peer_cert"] indBudget bounds = true) :
    QbeCallSpecRoAt bsslTls13NativeMod
      (bsslStratEnv bsslTls13NativeMod indBudget bounds)
      (stratifiedCodeSpecTargets bsslTls13NativeMod
        (bsslStratEnv bsslTls13NativeMod indBudget bounds)
        (addrTakenSyms bsslTls13NativeMod) indBudget bounds)
      "bssl_native_hs_probe" bsslHsProbeAbi bsslHsProbeDom bsslHsProbePost := by
  have hmem_fn : bsslNativeHsProbeFn ∈ bsslTls13NativeMod.fns := by
    dsimp only [bsslTls13NativeMod]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  refine ⟨bsslNativeHsProbeBody, hmem_fn, by decide,
    fun _ hdom => certNativeArenaDom_65536_to_max ((Bool.and_eq_true _ _).mp
      ((Bool.and_eq_true _ _).mp hdom).1).1, ?_⟩
  intro ro hconf ins hdom inBufs scrBufs hin hscr _ _ m hm hdisj
  have h1 := (Bool.and_eq_true _ _).mp hdom
  have h0 := (Bool.and_eq_true _ _).mp h1.1
  have hsz1 : ins.size = 1 := by simpa using h0.2
  have hcfgDom := h1.2
  have hlt0 : 0 < ins.size := by omega
  obtain ⟨hinLen, hinElem⟩ := hin
  obtain ⟨hscrLen, hscrElem⟩ := hscr
  cases inBufs with
  | nil => simp [hsz1] at hinLen
  | cons b0 rest0 =>
    cases rest0 with
    | cons _ _ => simp [hsz1] at hinLen
    | nil =>
      cases scrBufs with
      | nil => simp [bsslHsProbeAbi] at hscrLen
      | cons s0 restS0 =>
        cases restS0 with
        | nil => simp [bsslHsProbeAbi] at hscrLen
        | cons s1 restS1 =>
          cases restS1 with
          | cons _ _ => simp [bsslHsProbeAbi] at hscrLen
          | nil =>
            have hb0 : b0.2 = ins[0] := hinElem 0 hlt0
            have hs0 : s0.2 = List.replicate SSL_HANDSHAKE.sizeof 0 :=
              hscrElem 0 (by simp [bsslHsProbeAbi])
            have hs1 : s1.2 = List.replicate 8 0 := hscrElem 1 (by simp [bsslHsProbeAbi])
            rw [Array.getElem?_eq_getElem hlt0, ← hb0] at hcfgDom
            dsimp only at hcfgDom
            have hcfgP := (Bool.and_eq_true _ _).mp hcfgDom
            have hlen2 : b0.2.length = 2 := by simpa using hcfgP.1
            have hcond : (!(b0.2.getD 0 0 == 0) || (b0.2.getD 1 0 == 14)) = true := hcfgP.2
            cases hcfg : b0.2 with
            | nil => simp [hcfg] at hlen2
            | cons deadB restCfg =>
              cases restCfg with
              | nil => simp [hcfg] at hlen2
              | cons stateB restCfg2 =>
                cases restCfg2 with
                | cons _ _ => simp [hcfg] at hlen2
                | nil =>
                  have hcond' : deadB ≠ 0 ∨ stateB = 14 := by
                    rw [hcfg] at hcond
                    simpa [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq]
                      using hcond
                  have hm0 : (Eq ([deadB, stateB].At b0.1) ⋆
                      (Eq ((List.replicate SSL_HANDSHAKE.sizeof (0 : UInt8)).At s0.1) ⋆
                        Eq ((List.replicate 8 (0 : UInt8)).At s1.1))) m := by
                    dsimp only [arenaMem] at hm; rw [hcfg, hs0, hs1, sep_emp, sep_emp] at hm
                    exact hm
                  have hsep_cfg : Eq ([deadB, stateB].At b0.1) =
                      Eq ([deadB].At b0.1) ⋆ Eq ([stateB].At (b0.1 + 1#64)) := by
                    have h := Mem.At_append_sep [deadB] [stateB] b0.1 (by simp)
                    simp only [List.length_cons, List.length_nil] at h
                    exact h
                  have hm_cfg0 : (Eq ([deadB].At b0.1) ⋆
                      (Eq ([stateB].At (b0.1 + 1#64)) ⋆
                        (Eq ((List.replicate SSL_HANDSHAKE.sizeof 0).At s0.1) ⋆
                          Eq ((List.replicate 8 0).At s1.1)))) m := by
                    rw [hsep_cfg] at hm0; fperm hm0
                  have hld_deadB : loadVal (roLoadMem ro.mem m) i8 b0.1 = some deadB.toBitVec := by
                    have hm_d := hm_cfg0; rw [← cert_ui8_toBytes_one deadB] at hm_d
                    apply loadVal_roLoadMem_of_mem
                    have hbv := loadVal_toBytes_bits (n := 8) (by decide) hm_d
                    have hn : BitVec.ofInt 8 (deadB.toNat : Int) = deadB.toBitVec := by
                      apply BitVec.eq_of_toNat_eq; simp
                    rwa [hn] at hbv
                  have hld_stateB : loadVal (roLoadMem ro.mem m) i8 (b0.1 + BitVec.ofInt 64 1) =
                      some stateB.toBitVec := by
                    have hm_s : (Eq (Int.toBytes 1 (stateB.toNat : Int) |>.At (b0.1 + 1#64)) ⋆
                        (Eq ([deadB].At b0.1) ⋆
                          (Eq ((List.replicate SSL_HANDSHAKE.sizeof 0).At s0.1) ⋆
                            Eq ((List.replicate 8 0).At s1.1)))) m := by
                      rw [cert_ui8_toBytes_one stateB]
                      fperm hm_cfg0
                    rw [show BitVec.ofInt 64 1 = 1#64 from rfl]
                    apply loadVal_roLoadMem_of_mem
                    have hbv := loadVal_toBytes_bits (n := 8) (by decide) hm_s
                    have hn : BitVec.ofInt 8 (stateB.toNat : Int) = stateB.toBitVec := by
                      apply BitVec.eq_of_toNat_eq; simp
                    rwa [hn] at hbv
                  obtain ⟨mPtr, fpExp, fpStep, hmAddr, hfpExp, hfpStep, hm_ro_fn⟩ :=
                    bsslTls13Method_from_ro ro hconf
                  have hm_s0 := hm0
                  rw [cert_hs_scratch_slices s0.1] at hm_s0
                  have hm_st0 : (Eq ((List.replicate 4 (0 : UInt8)).At s0.1) ⋆
                      (Eq ((List.replicate 4 (0 : UInt8)).At (s0.1 + 4#64)) ⋆
                        Eq ((List.replicate 15 (0 : UInt8)).At (s0.1 + 8#64)) ⋆
                        Eq ([0].At (s0.1 + 23#64)) ⋆
                        Eq ((List.replicate 8 (0 : UInt8)).At (s0.1 + 24#64)) ⋆
                        Eq ((List.replicate 8 (0 : UInt8)).At (s0.1 + 32#64)) ⋆
                        Eq ((List.replicate (SSL_HANDSHAKE.sizeof - 40) (0 : UInt8)).At
                          (s0.1 + 40#64)) ⋆
                        Eq ([deadB, stateB].At b0.1) ⋆
                        Eq ((List.replicate 8 (0 : UInt8)).At s1.1))) m := by
                    fperm hm_s0
                  have hst_st : storeOk m i32 s0.1 :=
                    ⟨_, Mem.loadInt_sep (List.replicate 4 0) s0.1 4 _ m hm_st0 rfl (by decide)⟩
                  let st32 : BitVec 32 := BitVec.setWidth 32 stateB.toBitVec
                  let m1 := storeMem m i32 s0.1 st32
                  have hm1_raw : (Eq (Int.toBytes 4 st32.toInt |>.At s0.1) ⋆
                      (Eq ((List.replicate 4 (0 : UInt8)).At (s0.1 + 4#64)) ⋆
                        Eq ((List.replicate 15 (0 : UInt8)).At (s0.1 + 8#64)) ⋆
                        Eq ([0].At (s0.1 + 23#64)) ⋆
                        Eq ((List.replicate 8 (0 : UInt8)).At (s0.1 + 24#64)) ⋆
                        Eq ((List.replicate 8 (0 : UInt8)).At (s0.1 + 32#64)) ⋆
                        Eq ((List.replicate (SSL_HANDSHAKE.sizeof - 40) (0 : UInt8)).At
                          (s0.1 + 40#64)) ⋆
                        Eq ([deadB, stateB].At b0.1) ⋆
                        Eq ((List.replicate 8 (0 : UInt8)).At s1.1))) m1 :=
                    Mem.storeInt_sep s0.1 4 (List.replicate 4 0) _ m ⟨hm_st0, rfl⟩ st32.toInt
                  have hm1_d : (Eq ([0].At (s0.1 + 23#64)) ⋆
                      (Eq (Int.toBytes 4 st32.toInt |>.At s0.1) ⋆
                        Eq ((List.replicate 4 (0 : UInt8)).At (s0.1 + 4#64)) ⋆
                        Eq ((List.replicate 15 (0 : UInt8)).At (s0.1 + 8#64)) ⋆
                        Eq ((List.replicate 8 (0 : UInt8)).At (s0.1 + 24#64)) ⋆
                        Eq ((List.replicate 8 (0 : UInt8)).At (s0.1 + 32#64)) ⋆
                        Eq ((List.replicate (SSL_HANDSHAKE.sizeof - 40) (0 : UInt8)).At
                          (s0.1 + 40#64)) ⋆
                        Eq ([deadB, stateB].At b0.1) ⋆
                        Eq ((List.replicate 8 (0 : UInt8)).At s1.1))) m1 := by
                    fperm hm1_raw
                  have hst_d : storeOk m1 i8 (s0.1 + BitVec.ofInt 64 23) := by
                    rw [show BitVec.ofInt 64 23 = 23#64 from rfl]
                    exact ⟨_, Mem.loadInt_sep [0] (s0.1 + 23#64) 1 _ m1 hm1_d rfl (by decide)⟩
                  let m2 := storeMem m1 i8 (s0.1 + BitVec.ofInt 64 23) deadB.toBitVec
                  have hm2_raw : (Eq ([deadB].At (s0.1 + 23#64)) ⋆
                      (Eq (Int.toBytes 4 st32.toInt |>.At s0.1) ⋆
                        Eq ((List.replicate 4 (0 : UInt8)).At (s0.1 + 4#64)) ⋆
                        Eq ((List.replicate 15 (0 : UInt8)).At (s0.1 + 8#64)) ⋆
                        Eq ((List.replicate 8 (0 : UInt8)).At (s0.1 + 24#64)) ⋆
                        Eq ((List.replicate 8 (0 : UInt8)).At (s0.1 + 32#64)) ⋆
                        Eq ((List.replicate (SSL_HANDSHAKE.sizeof - 40) (0 : UInt8)).At
                          (s0.1 + 40#64)) ⋆
                        Eq ([deadB, stateB].At b0.1) ⋆
                        Eq ((List.replicate 8 (0 : UInt8)).At s1.1))) m2 := by
                    have h := Mem.storeInt_sep (s0.1 + 23#64) 1 [0] _ m1 ⟨hm1_d, rfl⟩
                      deadB.toBitVec.toInt
                    rwa [cert_ui8_toBytes_toInt deadB] at h
                  have hm2_m : (Eq ((List.replicate 8 (0 : UInt8)).At (s0.1 + 32#64)) ⋆
                      (Eq ([deadB].At (s0.1 + 23#64)) ⋆
                        Eq (Int.toBytes 4 st32.toInt |>.At s0.1) ⋆
                        Eq ((List.replicate 4 (0 : UInt8)).At (s0.1 + 4#64)) ⋆
                        Eq ((List.replicate 15 (0 : UInt8)).At (s0.1 + 8#64)) ⋆
                        Eq ((List.replicate 8 (0 : UInt8)).At (s0.1 + 24#64)) ⋆
                        Eq ((List.replicate (SSL_HANDSHAKE.sizeof - 40) (0 : UInt8)).At
                          (s0.1 + 40#64)) ⋆
                        Eq ([deadB, stateB].At b0.1) ⋆
                        Eq ((List.replicate 8 (0 : UInt8)).At s1.1))) m2 := by
                    fperm hm2_raw
                  have hst_m : storeOk m2 i64 (s0.1 + BitVec.ofInt 64 32) := by
                    rw [show BitVec.ofInt 64 32 = 32#64 from rfl]
                    exact ⟨_, Mem.loadInt_sep (List.replicate 8 0) (s0.1 + 32#64) 8 _ m2 hm2_m
                      rfl (by decide)⟩
                  let m3 := storeMem m2 i64 (s0.1 + BitVec.ofInt 64 32) mPtr
                  have hm3_raw := Mem.storeInt_sep (s0.1 + 32#64) 8 (List.replicate 8 0) _ m2
                    ⟨hm2_m, rfl⟩ mPtr.toInt
                  change (Eq (Int.toBytes 8 mPtr.toInt |>.At (s0.1 + 32#64)) ⋆
                      (Eq ([deadB].At (s0.1 + 23#64)) ⋆
                        Eq (Int.toBytes 4 st32.toInt |>.At s0.1) ⋆
                        Eq ((List.replicate 4 (0 : UInt8)).At (s0.1 + 4#64)) ⋆
                        Eq ((List.replicate 15 (0 : UInt8)).At (s0.1 + 8#64)) ⋆
                        Eq ((List.replicate 8 (0 : UInt8)).At (s0.1 + 24#64)) ⋆
                        Eq ((List.replicate (SSL_HANDSHAKE.sizeof - 40) (0 : UInt8)).At
                          (s0.1 + 40#64)) ⋆
                        Eq ([deadB, stateB].At b0.1) ⋆
                        Eq ((List.replicate 8 (0 : UInt8)).At s1.1))) m3 at hm3_raw
                  have hdisj_m1 : m1.inter ro.mem = ∅ := by
                    dsimp only [m1]
                    exact storeMem_inter_eq_empty_of_disjoint (disjoint_symm hdisj) hst_st
                  have hdisj_m2 : m2.inter ro.mem = ∅ := by
                    dsimp only [m2]
                    exact storeMem_inter_eq_empty_of_disjoint hdisj_m1 hst_d
                  have hdisj_m3 : m3.inter ro.mem = ∅ := by
                    dsimp only [m3]
                    exact storeMem_inter_eq_empty_of_disjoint hdisj_m2 hst_m
                  have hro3 := hm_ro_fn m3 (disjoint_symm hdisj_m3)
                  have hm3_dead_tail : (Eq ([deadB].At (s0.1 + 23#64)) ⋆
                      (Eq (Int.toBytes 8 mPtr.toInt |>.At (s0.1 + 32#64)) ⋆
                        (Eq (Int.toBytes 4 st32.toInt |>.At s0.1) ⋆
                          Eq ((List.replicate 4 (0 : UInt8)).At (s0.1 + 4#64)) ⋆
                          Eq ((List.replicate 15 (0 : UInt8)).At (s0.1 + 8#64)) ⋆
                          Eq ((List.replicate 8 (0 : UInt8)).At (s0.1 + 24#64)) ⋆
                          Eq ((List.replicate (SSL_HANDSHAKE.sizeof - 40) (0 : UInt8)).At
                            (s0.1 + 40#64)) ⋆
                          Eq ([deadB, stateB].At b0.1) ⋆
                          Eq ((List.replicate 8 (0 : UInt8)).At s1.1)))) m3 := by
                    fperm hm3_raw
                  have hld3_dead : loadVal (roLoadMem ro.mem m3) i8 (s0.1 + BitVec.ofInt 64 23) =
                      some deadB.toBitVec := by
                    have hsep_d := hm3_dead_tail
                    rw [← cert_ui8_toBytes_one deadB] at hsep_d
                    rw [show BitVec.ofInt 64 23 = 23#64 from rfl]
                    apply loadVal_roLoadMem_of_mem
                    have hbv := loadVal_toBytes_bits (n := 8) (by decide) hsep_d
                    have hn : BitVec.ofInt 8 (deadB.toNat : Int) = deadB.toBitVec := by
                      apply BitVec.eq_of_toNat_eq; simp
                    rwa [hn] at hbv
                  have hm3_wait : (Eq ((List.replicate 4 (0 : UInt8)).At (s0.1 + 4#64)) ⋆
                      (Eq (Int.toBytes 8 mPtr.toInt |>.At (s0.1 + 32#64)) ⋆
                        (Eq ([deadB].At (s0.1 + 23#64)) ⋆
                          Eq (Int.toBytes 4 st32.toInt |>.At s0.1) ⋆
                          Eq ((List.replicate 15 (0 : UInt8)).At (s0.1 + 8#64)) ⋆
                          Eq ((List.replicate 8 (0 : UInt8)).At (s0.1 + 24#64)) ⋆
                          Eq ((List.replicate (SSL_HANDSHAKE.sizeof - 40) (0 : UInt8)).At
                            (s0.1 + 40#64)) ⋆
                          Eq ([deadB, stateB].At b0.1) ⋆
                          Eq ((List.replicate 8 (0 : UInt8)).At s1.1)))) m3 := by
                    fperm hm3_raw
                  have hst3_wait : storeOk m3 i32 (s0.1 + BitVec.ofInt 64 4) := by
                    rw [show BitVec.ofInt 64 4 = 4#64 from rfl]
                    exact ⟨_, Mem.loadInt_sep (List.replicate 4 0) (s0.1 + 4#64) 4 _ m3 hm3_wait
                      rfl (by decide)⟩
                  have hld3_mPtr : loadVal (roLoadMem ro.mem m3) i64 (s0.1 + BitVec.ofInt 64 32) =
                      some mPtr := by
                    rw [show BitVec.ofInt 64 32 = 32#64 from rfl]
                    apply loadVal_roLoadMem_of_mem
                    exact loadVal_toBytes_i64_self (s0.1 + 32#64) mPtr _ m3 hm3_raw
                  obtain ⟨xmPtr, fpVp, hxmAddr, hfpVp, hxm_ro⟩ :=
                    bsslX509Method_from_ro ro hconf
                  obtain ⟨bd_ef, hle_ef, hmem_ef⟩ :=
                    bssl_bound_of_mem_pre hlen hb_names hb_t native_split_hsexp hef_mem_hsexp
                      List.mem_cons_self
                  have hm_vp_fn : bsslX509VerifyPeerCertFn ∈ bsslTls13NativeMod.fns :=
                    native_split_vp ▸ List.mem_append_right _ List.mem_cons_self
                  obtain ⟨ivp, hivp, heq_vp⟩ := List.mem_iff_getElem.mp hm_vp_fn
                  have hle_vp : bounds[ivp].2 ≤ indBudget := by
                    have hnm : bounds[ivp].1 = "bssl_x509_verify_peer_cert" := by
                      have hgi := congrArg (·[ivp]?) hb_names
                      simp only [List.getElem?_map,
                        List.getElem?_eq_getElem (by omega : ivp < bounds.length),
                        List.getElem?_eq_getElem hivp, heq_vp, Option.map_some,
                        Option.some.injEq] at hgi
                      simpa [bsslX509VerifyPeerCertFn, bssl_x509_verify_peer_cert] using hgi
                    have hbt := List.all_eq_true.mp hb_t bounds[ivp] (List.getElem_mem (by omega))
                    simp only [hnm, List.contains_cons, List.contains_nil, Bool.or_false,
                      BEq.refl, Bool.or_true, Bool.not_true, Bool.false_or] at hbt
                    simpa using Nat.le_of_ble_eq_true hbt
                  have hmem_vp_full : (bsslX509VerifyPeerCertFn.sig, bounds[ivp].2) ∈
                      ((bsslTls13NativeMod.fns.zipWith (fun g bd => (g.sig, bd))
                        (bounds.map Prod.snd)).reverse.filter
                          (fun e => (addrTakenSyms bsslTls13NativeMod).contains e.1.1)) := by
                    refine List.mem_filter.mpr ⟨?_, bssl_x509_verify_peer_cert_addrTaken⟩
                    rw [List.mem_reverse, List.mem_iff_getElem]
                    exact ⟨ivp, by rw [List.length_zipWith, List.length_map, hlen]; omega,
                      by simp [heq_vp]⟩
                  dsimp only [Func.wpRoInd, bsslNativeHsProbeBody, wpRoInd, op1, op2, Op.wp,
                    OpCode.wp, vals, Arg.val, lift1, lift2, i8, i32, i64, bsslHsProbeAbi,
                    nativeArgs, evalNativeArg]
                  refine ⟨deadB.toBitVec, hld_deadB, stateB.toBitVec, hld_stateB,
                    fun r m' => r.1 = mPtr ∧ m' = m, fun _ _ _ _ => False, ?_, ?_,
                    fun _ _ _ _ hf => hf⟩
                  · exact bsslStratEnv_of_split native_nd hlen native_split_pm
                      (fun _ _ _ _ =>
                        bssl_tls13_protocol_method_wp ro _ _ mPtr hmAddr m _ _ ⟨rfl, rfl⟩)
                  · rintro ⟨mP, ⟨⟩⟩ m' ⟨hmP, rfl⟩
                    dsimp only at hmP
                    subst mP
                    refine ⟨hst_st, hst_d, hst_m,
                      fun r m'' => r.1 = (if deadB = 0 then 1#32 else -BitVec.ofInt 32 80) ∧
                        (deadB = 0 → m'' = m3),
                      fun _ _ _ _ => False, ?_, ?_, fun _ _ _ _ hf => hf⟩
                    · refine bsslStratEnv_of_split native_nd hlen native_split_hsrun
                        (fun _ acc_run hacc_run hpre_run => ?_)
                      dsimp only [Func.wpRoInd, bssl_ssl_run_handshake_body, wpRoInd, op1, op2,
                        Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
                        CmpOp.evalBits, i8, i32, i64]
                      intro ⟨J, ⟨⟩⟩ hc
                      refine ⟨deadB.toBitVec, hld3_dead, ?_⟩
                      by_cases hdz : deadB = 0
                      · subst hdz
                        have hst14 : stateB = 14 := hcond'.resolve_left (fun h => h rfl)
                        subst hst14
                        have hld3_st : loadVal (roLoadMem ro.mem m3) i32 s0.1 = some 14#32 := by
                          apply loadVal_roLoadMem_of_mem
                          have hsep_s : (Eq (Int.toBytes 4 (14#32 : BitVec 32).toInt |>.At s0.1) ⋆
                              (Eq (Int.toBytes 8 mPtr.toInt |>.At (s0.1 + 32#64)) ⋆
                                Eq ([0].At (s0.1 + 23#64)) ⋆
                                Eq ((List.replicate 4 (0 : UInt8)).At (s0.1 + 4#64)) ⋆
                                Eq ((List.replicate 15 (0 : UInt8)).At (s0.1 + 8#64)) ⋆
                                Eq ((List.replicate 8 (0 : UInt8)).At (s0.1 + 24#64)) ⋆
                                Eq ((List.replicate (SSL_HANDSHAKE.sizeof - 40) (0 : UInt8)).At
                                  (s0.1 + 40#64)) ⋆
                                Eq ([0, 14].At b0.1) ⋆
                                Eq ((List.replicate 8 (0 : UInt8)).At s1.1))) m3 := by
                            rw [show st32 = 14#32 from rfl] at hm3_raw
                            fperm hm3_raw
                          have hv := loadVal_toBytes_bits (n := 32) (by decide) hsep_s
                          rwa [BitVec.ofInt_toInt] at hv
                        constructor
                        · intro ht
                          exfalso; revert ht; dsimp only [liftCmp, CmpOp.evalBits, CmpOp.evalBool]
                          decide
                        · intro _
                          refine ⟨14#32, hld3_st, ?_⟩
                          constructor
                          · intro ht
                            exfalso; revert ht; dsimp only [liftCmp, CmpOp.evalBits, CmpOp.evalBool]
                            decide
                          · intro _
                            refine ⟨fun r m'' => r.1 = 1#32 ∧ m'' = m3,
                              fun _ _ _ _ => False, ?_, ?_, fun _ _ _ _ hf => hf⟩
                            · have hpre_hs := hpre_run bsslHsExpectFlightFn hhsexp_mem_hsrun
                              dsimp only [bsslHsExpectFlightFn, hs_expect_flight] at hpre_hs
                              rw [← hpre_hs]
                              refine bsslStratEnv_of_split native_nd hlen native_split_hsexp
                                (fun _ acc_h hacc_h hpre_h => ?_)
                              dsimp only [Func.wpRoInd, hs_expect_flight_body, wpRoInd, op1, op2,
                                Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i64]
                              refine ⟨mPtr, hld3_mPtr, fpExp, hro3.1,
                                fun r m'' => r.1 = 1#32 ∧ m'' = m3, fun _ _ _ _ => False,
                                Or.inr ⟨(bsslExpectFlightFn.sig, bd_ef), by rwa [hacc_h], rfl, rfl,
                                  hle_ef, hfpExp, ?_⟩,
                                fun r m'' h => h, fun _ _ _ _ hf => hf⟩
                              dsimp only [Fn.sig]
                              have hpre_ef := hpre_h bsslExpectFlightFn hef_mem_hsexp
                              dsimp only [bsslExpectFlightFn, bssl_tls13_expect_flight] at hpre_ef ⊢
                              rw [← hpre_ef]
                              exact bsslStratEnv_of_split native_nd hlen native_split_ef
                                (fun _ _ _ _ =>
                                  bssl_tls13_expect_flight_dead_byte_wp ro _ _ s0.1 0 _ m3
                                    hm3_dead_tail _ _ ⟨rfl, rfl⟩)
                            · rintro ⟨re, ⟨⟩⟩ m'' ⟨hre, rfl⟩
                              dsimp only at hre; subst hre
                              constructor
                              · intro _
                                refine ⟨14#32, hld3_st, ?_⟩
                                constructor
                                · intro _
                                  exact ⟨rfl, fun _ => rfl⟩
                                · intro hf
                                  exfalso; revert hf
                                  dsimp only [liftCmp, CmpOp.evalBits, CmpOp.evalBool]; decide
                              · intro hf
                                exfalso; revert hf
                                dsimp only [liftCmp, CmpOp.evalBits, CmpOp.evalBool]; decide
                      · constructor
                        · intro _
                          refine hc.1 () m3 ⟨hst3_wait, ?_⟩
                          dsimp only [wpRoInd, Op.wp, op1, OpCode.wp, vals, Arg.val, lift1, i32]
                          simp only [hdz, ↓reduceIte]
                          exact ⟨rfl, fun h => False.elim h⟩
                        · intro hf
                          exfalso
                          dsimp only [liftCmp, CmpOp.evalBits, CmpOp.evalBool, Arg.val] at hf
                          rw [decide_eq_false_iff_not] at hf
                          apply hf
                          intro heq
                          exact hdz ((cert_ui8_zext32_eq_zero_iff deadB).mp heq)
                    · rintro ⟨r, ⟨⟩⟩ m'' ⟨hr, hm3_eq⟩
                      dsimp only [OpCode.eq, liftCmp, CmpOp.evalBits, CmpOp.evalBool] at hr ⊢
                      by_cases hdz : deadB = 0
                      · subst hdz
                        have hm_eq := hm3_eq rfl
                        subst hm_eq
                        simp only [↓reduceIte] at hr
                        rw [hr]
                        constructor
                        · intro _
                          refine ⟨fun r m''' => r.1 = xmPtr ∧ m''' = m3,
                            fun _ _ _ _ => False, ?_, ?_, fun _ _ _ _ hf => hf⟩
                          · exact bsslStratEnv_of_split native_nd hlen native_split_xm
                              (fun _ _ _ _ => bssl_default_x509_method_wp ro _ _ xmPtr hxmAddr
                                m3 _ _ ⟨rfl, rfl⟩)
                          · rintro ⟨xP, ⟨⟩⟩ m''' ⟨hxP, rfl⟩
                            dsimp only at hxP; subst hxP
                            refine ⟨fpVp, hxm_ro m3 (disjoint_symm hdisj_m3),
                              fun rx _ => rx.1 = 0#32, fun _ _ _ _ => False, ?_, ?_,
                              fun _ _ _ _ hf => hf⟩
                            · refine Or.inr ⟨(bsslX509VerifyPeerCertFn.sig, bounds[ivp].2),
                                hmem_vp_full, rfl, rfl, hle_vp, hfpVp, ?_⟩
                              dsimp only [Fn.sig]
                              exact bsslStratEnv_of_split native_nd hlen native_split_vp
                                (fun _ _ _ _ => bssl_x509_verify_peer_cert_reject_short_wp ro _ _
                                  s0.1 0#64 9#64 m3 (by decide) _ _ rfl)
                            · rintro ⟨rx, ⟨⟩⟩ m4 hrx
                              dsimp only at hrx
                              rw [hrx]
                              constructor
                              · intro _
                                refine ⟨#[], ⟨rfl, fun _ hj => by simp at hj⟩, ?_⟩
                                simp only [bsslHsProbePost, Array.getElem?_eq_getElem hlt0,
                                  ← hb0, hcfg]
                                have h0 : [0, stateB].getD 0 0 = 0 := rfl
                                rw [h0]; exact ⟨rfl, trivial⟩
                              · intro hf; exfalso; revert hf; decide
                        · intro hf; exfalso; revert hf; decide
                      · have hzf : (deadB == 0) = false := beq_false_of_ne hdz
                        simp only [hdz, ↓reduceIte] at hr
                        rw [hr]
                        constructor
                        · intro ht; exfalso; revert ht; decide
                        · intro _
                          refine ⟨#[], ⟨rfl, fun _ hj => by simp at hj⟩, ?_⟩
                          simp only [bsslHsProbePost, Array.getElem?_eq_getElem hlt0,
                            ← hb0, hcfg]
                          have hget0 : ([deadB, stateB].getD 0 0) = deadB := rfl
                          rw [hget0, hzf]
                          exact ⟨by decide, trivial⟩

#assert_std3 bsslExpectFlightFnAddr_native_callSpec
#assert_std3 bsslExpectFlightInd_native_callSpec
#assert_std3 bsslHsProbe_native_callSpec

end LeanQbe.T.Examples.BoringSsl.CertNative
