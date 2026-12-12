/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Interp
public import LeanQbe.T.Examples.Crypto.CbsCbb.Proofs
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free `QbeUnit`, `NativeProc`, & Parametric `Realization` Certificates (`CbsCbb.Cert`)

Zero ISA imports (`0` `Amd64` / `Arm64` imports, `<= std3` verified via `#assert_std3`):
1. `cbsCbbUnit : QbeUnit`: verified 39-function BoringSSL `CBS` / `CBB` compilation unit.
2. `cbsCbbRoundtripProc : NativeProc`: arch-free verified C ABI procedure
   `cbs_cbb_roundtrip_entry(scr, label, label_len, ctx, ctx_len) -> u64` (`688` B scratch,
   `520` B wire output slice) certifying exact RFC 8446 §7.1 `HkdfLabel` + `u24` + `u8`
   round-trip framing when `label.length ≤ 249 ∧ ctx.length ≤ 255` and clean rejection (`0#64`)
   otherwise.
3. Arch-parametric `Realization sem cbsCbbUnit` lifting theorems (`cbsCbbRoundtrip_realized_sound`,
   `cbsCbbRoundtrip_realized_exists_returns`, `cbsCbbRoundtrip_realized_consistent`) valid for
   both x86-64 (`Amd64.Native.byteSem`) and AArch64 (`Arm64.Native.byteSem`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.CbsCbb

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.ProofUtil

/-! ## 1. Verified `QbeUnit` & Exported Symbols -/

/-- Verified 39-function BoringSSL `CBS` / `CBB` (`bytestring.h`) `QbeUnit`. -/
@[expose] public def cbsCbbUnit : QbeUnit :=
  ⟨cbsCbb_module, cbsCbbEnv, cbsCbbMod_ok⟩

/-- Exported C ABI entry symbols of `cbsCbbUnit`. -/
@[expose] public def cbsCbbExports : List Sym :=
  ["cbs_cbb_roundtrip_entry"]

/-! ## 2. Arena Unpacking & Output Read-Back Helpers -/

private theorem maxArena_lt_pow64 : maxNativeArenaBytes < 2 ^ 64 := by
  unfold maxNativeArenaBytes
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 40 < 64)

private theorem arenaReadsOuts_prefix_at {m' : Mem 64} {p : BitVec 64}
    {scrInit outBs tailBs : List UInt8} {R : Mem 64 → Prop}
    (hlen : outBs.length + tailBs.length ≤ 2 ^ 64)
    (hm' : (Eq ((outBs ++ tailBs).At p) ⋆ R) m') :
    ArenaReadsOuts m' [(p, scrInit)] #[(0, outBs.length)] #[outBs] := by
  rw [eq_append_At p outBs tailBs hlen] at hm'
  have hmOut : (Eq (outBs.At p) ⋆ (Eq (tailBs.At (p + BitVec.ofNat 64 outBs.length)) ⋆ R)) m' :=
    sep_ac hm'
  exact ArenaReadsOuts.singleton (by
    simpa [List.getD] using loadBytes_sep_At (by omega : outBs.length ≤ 2 ^ 64) hmOut)

private theorem list_sum2_le {xs : List (List UInt8)} (h : 2 ≤ xs.length) :
    (xs[0]'(by omega)).length + (xs[1]'(by omega)).length ≤ (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _⟩⟩ <;> simp at h ⊢

/-! ## 3. `cbs_cbb_roundtrip_entry` `NativeAbi`, `NativeDom`, `NativePost`, `QbeCallSpec` -/

@[expose] public def cbsCbbRoundtripAbi : NativeAbi :=
  NativeAbi.ofArgs #[.scratchPtr 0, .ptr 0, .len 0, .ptr 1, .len 1] #[688] #[(0, 520)]

@[expose] public def cbsCbbRoundtripDom : NativeDom :=
  nativeArenaDom cbsCbbRoundtripAbi maxNativeArenaBytes

@[expose] public def cbsCbbRoundtripPost : NativePost :=
  fun ins obs =>
    let expected :=
      encodeU16BE ((encodeHkdfLabel 32 ins[0]! ins[1]!).length + 4) ++
        encodeHkdfLabel 32 ins[0]! ins[1]! ++ [0x01, 0x02, 0x03, 0x04]
    obs.outs.size = 1 ∧
    obs.outs[0]!.length = 520 ∧
    (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
    (obs.rc = 1#64 ↔ ins[0]!.length ≤ 249 ∧ ins[1]!.length ≤ 255) ∧
    (obs.rc = 1#64 → obs.outs[0]!.take expected.length = expected)

public theorem cbsCbbRoundtrip_callSpec :
    QbeCallSpec cbsCbbUnit "cbs_cbb_roundtrip_entry" cbsCbbRoundtripAbi
      cbsCbbRoundtripDom cbsCbbRoundtripPost := by
  refine ⟨cbs_cbb_roundtrip_entry_body,
    by simp [cbsCbbUnit, cbsCbb_module, cbsCbb_fns, cbs_cbb_roundtrip_entry, nativeSig,
      cbsCbbRoundtripAbi, NativeAbi.ofArgs],
    by simp [NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed,
      cbsCbbRoundtripAbi, NativeAbi.ofArgs],
    fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ hscrNW m hm
  have hmaxLt := maxArena_lt_pow64
  have hdom' : cbsCbbRoundtripAbi.guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum +
        cbsCbbRoundtripAbi.scratch.toList.sum ≤ maxNativeArenaBytes)) ins = true := hdom
  have hsum : (ins.toList.map List.length).sum + 688 ≤ maxNativeArenaBytes := by
    have hx := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
    simpa [cbsCbbRoundtripAbi, NativeAbi.ofArgs] using hx
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'
  have hins2 : 2 ≤ ins.size := by
    simp [NativeAbi.wellFormed, cbsCbbRoundtripAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, hscrEq⟩
  have hin2 : 2 ≤ inBufs.length := by omega
  have hscr1 : scrBufs.length = 1 := by
    simpa [cbsCbbRoundtripAbi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
  · simp at hin2
  · simp at hin2
  · rcases scrBufs with _ | ⟨⟨ps, ws0⟩, _ | _⟩
    · simp at hscr1
    · have hb0 : b0 = ins[0] := hinEq 0 (by omega)
      have hb1 : b1 = ins[1] := hinEq 1 (by omega)
      have hi0 : ins[0]! = b0 := by rw [hb0, getElem!_pos ins 0 (by omega)]
      have hi1 : ins[1]! = b1 := by rw [hb1, getElem!_pos ins 1 (by omega)]
      have hws0 : ws0 = List.replicate 688 0 := hscrEq 0 (by decide)
      have hws0Len : ws0.length = 688 := by rw [hws0, List.length_replicate]
      have hscrNoWrap : ps.toNat + 688 < 2 ^ 64 := by
        simpa [hws0Len] using hscrNW (ps, ws0) (by simp)
      have htl : 2 ≤ ins.toList.length := by simpa using hins2
      have hpair := list_sum2_le (xs := ins.toList) htl
      have hlen0 : b0.length = (BitVec.ofNat 64 b0.length).toNat := by
        have hlt : b0.length < 2 ^ 64 := by
          rw [hb0]; change (ins.toList[0]'(by omega)).length < 2 ^ 64; omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      have hlen1 : b1.length = (BitVec.ofNat 64 b1.length).toNat := by
        have hlt : b1.length < 2 ^ 64 := by
          rw [hb1]; change (ins.toList[1]'(by omega)).length < 2 ^ 64; omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      have hm' : (Eq (ws0.At ps) ⋆ Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest) m := by
        dsimp only [arenaMem] at hm; rw [sep_emp] at hm; exact sep_ac hm
      simp only [cbsCbbUnit, nativeArgs, evalNativeArg, cbsCbbRoundtripAbi, NativeAbi.ofArgs,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      refine cbs_cbb_roundtrip_entry_wp cbsCbbEnv cbsCbbEnv_sat _ m _ _
        ⟨ws0, b0, b1, arenaMem inRest, hws0Len, hscrNoWrap, hlen0, hlen1, hm', ?_⟩
      by_cases hbounds : b0.length ≤ 249 ∧ b1.length ≤ 255
      · rw [ite_eq_left hbounds]
        dsimp only
        intro outTail m' houtTailL hmOut
        let hkdf := encodeHkdfLabel 32 b0 b1
        let expected := encodeU16BE (hkdf.length + 4) ++ hkdf ++ [0x01, 0x02, 0x03, 0x04]
        change outTail.length = 688 - expected.length at houtTailL
        change (Eq ((expected ++ outTail).At ps) ⋆ Eq (b0.At p0) ⋆
          Eq (b1.At p1) ⋆ arenaMem inRest) m' at hmOut
        have hhkdfL : hkdf.length = 10 + b0.length + b1.length := by
          simp [hkdf, encodeHkdfLabel, encodeU16BE, asciiBytes]; omega
        have hexpL : expected.length = 16 + b0.length + b1.length := by
          simp [expected, hhkdfL, encodeU16BE]; omega
        have hexp520 : expected.length ≤ 520 := by omega
        let out520 := expected ++ outTail.take (520 - expected.length)
        let tail168 := outTail.drop (520 - expected.length)
        have hout520L : out520.length = 520 := by
          simp [out520, List.length_append, List.length_take_of_le (by omega :
            520 - expected.length ≤ outTail.length)]
          omega
        have hcat : expected ++ outTail = out520 ++ tail168 := by
          simp only [out520, tail168, List.append_assoc, List.take_append_drop]
        have hmOut' : (Eq ((out520 ++ tail168).At ps) ⋆
            (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest)) m' := by
          rw [← hcat]; exact sep_ac hmOut
        have hro := arenaReadsOuts_prefix_at (scrInit := ws0)
          (by rw [← List.length_append, ← hcat, List.length_append, houtTailL]; omega) hmOut'
        rw [hout520L] at hro
        refine ⟨#[out520], hro, ?_⟩
        dsimp only [cbsCbbRoundtripPost]
        rw [hi0, hi1]
        refine ⟨rfl, hout520L, Or.inr rfl, ⟨fun _ => hbounds, fun _ => rfl⟩, fun _ => ?_⟩
        exact List.take_left' rfl
      · rw [ite_eq_right hbounds]
        let out520 := ws0.take 520
        let tail168 := ws0.drop 520
        have hout520L : out520.length = 520 := by simp [out520, hws0Len]
        have hmOut' : (Eq ((out520 ++ tail168).At ps) ⋆
            (Eq (b0.At p0) ⋆ Eq (b1.At p1) ⋆ arenaMem inRest)) m := by
          rw [List.take_append_drop]; exact sep_ac hm'
        have hro := arenaReadsOuts_prefix_at (scrInit := ws0)
          (by rw [← List.length_append, List.take_append_drop, hws0Len]; decide) hmOut'
        rw [hout520L] at hro
        refine ⟨#[out520], hro, ?_⟩
        dsimp only [cbsCbbRoundtripPost]
        rw [hi0, hi1]
        refine ⟨rfl, hout520L, Or.inl rfl,
          ⟨fun h => absurd h (by decide), fun h => absurd h hbounds⟩,
          fun h => absurd h (by decide)⟩
    · simp at hscr1

@[expose] public def cbsCbbRoundtripProc : NativeProc where
  unit := cbsCbbUnit
  fn := "cbs_cbb_roundtrip_entry"
  abi := cbsCbbRoundtripAbi
  dom := cbsCbbRoundtripDom
  post := cbsCbbRoundtripPost
  spec := cbsCbbRoundtrip_callSpec

/-! ## 4. Arch-Parametric `Realization sem cbsCbbUnit` Lifting Theorems (`<= std3`) -/

public theorem cbsCbbRoundtripDom_of_len_le {label ctx : List UInt8}
    (hfit : label.length + ctx.length + 688 ≤ maxNativeArenaBytes) :
    cbsCbbRoundtripDom #[label, ctx] = true := by
  simp only [cbsCbbRoundtripDom, nativeArenaDom, NativeAbi.guardDom,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, cbsCbbRoundtripAbi, NativeAbi.ofArgs]
  · simp only [cbsCbbRoundtripAbi, NativeAbi.ofArgs, List.toList_toArray,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

/-- For ANY machine byte-semantics `sem : NativeSem` (both x86-64 and AArch64),
`cbs_cbb_roundtrip_entry` returns `1#64` iff `label.length ≤ 249 ∧ ctx.length ≤ 255`, and on
success writes the exact RFC 8446 §7.1 `HkdfLabel` + `u24` + `u8` framed wire prefix. -/
public theorem cbsCbbRoundtrip_realized_sound {sem : NativeSem} (R : Realization sem cbsCbbUnit)
    (hexp : "cbs_cbb_roundtrip_entry" ∈ R.exports) {label ctx : List UInt8} {obs : NativeObs}
    (hfit : label.length + ctx.length + 688 ≤ maxNativeArenaBytes)
    (hret : R.image.Returns sem "cbs_cbb_roundtrip_entry" cbsCbbRoundtripAbi #[label, ctx] obs) :
    let expected :=
      encodeU16BE ((encodeHkdfLabel 32 label ctx).length + 4) ++
        encodeHkdfLabel 32 label ctx ++ [0x01, 0x02, 0x03, 0x04]
    obs.outs.size = 1 ∧
    obs.outs[0]!.length = 520 ∧
    (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
    (obs.rc = 1#64 ↔ label.length ≤ 249 ∧ ctx.length ≤ 255) ∧
    (obs.rc = 1#64 → obs.outs[0]!.take expected.length = expected) := by
  have hdom : cbsCbbRoundtripDom #[label, ctx] = true := cbsCbbRoundtripDom_of_len_le hfit
  have hp := CodeImage.post_of_returns (R.lift hexp cbsCbbRoundtrip_callSpec) hdom hret
  have h0 : (#[label, ctx] : NativeInputs)[0]! = label := rfl
  have h1 : (#[label, ctx] : NativeInputs)[1]! = ctx := rfl
  simpa only [cbsCbbRoundtripPost, h0, h1] using hp

/-- Totality on any admitted `(label, ctx)` pair under any `Realization sem cbsCbbUnit`. -/
public theorem cbsCbbRoundtrip_realized_exists_returns {sem : NativeSem}
    (R : Realization sem cbsCbbUnit) (hexp : "cbs_cbb_roundtrip_entry" ∈ R.exports)
    {label ctx : List UInt8}
    (hfit : label.length + ctx.length + 688 ≤ maxNativeArenaBytes) :
    ∃ obs,
      R.image.Returns sem "cbs_cbb_roundtrip_entry" cbsCbbRoundtripAbi #[label, ctx] obs ∧
      cbsCbbRoundtripProc.Returns #[label, ctx] obs ∧
      cbsCbbRoundtripPost #[label, ctx] obs :=
  R.exists_returns (P := cbsCbbRoundtripProc) hexp (cbsCbbRoundtripDom_of_len_le hfit)

/-- Non-vacuity / consistency on any admitted `(label, ctx)` pair under any
`Realization sem cbsCbbUnit`. -/
public theorem cbsCbbRoundtrip_realized_consistent {sem : NativeSem}
    (R : Realization sem cbsCbbUnit) (hexp : "cbs_cbb_roundtrip_entry" ∈ R.exports)
    {label ctx : List UInt8}
    (hfit : label.length + ctx.length + 688 ≤ maxNativeArenaBytes) :
    ¬ QbeCallSpec cbsCbbUnit "cbs_cbb_roundtrip_entry" cbsCbbRoundtripAbi
        cbsCbbRoundtripDom (fun _ _ => False) := by
  intro hfalse
  obtain ⟨obs, hret, _⟩ := cbsCbbRoundtrip_realized_exists_returns R hexp hfit
  exact CodeImage.post_of_returns (R.lift hexp hfalse) (cbsCbbRoundtripDom_of_len_le hfit) hret

/-! ## 5. Kernel Axiom Audit (`<= std3`) -/

#assert_std3 cbsCbbMod_ok
#assert_std3 cbsCbbUnit
#assert_std3 cbsCbbRoundtripProc
#assert_std3 cbsCbbRoundtrip_callSpec
#assert_std3 cbsCbbRoundtrip_realized_sound
#assert_std3 cbsCbbRoundtrip_realized_exists_returns
#assert_std3 cbsCbbRoundtrip_realized_consistent

end LeanQbe.T.Examples.Crypto.CbsCbb
