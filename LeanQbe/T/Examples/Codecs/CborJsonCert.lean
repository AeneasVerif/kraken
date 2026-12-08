/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Codecs.CborProofs
public import LeanQbe.T.Examples.Codecs.JsonProofs
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.Native.Std3Guard
public import LeanQbe.T.Native.Interp
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.FastInterp.LayoutLemmas
import LeanQbe.T.Module

/-!
# Arch-Free Verified CBOR & JSON Certificates (`Codecs.CborJsonCert`)

OS-neutral, ISA-independent (`0` `X64`/`Arm64` imports, `≤ std3`, `0` sorry) verification bundle
wiring RFC 8949 deterministic CBOR (`cbor_encode_bytes`, `cbor_decode_bytes`, `cbor_validate_det`)
and RFC 8259 strict UTF-8 JSON (`json_validate_bytes`, `json_scan_stats`) into:

1. `cborUnit` / `jsonUnit` (`QbeUnit`) and kernel-sound `InterpRealization` instances.
2. `NativeAbi` / `NativeDom` / `NativePost` / `QbeCallSpec` / `NativeProc` for all 5 entrypoints.
3. Arch-parametric `DualArchCborJsonCert`, cross-arch determinism, and dual-arch CBOR round-trip.
4. Single-compile fused `Pack64` `VerifiedMod`s and fuel-free `FastInterp` run theorems (`≤ std3`).
-/

set_option autoImplicit false
set_option linter.unusedVariables true

namespace LeanQbe.T.Examples.Codecs

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.FastInterp
open LeanQbe.T.FC
open scoped LeanQbe.T.FC

@[expose] public section

/-! ## 1. Verified Units & Interpreter Realizations -/

/-- Verified QBE module bundle covering all 28 `cborModule` C0 functions (`≤ std3`). -/
def cborUnit : QbeUnit :=
  ⟨cborModule, cborEnv, cborModule_ok⟩

/-- Kernel-sound interpreter realization for `cborUnit`. -/
@[interp_realization cborUnit]
def cborInterpReal : InterpRealization cborUnit :=
  InterpRealization.ofUnit cborUnit rfl

/-- Verified QBE module bundle covering all 27 `jsonModule` C0 functions (`≤ std3`). -/
def jsonUnit : QbeUnit :=
  ⟨jsonModule, jsonEnv, jsonModule_ok⟩

/-- Kernel-sound interpreter realization for `jsonUnit`. -/
@[interp_realization jsonUnit]
def jsonInterpReal : InterpRealization jsonUnit :=
  InterpRealization.ofUnit jsonUnit rfl

/-! ## 2. Native ABIs, Domains, & Postconditions (CBOR + JSON) -/

/-- Default CBOR encode/decode output buffer capacity (`70000` B, sufficient for 64 KiB + hdr). -/
def defaultCborCap : Nat := 70000

/-- Scratch size (`16384` B = `409` container frames × `40` B) for `cbor_validate_det`. -/
def cborWorkDetBytes : Nat := 16384

/-- Scratch stack capacity (`16384` B = `16384` nested containers) for `json_validate_bytes` /
`json_scan_stats`. -/
def jsonWorkBytes : Nat := 16384

/-- Byte size (`3 × i64` = `24` B) of the JSON stats summary `(valCount, maxDepth, rootKind)`. -/
def jsonStatsOutBytes : Nat := 24

/-- Single-input arena domain helper checking `abi` layout and `extra bs`. -/
def cjBuf1Dom (abi : NativeAbi) (extra : List UInt8 → Bool := fun _ => true) : NativeDom :=
  fun ins =>
    nativeArenaDom abi maxNativeArenaBytes ins &&
      match ins.toList with
      | [bs] => extra bs
      | _ => false

/-- Native ABI for `cbor_encode_bytes(src, src_len, dst, dst_cap, is_text)`. -/
def cborEncodeAbi (isText : Bool) (dstCap : Nat := defaultCborCap) : NativeAbi :=
  NativeAbi.ofArgs
    #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0, .imm (if isText then 1 else 0)]
    #[dstCap] #[(0, dstCap)]

/-- Native ABI for `cbor_decode_bytes(src, src_len, dst, dst_cap, expected_mt)`. -/
def cborDecodeAbi (expectedMt : UInt64) (dstCap : Nat := defaultCborCap) : NativeAbi :=
  NativeAbi.ofArgs
    #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0, .imm expectedMt]
    #[dstCap] #[(0, dstCap)]

/-- Native ABI for `cbor_validate_det(src, src_len, work, work_cap)`. -/
def cborValidateDetAbi (workCap : Nat := cborWorkDetBytes) : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0] #[workCap] #[]

/-- Native ABI for `json_validate_bytes(buf, len, work, work_cap)`. -/
def jsonValidateAbi (workCap : Nat := jsonWorkBytes) : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0] #[workCap] #[]

/-- Native ABI for `json_scan_stats(buf, len, work, work_cap, out_stats)`. -/
def jsonScanStatsAbi (workCap : Nat := jsonWorkBytes) : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0, .scratchPtr 1]
    #[workCap, jsonStatsOutBytes] #[(1, jsonStatsOutBytes)]

/-- Admissible input domain for `cbor_encode_bytes`. -/
def cborEncodeDom (isText : Bool) (dstCap : Nat := defaultCborCap) : NativeDom :=
  cjBuf1Dom (cborEncodeAbi isText dstCap)

/-- Admissible input domain for `cbor_decode_bytes`. -/
def cborDecodeDom (expectedMt : UInt64) (dstCap : Nat := defaultCborCap) : NativeDom :=
  cjBuf1Dom (cborDecodeAbi expectedMt dstCap)

/-- Admissible input domain for `cbor_validate_det`. -/
def cborValidateDetDom (workCap : Nat := cborWorkDetBytes) : NativeDom :=
  cjBuf1Dom (cborValidateDetAbi workCap)

/-- Admissible input domain for `json_validate_bytes`. -/
def jsonValidateDom (workCap : Nat := jsonWorkBytes) : NativeDom :=
  cjBuf1Dom (jsonValidateAbi workCap)

/-- Admissible input domain for `json_scan_stats`. -/
def jsonScanStatsDom (workCap : Nat := jsonWorkBytes) : NativeDom :=
  cjBuf1Dom (jsonScanStatsAbi workCap)

/-- Native postcondition for `cbor_encode_bytes`. -/
def CborEncodeNativePost (isText : Bool) (dstCap : Nat := defaultCborCap) : NativePost :=
  fun ins obs =>
    ∃ (src dst' : List UInt8),
      ins = #[src] ∧ obs.outs = #[dst'] ∧ dst'.length = dstCap ∧
      match cborEncodeBytes isText src with
      | some e =>
        if e.length ≤ dstCap then obs.rc = BitVec.ofNat 64 e.length ∧ dst'.take e.length = e
        else obs.rc = 0xffffffffffffffff#64 ∧ dst' = List.replicate dstCap 0
      | none => obs.rc = 0xffffffffffffffff#64 ∧ dst' = List.replicate dstCap 0

/-- Native postcondition for `cbor_decode_bytes`. -/
def CborDecodeNativePost (expectedMt : UInt64) (dstCap : Nat := defaultCborCap) : NativePost :=
  fun ins obs =>
    ∃ (src dst' : List UInt8),
      ins = #[src] ∧ obs.outs = #[dst'] ∧ dst'.length = dstCap ∧
      match cborDecodeBytes expectedMt.toNat src with
      | some p =>
        if p.length ≤ dstCap then obs.rc = BitVec.ofNat 64 p.length ∧ dst'.take p.length = p
        else obs.rc = 0xffffffffffffffff#64 ∧ dst' = List.replicate dstCap 0
      | none => obs.rc = 0xffffffffffffffff#64 ∧ dst' = List.replicate dstCap 0

/-- Native postcondition for `cbor_validate_det`. -/
def CborValidateDetNativePost (workCap : Nat := cborWorkDetBytes) : NativePost :=
  fun ins obs =>
    ∃ bs : List UInt8, ins = #[bs] ∧
      obs.rc = (if cborValidDetDepth (workCap / 40) bs then 1#64 else 0#64) ∧
      obs.outs = #[]

/-- Native postcondition for `json_validate_bytes`. -/
def JsonValidateNativePost (workCap : Nat := jsonWorkBytes) : NativePost :=
  fun ins obs =>
    ∃ bs : List UInt8, ins = #[bs] ∧
      obs.rc = (if (jsonScanStatsSpec workCap bs).isSome then 1#64 else 0#64) ∧
      obs.outs = #[]

/-- Native postcondition for `json_scan_stats`. -/
def JsonScanStatsNativePost (workCap : Nat := jsonWorkBytes) : NativePost :=
  fun ins obs =>
    ∃ (bs outBs' : List UInt8),
      ins = #[bs] ∧ obs.outs = #[outBs'] ∧ outBs'.length = jsonStatsOutBytes ∧
      match jsonScanStatsSpec workCap bs with
      | some (vc, md, rk) =>
        obs.rc = 1#64 ∧
        outBs' = bytesOf (t := i64) [BitVec.ofNat 64 vc, BitVec.ofNat 64 md, BitVec.ofNat 64 rk]
      | none => obs.rc = 0#64 ∧ outBs' = List.replicate jsonStatsOutBytes 0

end

/-! ## 3. Arena & Separation Helpers and `QbeCallSpec` / `NativeProc` -/

public section

private theorem wp_ofMod_of_env {env : Env} {mod : Module} (hOk : ModuleOk env mod) {fn : Fn}
    (hfn : fn ∈ mod.fns) {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (h : env fn.name fn.as fn.rs xs m Q X) :
    Func.wp (Env.ofModule mod env) fn.body xs m Q X := by
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hfn
  exact (hOk.ofModule.fnsOk pre fn post hsplit).2.2 xs m Q X
    ⟨List.mem_append_left _ (List.mem_map_of_mem hfn), h⟩

private theorem cjBuf1Dom_spec {abi : NativeAbi} {extra : List UInt8 → Bool}
    {ins : NativeInputs} (h : cjBuf1Dom abi extra ins = true) :
    nativeArenaDom abi maxNativeArenaBytes ins = true ∧
      ∃ bs : List UInt8, ins = #[bs] ∧ extra bs = true := by
  simp only [cjBuf1Dom, Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  cases htl : ins.toList with
  | nil => simp [htl] at h
  | cons bs tl =>
    cases tl with
    | cons _ _ => simp [htl] at h
    | nil =>
      have hex : extra bs = true := by simpa [htl] using h.2
      exact ⟨bs, Array.toList_inj.mp htl, hex⟩

theorem cjBuf1Dom_of {abi : NativeAbi} {extra : List UInt8 → Bool} {bs : List UInt8}
    (hwf : abi.wellFormed 1 = true)
    (hfit : bs.length + abi.scratch.toList.sum ≤ maxNativeArenaBytes)
    (hex : extra bs = true) :
    cjBuf1Dom abi extra #[bs] = true := by
  simp only [cjBuf1Dom, Bool.and_eq_true]
  refine ⟨?_, hex⟩
  simp only [nativeArenaDom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hwf, by simpa using hfit⟩

private theorem cj_list_replicate_add (n m : Nat) (x : UInt8) :
    List.replicate (n + m) x = List.replicate n x ++ List.replicate m x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih]
    rfl

private theorem cj_ba_append_rep_size (a : ByteArray) (n : Nat) :
    (a ++ ByteArray.mk (Array.replicate n 0)).size = a.size + n := by
  rw [ByteArray.size_append]
  change a.size + (Array.replicate n 0).size = a.size + n
  rw [Array.size_replicate]

private theorem cj_list_range_add (k d : Nat) :
    List.range (k + d) = List.range k ++ (List.range d).map (k + ·) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append,
      List.map_singleton, List.append_assoc]

private theorem cj_list_range_split {k n : Nat} (hk : k ≤ n) :
    List.range n = List.range k ++ (List.range (n - k)).map (k + ·) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  exact cj_list_range_add k d

private theorem cj_option_mapM_append {α β : Type} (f : α → Option β) :
    ∀ (xs ys : List α) {zs : List β},
      (xs ++ ys).mapM f = some zs →
      ∃ xs' ys', xs.mapM f = some xs' ∧ ys.mapM f = some ys' ∧ zs = xs' ++ ys' ∧
        xs'.length = xs.length := by
  intro xs
  induction xs with
  | nil => intro ys zs h; exact ⟨[], zs, rfl, h, rfl, rfl⟩
  | cons a tl ih =>
    intro ys zs h
    rw [List.cons_append, List.mapM_cons] at h
    cases hfa : f a with
    | none => simp [hfa] at h
    | some b =>
      simp only [hfa, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at h
      cases hrest : (tl ++ ys).mapM f with
      | none => simp [hrest] at h
      | some tl' =>
        simp only [hrest, Option.bind_some, Option.some.injEq] at h
        obtain ⟨xs', ys', hxs', hys', hzs, hlen⟩ := ih ys hrest
        refine ⟨b :: xs', ys', ?_, hys', by rw [← h, hzs, List.cons_append], by simp [hlen]⟩
        simp [List.mapM_cons, hfa, hxs']

private theorem cj_loadBytes_prefix {m : Mem 64} {a : BitVec 64} {k n : Nat} {bs : List UInt8}
    (hk : k ≤ n) (h : m.loadBytes a n = some bs) : m.loadBytes a k = some (bs.take k) := by
  rw [mem_loadBytes_def] at h ⊢
  rw [cj_list_range_split hk, List.map_append] at h
  obtain ⟨xs', _, hxs', _, hzs, hlen⟩ := cj_option_mapM_append id _ _ h
  have htake : bs.take k = xs' := by
    rw [hzs, List.take_left' (by simp [hlen])]
  rw [htake]
  exact hxs'

private theorem cj_arena_in1_unpack {ins : NativeInputs} {inBufs : List (BitVec 64 × List UInt8)}
    {bs : List UInt8} (heq : ins = #[bs]) (hin : ArenaMatchesInputs inBufs ins)
    (hnw : ArenaNoWrap inBufs) :
    ∃ p0 : BitVec 64,
      inBufs = [(p0, bs)] ∧ p0.toNat + bs.length < 2 ^ 64 ∧ arenaMem inBufs = bytes p0 bs := by
  subst heq
  rcases hin with ⟨hl, hg⟩
  cases inBufs with
  | nil => simp at hl
  | cons a tl =>
    cases tl with
    | cons _ _ => simp at hl
    | nil =>
      rcases a with ⟨p0, b0⟩
      have hb0 : b0 = bs := by simpa using hg 0 (by simp)
      subst hb0
      refine ⟨p0, rfl, hnw (p0, b0) (by simp), ?_⟩
      funext m
      simp [arenaMem, bytes, Std.ExtHashMap.sep_emp]

private theorem cj_arena_scr1_unpack {cap : Nat} {scrBufs : List (BitVec 64 × List UInt8)}
    (hscr : ArenaMatchesScratch scrBufs #[cap]) (hnw : ArenaNoWrap scrBufs) :
    ∃ (p : BitVec 64) (wb : List UInt8),
      scrBufs = [(p, wb)] ∧ wb.length = cap ∧ p.toNat + wb.length < 2 ^ 64 ∧
      wb = List.replicate cap 0 ∧ arenaMem scrBufs = bytes p wb := by
  rcases hscr with ⟨hl, hg⟩
  cases scrBufs with
  | nil => simp at hl
  | cons a tl =>
    cases tl with
    | cons _ _ => simp at hl
    | nil =>
      rcases a with ⟨p, wb⟩
      have hwb : wb = List.replicate cap 0 := by simpa using hg 0 (by simp)
      refine ⟨p, wb, rfl, by simp [hwb], hnw (p, wb) (by simp), hwb, ?_⟩
      funext m
      simp [arenaMem, bytes, Std.ExtHashMap.sep_emp]

private theorem cj_arena_scr2_unpack {c0 c1 : Nat} {scrBufs : List (BitVec 64 × List UInt8)}
    (hscr : ArenaMatchesScratch scrBufs #[c0, c1]) (hnw : ArenaNoWrap scrBufs) :
    ∃ (p0 p1 : BitVec 64) (w0 w1 : List UInt8),
      scrBufs = [(p0, w0), (p1, w1)] ∧ w0.length = c0 ∧ w1.length = c1 ∧
      w1 = List.replicate c1 0 ∧ p0.toNat + w0.length < 2 ^ 64 ∧ p1.toNat + w1.length < 2 ^ 64 ∧
      arenaMem scrBufs = (bytes p0 w0 ⋆ bytes p1 w1) := by
  rcases hscr with ⟨hl, hg⟩
  cases scrBufs with
  | nil => simp at hl
  | cons a0 tl1 =>
    cases tl1 with
    | nil => simp at hl
    | cons a1 tl2 =>
      cases tl2 with
      | cons _ _ => simp at hl
      | nil =>
        rcases a0 with ⟨p0, w0⟩
        rcases a1 with ⟨p1, w1⟩
        have hw0 : w0 = List.replicate c0 0 := by simpa using hg 0 (by simp)
        have hw1 : w1 = List.replicate c1 0 := by simpa using hg 1 (by simp)
        refine ⟨p0, p1, w0, w1, rfl, by simp [hw0], by simp [hw1], hw1,
          hnw (p0, w0) (by simp), hnw (p1, w1) (by simp), ?_⟩
        rw [arenaMem, arenaMem, arenaMem, Std.ExtHashMap.sep_emp]
        rfl

private theorem cborHeadBytes_len_le9 (mt val : Nat) :
    (cborHeadBytes mt val).length ≤ 9 := by
  unfold cborHeadBytes
  split
  · simp
  · split
    · simp [beBytesNat_length]
    · split
      · simp [beBytesNat_length]
      · split <;> simp [beBytesNat_length]

private theorem cborEncodeAbi_wf (isText : Bool) (dstCap : Nat) :
    (cborEncodeAbi isText dstCap).wellFormed 1 = true := by
  dsimp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, cborEncodeAbi, NativeAbi.ofArgs]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.le_refl, and_true]
  rw [show #[dstCap].size = 1 from rfl]
  clear dstCap
  cases isText <;> decide

private theorem cborDecodeAbi_wf (expectedMt : UInt64) (dstCap : Nat) :
    (cborDecodeAbi expectedMt dstCap).wellFormed 1 = true := by
  simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, cborDecodeAbi, NativeAbi.ofArgs]

private theorem cborValidateDetAbi_wf (workCap : Nat) :
    (cborValidateDetAbi workCap).wellFormed 1 = true := by
  dsimp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, cborValidateDetAbi, NativeAbi.ofArgs]
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_true]
  rw [show #[workCap].size = 1 from rfl]
  clear workCap
  decide

private theorem jsonValidateAbi_wf (workCap : Nat) :
    (jsonValidateAbi workCap).wellFormed 1 = true := by
  dsimp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, jsonValidateAbi, NativeAbi.ofArgs]
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_true]
  rw [show #[workCap].size = 1 from rfl]
  clear workCap
  decide

private theorem jsonScanStatsAbi_wf (workCap : Nat) :
    (jsonScanStatsAbi workCap).wellFormed 1 = true := by
  dsimp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, jsonScanStatsAbi, NativeAbi.ofArgs]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.le_refl, and_true]
  rw [show #[workCap, jsonStatsOutBytes].size = 2 from rfl]
  clear workCap
  decide

private theorem isText_imm_beq (isText : Bool) :
    ((if isText then (1 : UInt64) else 0).toBitVec != 0#64) = isText := by
  cases isText <;> decide

/-- `QbeCallSpec` for `cbor_encode_bytes(src, src_len, dst, dst_cap, is_text)` (`≤ std3`). -/
theorem cborEncode_callSpec (isText : Bool) (dstCap : Nat := defaultCborCap) :
    QbeCallSpec cborUnit "cbor_encode_bytes"
      (cborEncodeAbi isText dstCap) (cborEncodeDom isText dstCap)
      (CborEncodeNativePost isText dstCap) := by
  refine QbeCallSpec.ofIn (U := cborUnit)
    ⟨⟨cbor_encode_bytes, by dsimp [cborUnit, cborModule, cbor_fns]; simp, rfl⟩,
      NativeAbi.scratchWellFormed_of_wellFormed (cborEncodeAbi_wf isText dstCap),
      (fun ins hdom => (cjBuf1Dom_spec hdom).1), ?_⟩
  intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  obtain ⟨harena, src, hins, _⟩ := cjBuf1Dom_spec hdom
  obtain ⟨p0, rfl, hp0, haIn⟩ := cj_arena_in1_unpack hins hin hnwi
  obtain ⟨pd, dst, rfl, hdstLen, hpd, hdstRep, haScr⟩ := cj_arena_scr1_unpack hscr hnws
  have hsum : (ins.toList.map List.length).sum +
      (cborEncodeAbi isText dstCap).scratch.toList.sum ≤ maxNativeArenaBytes := by
    have hx := NativeAbi.extra_of_guardDom harena
    simpa using hx
  have hcapMax : dstCap ≤ maxNativeArenaBytes := by
    simp only [hins, cborEncodeAbi, NativeAbi.ofArgs] at hsum; simp at hsum; omega
  have hcapLt64 : dstCap < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hcapMax (by unfold maxNativeArenaBytes; decide)
  rw [haIn, haScr] at hm
  dsimp only [cborUnit, cborEncodeAbi, NativeAbi.ofArgs, nativeSig, nativeArgs, evalNativeArg]
  rw [show [(p0, src)].getD 0 (0#64, []) = (p0, src) from rfl,
    show [(pd, dst)].getD 0 (0#64, []) = (pd, dst) from rfl]
  dsimp only
  have hlenSrc : (BitVec.ofNat 64 src.length).toNat = src.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlenCap : (BitVec.ofNat 64 dst.length).toNat = dstCap := by
    rw [hdstLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcapLt64]
  refine cborEnv_has_encodeBytes _ m _ _
    ⟨src, dst, emp, (by rw [hlenSrc]; exact Nat.le_refl _), (by omega),
      (by rw [hlenCap, hdstLen]; exact Nat.le_refl _), (by omega),
      by framecalc using hm, fun rc dst' m' hdst' hpost hm' => ?_⟩
  have hdst'Len : dst'.length = dstCap := hdst'.trans hdstLen
  have hload : m'.loadBytes pd dst'.length = some dst' :=
    loadBytes_sep_At (by omega) (by framecalc using hm')
  rw [hdst'Len] at hload
  refine ⟨#[dst'], ArenaReadsOuts.singleton (j := 0) (len := dstCap) hload,
    src, dst', hins, rfl, hdst'Len, ?_⟩
  rw [hlenSrc, List.take_length, isText_imm_beq, hlenCap] at hpost
  cases henc : cborEncodeBytes isText src with
  | none => rw [henc] at hpost; dsimp only at hpost; simpa [hdstRep] using hpost
  | some e =>
    rw [henc] at hpost
    dsimp only at hpost ⊢
    by_cases hle : e.length ≤ dstCap
    · rw [ite_eq_left hle] at hpost ⊢; exact hpost
    · rw [ite_eq_right hle] at hpost ⊢; simpa [hdstRep] using hpost

/-- `QbeCallSpec` for `cbor_decode_bytes(src, src_len, dst, dst_cap, expected_mt)` (`≤ std3`). -/
theorem cborDecode_callSpec (expectedMt : UInt64) (dstCap : Nat := defaultCborCap) :
    QbeCallSpec cborUnit "cbor_decode_bytes"
      (cborDecodeAbi expectedMt dstCap) (cborDecodeDom expectedMt dstCap)
      (CborDecodeNativePost expectedMt dstCap) := by
  refine QbeCallSpec.ofIn (U := cborUnit)
    ⟨⟨cbor_decode_bytes, by dsimp [cborUnit, cborModule, cbor_fns]; simp, rfl⟩,
      NativeAbi.scratchWellFormed_of_wellFormed (cborDecodeAbi_wf expectedMt dstCap),
      (fun ins hdom => (cjBuf1Dom_spec hdom).1), ?_⟩
  intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  obtain ⟨harena, src, hins, _⟩ := cjBuf1Dom_spec hdom
  obtain ⟨p0, rfl, hp0, haIn⟩ := cj_arena_in1_unpack hins hin hnwi
  obtain ⟨pd, dst, rfl, hdstLen, hpd, hdstRep, haScr⟩ := cj_arena_scr1_unpack hscr hnws
  have hsum : (ins.toList.map List.length).sum +
      (cborDecodeAbi expectedMt dstCap).scratch.toList.sum ≤ maxNativeArenaBytes := by
    have hx := NativeAbi.extra_of_guardDom harena
    simpa using hx
  have hcapMax : dstCap ≤ maxNativeArenaBytes := by
    simp only [hins, cborDecodeAbi, NativeAbi.ofArgs] at hsum; simp at hsum; omega
  have hcapLt64 : dstCap < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hcapMax (by unfold maxNativeArenaBytes; decide)
  rw [haIn, haScr] at hm
  dsimp only [cborUnit, cborDecodeAbi, NativeAbi.ofArgs, nativeSig, nativeArgs, evalNativeArg]
  rw [show [(p0, src)].getD 0 (0#64, []) = (p0, src) from rfl,
    show [(pd, dst)].getD 0 (0#64, []) = (pd, dst) from rfl]
  dsimp only
  have hlenSrc : (BitVec.ofNat 64 src.length).toNat = src.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlenCap : (BitVec.ofNat 64 dst.length).toNat = dstCap := by
    rw [hdstLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcapLt64]
  refine cborEnv_has_decodeBytes _ m _ _
    ⟨src, dst, emp, (by rw [hlenSrc]; exact Nat.le_refl _), (by omega),
      (by rw [hlenCap, hdstLen]; exact Nat.le_refl _), (by omega),
      by framecalc using hm, fun rc dst' m' hdst' hpost hm' => ?_⟩
  have hdst'Len : dst'.length = dstCap := hdst'.trans hdstLen
  have hload : m'.loadBytes pd dst'.length = some dst' :=
    loadBytes_sep_At (by omega) (by framecalc using hm')
  rw [hdst'Len] at hload
  refine ⟨#[dst'], ArenaReadsOuts.singleton (j := 0) (len := dstCap) hload,
    src, dst', hins, rfl, hdst'Len, ?_⟩
  rw [hlenSrc, List.take_length, hlenCap] at hpost
  change match cborDecodeBytes expectedMt.toNat src with
    | some p => if p.length ≤ dstCap then rc = BitVec.ofNat 64 p.length ∧ dst'.take p.length = p
      else rc = 0xffffffffffffffff#64 ∧ dst' = dst
    | none => rc = 0xffffffffffffffff#64 ∧ dst' = dst at hpost
  cases hdec : cborDecodeBytes expectedMt.toNat src with
  | none => rw [hdec] at hpost; dsimp only at hpost; simpa [hdstRep] using hpost
  | some p =>
    rw [hdec] at hpost
    dsimp only at hpost ⊢
    by_cases hle : p.length ≤ dstCap
    · rw [ite_eq_left hle] at hpost ⊢; exact hpost
    · rw [ite_eq_right hle] at hpost ⊢; simpa [hdstRep] using hpost

/-- `QbeCallSpec` for `cbor_validate_det(src, src_len, work, work_cap)` (`≤ std3`). -/
theorem cborValidateDet_callSpec (workCap : Nat := cborWorkDetBytes) :
    QbeCallSpec cborUnit "cbor_validate_det"
      (cborValidateDetAbi workCap) (cborValidateDetDom workCap)
      (CborValidateDetNativePost workCap) := by
  refine QbeCallSpec.ofIn (U := cborUnit)
    ⟨⟨cbor_validate_det, by dsimp [cborUnit, cborModule, cbor_fns]; simp, rfl⟩,
      NativeAbi.scratchWellFormed_of_wellFormed (cborValidateDetAbi_wf workCap),
      (fun ins hdom => (cjBuf1Dom_spec hdom).1), ?_⟩
  intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  obtain ⟨harena, src, hins, _⟩ := cjBuf1Dom_spec hdom
  obtain ⟨p0, rfl, hp0, haIn⟩ := cj_arena_in1_unpack hins hin hnwi
  obtain ⟨pw, wb, rfl, hwbLen, hpw, _, haScr⟩ := cj_arena_scr1_unpack hscr hnws
  have hsum : (ins.toList.map List.length).sum +
      (cborValidateDetAbi workCap).scratch.toList.sum ≤ maxNativeArenaBytes := by
    have hx := NativeAbi.extra_of_guardDom harena
    simpa using hx
  have hcapMax : workCap ≤ maxNativeArenaBytes := by
    simp only [hins, cborValidateDetAbi, NativeAbi.ofArgs] at hsum; simp at hsum; omega
  have hcapLt64 : workCap < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hcapMax (by unfold maxNativeArenaBytes; decide)
  rw [haIn, haScr] at hm
  dsimp only [cborUnit, cborValidateDetAbi, NativeAbi.ofArgs, nativeSig, nativeArgs, evalNativeArg]
  rw [show [(p0, src)].getD 0 (0#64, []) = (p0, src) from rfl,
    show [(pw, wb)].getD 0 (0#64, []) = (pw, wb) from rfl]
  dsimp only
  have hlenSrc : (BitVec.ofNat 64 src.length).toNat = src.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlenCap : (BitVec.ofNat 64 wb.length).toNat = workCap := by
    rw [hwbLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcapLt64]
  refine cborEnv_has_validateDet _ m _ _
    ⟨src, wb, emp, (by rw [hlenSrc]; exact Nat.le_refl _), (by omega),
      (by rw [hlenCap, hwbLen]; exact Nat.le_refl _), (by omega),
      by framecalc using hm, fun rc wb' m' _ hrc _ => ?_⟩
  rw [hlenSrc, hlenCap, List.take_length] at hrc
  exact ⟨#[], ArenaReadsOuts.empty, src, hins, hrc, rfl⟩

/-- `QbeCallSpec` for `json_validate_bytes(buf, len, work, work_cap)` (`≤ std3`). -/
theorem jsonValidate_callSpec (workCap : Nat := jsonWorkBytes) :
    QbeCallSpec jsonUnit "json_validate_bytes"
      (jsonValidateAbi workCap) (jsonValidateDom workCap) (JsonValidateNativePost workCap) := by
  refine QbeCallSpec.ofIn (U := jsonUnit)
    ⟨⟨json_validate_bytes, by dsimp [jsonUnit, jsonModule, json_fns]; simp, rfl⟩,
      NativeAbi.scratchWellFormed_of_wellFormed (jsonValidateAbi_wf workCap),
      (fun ins hdom => (cjBuf1Dom_spec hdom).1), ?_⟩
  intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  obtain ⟨harena, src, hins, _⟩ := cjBuf1Dom_spec hdom
  obtain ⟨p0, rfl, hp0, haIn⟩ := cj_arena_in1_unpack hins hin hnwi
  obtain ⟨pw, wb, rfl, hwbLen, hpw, _, haScr⟩ := cj_arena_scr1_unpack hscr hnws
  have hsum : (ins.toList.map List.length).sum +
      (jsonValidateAbi workCap).scratch.toList.sum ≤ maxNativeArenaBytes := by
    have hx := NativeAbi.extra_of_guardDom harena
    simpa using hx
  have hsrcLtMax : src.length < 2 ^ 64 - 1 := by
    simp only [hins, jsonValidateAbi, NativeAbi.ofArgs] at hsum
    have : maxNativeArenaBytes = 2 ^ 40 := rfl
    simp at hsum; omega
  have hcapLt64 : workCap < 2 ^ 64 := by
    simp only [hins, jsonValidateAbi, NativeAbi.ofArgs] at hsum
    have : maxNativeArenaBytes = 2 ^ 40 := rfl
    simp at hsum; omega
  rw [haIn, haScr] at hm
  dsimp only [jsonUnit, jsonValidateAbi, NativeAbi.ofArgs, nativeSig, nativeArgs, evalNativeArg]
  rw [show [(p0, src)].getD 0 (0#64, []) = (p0, src) from rfl,
    show [(pw, wb)].getD 0 (0#64, []) = (pw, wb) from rfl]
  dsimp only
  have hlenSrc : (BitVec.ofNat 64 src.length).toNat = src.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlenCap : (BitVec.ofNat 64 wb.length).toNat = workCap := by
    rw [hwbLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcapLt64]
  refine jsonEnv_has_validate _ m _ _
    ⟨src, wb, emp, (by rw [hlenSrc]; exact Nat.le_refl _), (by rw [hlenSrc]; exact hsrcLtMax),
      (by omega), (by rw [hlenCap, hwbLen]; exact Nat.le_refl _), (by omega),
      by framecalc using hm, fun rc wb' m' _ hrc _ => ?_⟩
  rw [hlenSrc, hlenCap, List.take_length] at hrc
  exact ⟨#[], ArenaReadsOuts.empty, src, hins, hrc, rfl⟩

/-- `QbeCallSpec` for `json_scan_stats(buf, len, work, work_cap, out_stats)` (`≤ std3`). -/
theorem jsonScanStats_callSpec (workCap : Nat := jsonWorkBytes) :
    QbeCallSpec jsonUnit "json_scan_stats"
      (jsonScanStatsAbi workCap) (jsonScanStatsDom workCap) (JsonScanStatsNativePost workCap) := by
  refine QbeCallSpec.ofIn (U := jsonUnit)
    ⟨⟨json_scan_stats, by dsimp [jsonUnit, jsonModule, json_fns]; simp, rfl⟩,
      NativeAbi.scratchWellFormed_of_wellFormed (jsonScanStatsAbi_wf workCap),
      (fun ins hdom => (cjBuf1Dom_spec hdom).1), ?_⟩
  intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  obtain ⟨harena, src, hins, _⟩ := cjBuf1Dom_spec hdom
  obtain ⟨p0, rfl, hp0, haIn⟩ := cj_arena_in1_unpack hins hin hnwi
  obtain ⟨pw, po, wb, outBs, rfl, hwbLen, houtLen, houtRep, hpw, hpo, haScr⟩ :=
    cj_arena_scr2_unpack hscr hnws
  have hsum : (ins.toList.map List.length).sum +
      (jsonScanStatsAbi workCap).scratch.toList.sum ≤ maxNativeArenaBytes := by
    have hx := NativeAbi.extra_of_guardDom harena
    simpa using hx
  have hsrcLtMax : src.length < 2 ^ 64 - 1 := by
    simp only [hins, jsonScanStatsAbi, NativeAbi.ofArgs] at hsum
    have : maxNativeArenaBytes = 2 ^ 40 := rfl
    simp at hsum; omega
  have hcapLt64 : workCap < 2 ^ 64 := by
    simp only [hins, jsonScanStatsAbi, NativeAbi.ofArgs] at hsum
    have : maxNativeArenaBytes = 2 ^ 40 := rfl
    simp at hsum; omega
  rw [haIn, haScr] at hm
  dsimp only [jsonUnit, jsonScanStatsAbi, NativeAbi.ofArgs, nativeSig, nativeArgs, evalNativeArg]
  rw [show [(p0, src)].getD 0 (0#64, []) = (p0, src) from rfl,
    show [(pw, wb), (po, outBs)].getD 0 (0#64, []) = (pw, wb) from rfl,
    show [(pw, wb), (po, outBs)].getD 1 (0#64, []) = (po, outBs) from rfl]
  dsimp only
  have hlenSrc : (BitVec.ofNat 64 src.length).toNat = src.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlenCap : (BitVec.ofNat 64 wb.length).toNat = workCap := by
    rw [hwbLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcapLt64]
  refine jsonEnv_has_scanStats _ m _ _
    ⟨src, wb, outBs, emp,
      (by rw [hlenSrc]; exact Nat.le_refl _), (by rw [hlenSrc]; exact hsrcLtMax), (by omega),
      (by rw [hlenCap, hwbLen]; exact Nat.le_refl _), (by omega),
      (by rw [houtLen]; exact Nat.le_refl _), (by omega),
      by framecalc using hm, fun rc wb' outBs' m' _ hout' hpost hm' => ?_⟩
  have hout'Len : outBs'.length = jsonStatsOutBytes := hout'.trans houtLen
  have hload : m'.loadBytes po outBs'.length = some outBs' :=
    loadBytes_sep_At (by unfold jsonStatsOutBytes at hout'Len; omega) (by framecalc using hm')
  rw [hout'Len] at hload
  refine ⟨#[outBs'], ArenaReadsOuts.singleton (j := 1) (len := jsonStatsOutBytes) hload,
    src, outBs', hins, rfl, hout'Len, ?_⟩
  rw [hlenSrc, hlenCap, List.take_length] at hpost
  cases hjs : jsonScanStatsSpec workCap src with
  | none =>
    rw [hjs] at hpost
    dsimp only at hpost
    simpa [houtRep] using hpost
  | some t =>
    rcases t with ⟨vc, md, rk⟩
    rw [hjs] at hpost
    dsimp only at hpost
    have hout24 : outBs'.length = 24 := by simpa [jsonStatsOutBytes] using hout'Len
    have htake : outBs'.take 24 = outBs' := List.take_of_length_le (by omega)
    rw [htake] at hpost
    exact hpost

end

@[expose] public section

/-- Verified `NativeProc` for `cbor_encode_bytes`. -/
def cborEncodeProc (isText : Bool) (dstCap : Nat := defaultCborCap) : NativeProc where
  unit := cborUnit
  fn := "cbor_encode_bytes"
  abi := cborEncodeAbi isText dstCap
  dom := cborEncodeDom isText dstCap
  post := CborEncodeNativePost isText dstCap
  spec := cborEncode_callSpec isText dstCap

/-- Verified `NativeProc` for `cbor_decode_bytes`. -/
def cborDecodeProc (expectedMt : UInt64) (dstCap : Nat := defaultCborCap) : NativeProc where
  unit := cborUnit
  fn := "cbor_decode_bytes"
  abi := cborDecodeAbi expectedMt dstCap
  dom := cborDecodeDom expectedMt dstCap
  post := CborDecodeNativePost expectedMt dstCap
  spec := cborDecode_callSpec expectedMt dstCap

/-- Verified `NativeProc` for `cbor_validate_det`. -/
def cborValidateDetProc (workCap : Nat := cborWorkDetBytes) : NativeProc where
  unit := cborUnit
  fn := "cbor_validate_det"
  abi := cborValidateDetAbi workCap
  dom := cborValidateDetDom workCap
  post := CborValidateDetNativePost workCap
  spec := cborValidateDet_callSpec workCap

/-- Verified `NativeProc` for `json_validate_bytes`. -/
def jsonValidateProc (workCap : Nat := jsonWorkBytes) : NativeProc where
  unit := jsonUnit
  fn := "json_validate_bytes"
  abi := jsonValidateAbi workCap
  dom := jsonValidateDom workCap
  post := JsonValidateNativePost workCap
  spec := jsonValidate_callSpec workCap

/-- Verified `NativeProc` for `json_scan_stats`. -/
def jsonScanStatsProc (workCap : Nat := jsonWorkBytes) : NativeProc where
  unit := jsonUnit
  fn := "json_scan_stats"
  abi := jsonScanStatsAbi workCap
  dom := jsonScanStatsDom workCap
  post := JsonScanStatsNativePost workCap
  spec := jsonScanStats_callSpec workCap

end

/-! ## 4. Arch-Parametric `DualArchCborJsonCert` & Dual-Arch Round-Trip Soundness -/

public section

/-- Bundle of verified x86-64 and AArch64 realizations for both `cborUnit` and `jsonUnit`. -/
structure DualArchCborJsonCert (x64Sem arm64Sem : NativeSem) where
  x64CborReal : Realization x64Sem cborUnit
  arm64CborReal : Realization arm64Sem cborUnit
  x64JsonReal : Realization x64Sem jsonUnit
  arm64JsonReal : Realization arm64Sem jsonUnit
  hx64CborEnc : "cbor_encode_bytes" ∈ x64CborReal.exports
  hx64CborDec : "cbor_decode_bytes" ∈ x64CborReal.exports
  hx64CborVal : "cbor_validate_det" ∈ x64CborReal.exports
  harmCborEnc : "cbor_encode_bytes" ∈ arm64CborReal.exports
  harmCborDec : "cbor_decode_bytes" ∈ arm64CborReal.exports
  harmCborVal : "cbor_validate_det" ∈ arm64CborReal.exports
  hx64JsonVal : "json_validate_bytes" ∈ x64JsonReal.exports
  hx64JsonStats : "json_scan_stats" ∈ x64JsonReal.exports
  harmJsonVal : "json_validate_bytes" ∈ arm64JsonReal.exports
  harmJsonStats : "json_scan_stats" ∈ arm64JsonReal.exports

/-- Construct `DualArchCborJsonCert` from realizations using kernel `exported` checks. -/
def DualArchCborJsonCert.ofExported {x64Sem arm64Sem : NativeSem}
    (rXC : Realization x64Sem cborUnit) (rAC : Realization arm64Sem cborUnit)
    (rXJ : Realization x64Sem jsonUnit) (rAJ : Realization arm64Sem jsonUnit)
    (hxc1 : exported "cbor_encode_bytes" rXC.exports = true)
    (hxc2 : exported "cbor_decode_bytes" rXC.exports = true)
    (hxc3 : exported "cbor_validate_det" rXC.exports = true)
    (hac1 : exported "cbor_encode_bytes" rAC.exports = true)
    (hac2 : exported "cbor_decode_bytes" rAC.exports = true)
    (hac3 : exported "cbor_validate_det" rAC.exports = true)
    (hxj1 : exported "json_validate_bytes" rXJ.exports = true)
    (hxj2 : exported "json_scan_stats" rXJ.exports = true)
    (haj1 : exported "json_validate_bytes" rAJ.exports = true)
    (haj2 : exported "json_scan_stats" rAJ.exports = true) :
    DualArchCborJsonCert x64Sem arm64Sem :=
  { x64CborReal := rXC
    arm64CborReal := rAC
    x64JsonReal := rXJ
    arm64JsonReal := rAJ
    hx64CborEnc := mem_of_exported hxc1
    hx64CborDec := mem_of_exported hxc2
    hx64CborVal := mem_of_exported hxc3
    harmCborEnc := mem_of_exported hac1
    harmCborDec := mem_of_exported hac2
    harmCborVal := mem_of_exported hac3
    hx64JsonVal := mem_of_exported hxj1
    hx64JsonStats := mem_of_exported hxj2
    harmJsonVal := mem_of_exported haj1
    harmJsonStats := mem_of_exported haj2 }

theorem real_cborEncode_spec {sem : NativeSem} (R : Realization sem cborUnit)
    (hfn : "cbor_encode_bytes" ∈ R.exports)
    (isText : Bool) (dstCap : Nat := defaultCborCap) :
    R.image.Spec sem (cborEncodeDom isText dstCap) "cbor_encode_bytes"
      (cborEncodeAbi isText dstCap) (CborEncodeNativePost isText dstCap) :=
  R.lift hfn (cborEncode_callSpec isText dstCap)

theorem real_cborDecode_spec {sem : NativeSem} (R : Realization sem cborUnit)
    (hfn : "cbor_decode_bytes" ∈ R.exports)
    (expectedMt : UInt64) (dstCap : Nat := defaultCborCap) :
    R.image.Spec sem (cborDecodeDom expectedMt dstCap) "cbor_decode_bytes"
      (cborDecodeAbi expectedMt dstCap) (CborDecodeNativePost expectedMt dstCap) :=
  R.lift hfn (cborDecode_callSpec expectedMt dstCap)

theorem real_cborValidateDet_spec {sem : NativeSem} (R : Realization sem cborUnit)
    (hfn : "cbor_validate_det" ∈ R.exports) (workCap : Nat := cborWorkDetBytes) :
    R.image.Spec sem (cborValidateDetDom workCap) "cbor_validate_det"
      (cborValidateDetAbi workCap) (CborValidateDetNativePost workCap) :=
  R.lift hfn (cborValidateDet_callSpec workCap)

theorem real_jsonValidate_spec {sem : NativeSem} (R : Realization sem jsonUnit)
    (hfn : "json_validate_bytes" ∈ R.exports) (workCap : Nat := jsonWorkBytes) :
    R.image.Spec sem (jsonValidateDom workCap) "json_validate_bytes"
      (jsonValidateAbi workCap) (JsonValidateNativePost workCap) :=
  R.lift hfn (jsonValidate_callSpec workCap)

theorem real_jsonScanStats_spec {sem : NativeSem} (R : Realization sem jsonUnit)
    (hfn : "json_scan_stats" ∈ R.exports) (workCap : Nat := jsonWorkBytes) :
    R.image.Spec sem (jsonScanStatsDom workCap) "json_scan_stats"
      (jsonScanStatsAbi workCap) (JsonScanStatsNativePost workCap) :=
  R.lift hfn (jsonScanStats_callSpec workCap)

theorem DualArchCborJsonCert.cborValidateDet_cross_arch_eq {x64Sem arm64Sem : NativeSem}
    (C : DualArchCborJsonCert x64Sem arm64Sem)
    {workCap : Nat} {bs : List UInt8} (hlen : bs.length + workCap ≤ maxNativeArenaBytes)
    {obsX obsA : NativeObs}
    (hrX : C.x64CborReal.image.Returns x64Sem "cbor_validate_det"
      (cborValidateDetAbi workCap) #[bs] obsX)
    (hrA : C.arm64CborReal.image.Returns arm64Sem "cbor_validate_det"
      (cborValidateDetAbi workCap) #[bs] obsA) :
    obsX = obsA ∧
    obsX.rc = (if cborValidDetDepth (workCap / 40) bs then 1#64 else 0#64) := by
  have hdom : (cborValidateDetProc workCap).dom #[bs] = true := by
    refine cjBuf1Dom_of (abi := cborValidateDetAbi workCap) (extra := fun _ => true)
      (cborValidateDetAbi_wf workCap) ?_ rfl
    change bs.length + [workCap].sum ≤ maxNativeArenaBytes
    simpa using hlen
  have hpX := NativeProc.post_of_returns
    (C.x64CborReal.returns (P := cborValidateDetProc workCap) (ins := #[bs])
      C.hx64CborVal hdom hrX)
  have hpA := NativeProc.post_of_returns
    (C.arm64CborReal.returns (P := cborValidateDetProc workCap) (ins := #[bs])
      C.harmCborVal hdom hrA)
  rcases hpX with ⟨bsX, h1, hrcX, hoX⟩
  rcases hpA with ⟨bsA, h2, hrcA, hoA⟩
  have hbsX : bs = bsX := by simpa using h1
  have hbsA : bs = bsA := by simpa using h2
  subst hbsX; subst hbsA
  cases obsX; cases obsA
  simp only at hrcX hoX hrcA hoA
  subst hrcX; subst hoX; subst hrcA; subst hoA
  exact ⟨rfl, rfl⟩

theorem DualArchCborJsonCert.jsonValidate_cross_arch_eq {x64Sem arm64Sem : NativeSem}
    (C : DualArchCborJsonCert x64Sem arm64Sem)
    {workCap : Nat} {bs : List UInt8} (hlen : bs.length + workCap ≤ maxNativeArenaBytes)
    {obsX obsA : NativeObs}
    (hrX : C.x64JsonReal.image.Returns x64Sem "json_validate_bytes"
      (jsonValidateAbi workCap) #[bs] obsX)
    (hrA : C.arm64JsonReal.image.Returns arm64Sem "json_validate_bytes"
      (jsonValidateAbi workCap) #[bs] obsA) :
    obsX = obsA ∧
    obsX.rc = (if (jsonScanStatsSpec workCap bs).isSome then 1#64 else 0#64) := by
  have hdom : (jsonValidateProc workCap).dom #[bs] = true := by
    refine cjBuf1Dom_of (abi := jsonValidateAbi workCap) (extra := fun _ => true)
      (jsonValidateAbi_wf workCap) ?_ rfl
    change bs.length + [workCap].sum ≤ maxNativeArenaBytes
    simpa using hlen
  have hpX := NativeProc.post_of_returns
    (C.x64JsonReal.returns (P := jsonValidateProc workCap) (ins := #[bs]) C.hx64JsonVal hdom hrX)
  have hpA := NativeProc.post_of_returns
    (C.arm64JsonReal.returns (P := jsonValidateProc workCap) (ins := #[bs])
      C.harmJsonVal hdom hrA)
  rcases hpX with ⟨bsX, h1, hrcX, hoX⟩
  rcases hpA with ⟨bsA, h2, hrcA, hoA⟩
  have hbsX : bs = bsX := by simpa using h1
  have hbsA : bs = bsA := by simpa using h2
  subst hbsX; subst hbsA
  cases obsX; cases obsA
  simp only at hrcX hoX hrcA hoA
  subst hrcX; subst hoX; subst hrcA; subst hoA
  exact ⟨rfl, rfl⟩

theorem DualArchCborJsonCert.jsonScanStats_cross_arch_eq {x64Sem arm64Sem : NativeSem}
    (C : DualArchCborJsonCert x64Sem arm64Sem)
    {workCap : Nat} {bs : List UInt8}
    (hlen : bs.length + (workCap + jsonStatsOutBytes) ≤ maxNativeArenaBytes)
    {obsX obsA : NativeObs}
    (hrX : C.x64JsonReal.image.Returns x64Sem "json_scan_stats"
      (jsonScanStatsAbi workCap) #[bs] obsX)
    (hrA : C.arm64JsonReal.image.Returns arm64Sem "json_scan_stats"
      (jsonScanStatsAbi workCap) #[bs] obsA) :
    obsX = obsA ∧
    match jsonScanStatsSpec workCap bs with
    | some (vc, md, rk) =>
      obsX.rc = 1#64 ∧
      obsX.outs = #[bytesOf (t := i64) [BitVec.ofNat 64 vc, BitVec.ofNat 64 md,
        BitVec.ofNat 64 rk]]
    | none => obsX.rc = 0#64 ∧ obsX.outs = #[List.replicate jsonStatsOutBytes 0] := by
  have hdom : (jsonScanStatsProc workCap).dom #[bs] = true := by
    refine cjBuf1Dom_of (abi := jsonScanStatsAbi workCap) (extra := fun _ => true)
      (jsonScanStatsAbi_wf workCap) ?_ rfl
    change bs.length + [workCap, jsonStatsOutBytes].sum ≤ maxNativeArenaBytes
    simpa [Nat.add_assoc] using hlen
  have hpX := NativeProc.post_of_returns
    (C.x64JsonReal.returns (P := jsonScanStatsProc workCap) (ins := #[bs])
      C.hx64JsonStats hdom hrX)
  have hpA := NativeProc.post_of_returns
    (C.arm64JsonReal.returns (P := jsonScanStatsProc workCap) (ins := #[bs])
      C.harmJsonStats hdom hrA)
  rcases hpX with ⟨bsX, outX, h1, hoX, _, hpostX⟩
  rcases hpA with ⟨bsA, outA, h2, hoA, _, hpostA⟩
  have hbsX : bs = bsX := by simpa using h1
  have hbsA : bs = bsA := by simpa using h2
  subst hbsX; subst hbsA
  cases obsX; cases obsA
  simp only at hoX hoA
  subst hoX; subst hoA
  cases hjs : jsonScanStatsSpec workCap bs with
  | none =>
    rw [hjs] at hpostX hpostA
    dsimp only at hpostX hpostA
    rw [hpostX.1, hpostX.2, hpostA.1, hpostA.2]
    exact ⟨rfl, rfl, rfl⟩
  | some t =>
    rcases t with ⟨vc, md, rk⟩
    rw [hjs] at hpostX hpostA
    dsimp only at hpostX hpostA
    rw [hpostX.1, hpostX.2, hpostA.1, hpostA.2]
    exact ⟨rfl, rfl, rfl⟩

/-- End-to-end native CBOR encode-then-decode round-trip across ANY two realized machines
    (`semE`, `semD`), including cross-ISA encoding on x86-64 -> decoding on AArch64. -/
theorem cbor_roundtrip_real {semE semD : NativeSem}
    (RE : Realization semE cborUnit) (RD : Realization semD cborUnit)
    (hfe : "cbor_encode_bytes" ∈ RE.exports) (hfd : "cbor_decode_bytes" ∈ RD.exports)
    {isText : Bool} {encCap decCap : Nat} {src : List UInt8}
    (hutf : isText = true → validUtf8 src = true)
    (hec : 9 + src.length ≤ encCap)
    (hdc : src.length ≤ decCap)
    (hfitE : src.length + encCap ≤ maxNativeArenaBytes)
    (hfitD : encCap + decCap ≤ maxNativeArenaBytes)
    {obsE : NativeObs}
    (hretE : RE.image.Returns semE "cbor_encode_bytes"
      (cborEncodeAbi isText encCap) #[src] obsE) :
    let enc := obsE.outs[0]!.take obsE.rc.toNat
    cborDecodeBytes (if isText then 3 else 2) enc = some src ∧
    ∃ obsD : NativeObs,
      RD.image.Returns semD "cbor_decode_bytes"
        (cborDecodeAbi (if isText then 3 else 2) decCap) #[enc] obsD ∧
      obsD.rc = BitVec.ofNat 64 src.length ∧
      obsD.outs.size = 1 ∧
      obsD.outs[0]!.take src.length = src := by
  have hdomE : (cborEncodeProc isText encCap).dom #[src] = true := by
    refine cjBuf1Dom_of (abi := cborEncodeAbi isText encCap) (extra := fun _ => true)
      (cborEncodeAbi_wf isText encCap) ?_ rfl
    change src.length + [encCap].sum ≤ maxNativeArenaBytes
    simpa using hfitE
  have hpE := NativeProc.post_of_returns
    (RE.returns (P := cborEncodeProc isText encCap) (ins := #[src]) hfe hdomE hretE)
  rcases hpE with ⟨src', dstE, h1, hoE, _, hpostE⟩
  have heqS : src = src' := by simpa using h1
  subst heqS
  have hutfB : (isText && !validUtf8 src) = false := by
    cases isText with
    | false => rfl
    | true => simp [hutf rfl]
  have hltSrc : src.length < 0x10000000000000000 := by
    have : maxNativeArenaBytes = 2 ^ 40 := rfl; omega
  have hencSome : cborEncodeBytes isText src =
      some (cborHeadBytes (if isText then 3 else 2) src.length ++ src) := by
    simp [cborEncodeBytes, hutfB, hltSrc]
  let enc := cborHeadBytes (if isText then 3 else 2) src.length ++ src
  have hencLen : enc.length ≤ encCap := by
    dsimp [enc]; rw [List.length_append]
    have hb := cborHeadBytes_len_le9 (if isText then 3 else 2) src.length
    omega
  rw [hencSome] at hpostE
  dsimp only at hpostE
  rw [ite_eq_left hencLen] at hpostE
  rcases hpostE with ⟨hrcE, htakeE⟩
  have hcapLt64 : encCap < 2 ^ 64 := by
    have : maxNativeArenaBytes = 2 ^ 40 := rfl; omega
  have hrcNat : obsE.rc.toNat = enc.length := by
    rw [hrcE, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hencLen hcapLt64)]
  have hencObs : obsE.outs[0]!.take obsE.rc.toNat = enc := by
    have ho0 : obsE.outs[0]! = dstE := by simp [hoE]
    rw [ho0, hrcNat]; exact htakeE
  rw [hencObs]
  have hdec : cborDecodeBytes (if isText then 3 else 2) enc = some src :=
    cborDecodeBytes_cborEncodeBytes hencSome
  refine ⟨hdec, ?_⟩
  let mtU : UInt64 := if isText then 3 else 2
  have hmtEq : mtU.toNat = (if isText then 3 else 2) := by cases isText <;> decide
  have hdomD : (cborDecodeProc mtU decCap).dom #[enc] = true := by
    refine cjBuf1Dom_of (abi := cborDecodeAbi mtU decCap) (extra := fun _ => true)
      (cborDecodeAbi_wf mtU decCap) ?_ rfl
    change enc.length + [decCap].sum ≤ maxNativeArenaBytes
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
    omega
  obtain ⟨obsD, hretD, _, hpD⟩ :=
    RD.exists_returns (P := cborDecodeProc mtU decCap) hfd hdomD
  rcases hpD with ⟨encD, dstD, h2, hoD, _, hpostD⟩
  have heqE : enc = encD := by simpa using h2
  subst heqE
  rw [hmtEq, hdec] at hpostD
  dsimp only at hpostD
  rw [ite_eq_left hdc] at hpostD
  exact ⟨obsD, hretD, hpostD.1, by simp [hoD], by simpa [hoD] using hpostD.2⟩

end

/-! ## 5. Single-Compile Fused `Pack64` FastInterp Verification (`≤ std3`) -/

@[expose] public section

/-- Single-compile fused `VerifiedMod` covering all 28 functions in `cborModule`. -/
def cborVerifiedMod {P : Prog} (hc : FastInterp.compile cborModule = .ok P) : VerifiedMod :=
  (VerifiedMod.ofCompile hc).fuse

/-- Single shared `Pack64` bytecode bundle for `cborVerifiedMod`. -/
def cborPackedProg {P : Prog} (hc : FastInterp.compile cborModule = .ok P) : PackedProg :=
  (cborVerifiedMod hc).pack64

/-- Single-compile fused `VerifiedMod` covering all 27 functions in `jsonModule`. -/
def jsonVerifiedMod {P : Prog} (hc : FastInterp.compile jsonModule = .ok P) : VerifiedMod :=
  (VerifiedMod.ofCompile hc).fuse

/-- Single shared `Pack64` bytecode bundle for `jsonVerifiedMod`. -/
def jsonPackedProg {P : Prog} (hc : FastInterp.compile jsonModule = .ok P) : PackedProg :=
  (jsonVerifiedMod hc).pack64

private theorem cj_bv64_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- Base-0 `SpecAt` precondition for `cbor_encode_bytes`. -/
def CborEncodeFiPre (isText : Bool) (dstCap : Nat) :
    Tup Val [i64, i64, i64, i64, i64] → List UInt8 → Prop
  | (pSrc, lSrc, pDst, cDst, fTxt, ()), mem =>
    ∃ src : List UInt8,
      mem = src ++ List.replicate dstCap 0 ∧
      pSrc = 0#64 ∧ lSrc = BitVec.ofNat 64 src.length ∧
      pDst = BitVec.ofNat 64 src.length ∧ cDst = BitVec.ofNat 64 dstCap ∧
      fTxt = (if isText then 1#64 else 0#64) ∧ src.length + dstCap < 2 ^ 64 ∧
      dstCap < 2 ^ 64 - 1

/-- Base-0 `SpecAt` postcondition for `cbor_encode_bytes`. -/
def CborEncodeFiPost (isText : Bool) (dstCap : Nat) :
    Tup Val [i64, i64, i64, i64, i64] → List UInt8 → BitVec 64 → Mem 64 → Prop
  | (_, _, _, _, _, ()), mem, rc, m' =>
    ∀ src : List UInt8,
      mem = src ++ List.replicate dstCap 0 → src.length + dstCap < 2 ^ 64 →
      dstCap < 2 ^ 64 - 1 →
      match cborEncodeBytes isText src with
      | some e =>
        if e.length ≤ dstCap then
          rc = BitVec.ofNat 64 e.length ∧
          m'.loadBytes (BitVec.ofNat 64 src.length) e.length = some e
        else rc = 0xffffffffffffffff#64
      | none => rc = 0xffffffffffffffff#64

/-- Base-0 `SpecAt` precondition for `cbor_decode_bytes`. -/
def CborDecodeFiPre (expectedMt : UInt64) (dstCap : Nat) :
    Tup Val [i64, i64, i64, i64, i64] → List UInt8 → Prop
  | (pSrc, lSrc, pDst, cDst, fMt, ()), mem =>
    ∃ src : List UInt8,
      mem = src ++ List.replicate dstCap 0 ∧
      pSrc = 0#64 ∧ lSrc = BitVec.ofNat 64 src.length ∧
      pDst = BitVec.ofNat 64 src.length ∧ cDst = BitVec.ofNat 64 dstCap ∧
      fMt = expectedMt.toBitVec ∧ src.length + dstCap < 2 ^ 64 ∧
      dstCap < 2 ^ 64 - 1

/-- Base-0 `SpecAt` postcondition for `cbor_decode_bytes`. -/
def CborDecodeFiPost (expectedMt : UInt64) (dstCap : Nat) :
    Tup Val [i64, i64, i64, i64, i64] → List UInt8 → BitVec 64 → Mem 64 → Prop
  | (_, _, _, _, _, ()), mem, rc, m' =>
    ∀ src : List UInt8,
      mem = src ++ List.replicate dstCap 0 → src.length + dstCap < 2 ^ 64 →
      dstCap < 2 ^ 64 - 1 →
      match cborDecodeBytes expectedMt.toNat src with
      | some p =>
        if p.length ≤ dstCap then
          rc = BitVec.ofNat 64 p.length ∧
          m'.loadBytes (BitVec.ofNat 64 src.length) p.length = some p
        else rc = 0xffffffffffffffff#64
      | none => rc = 0xffffffffffffffff#64

/-- Base-0 `SpecAt` precondition for `cbor_validate_det`. -/
def CborValidateDetFiPre (workCap : Nat) :
    Tup Val [i64, i64, i64, i64] → List UInt8 → Prop
  | (pSrc, lSrc, pWork, cWork, ()), mem =>
    ∃ src : List UInt8,
      mem = src ++ List.replicate workCap 0 ∧
      pSrc = 0#64 ∧ lSrc = BitVec.ofNat 64 src.length ∧
      pWork = BitVec.ofNat 64 src.length ∧ cWork = BitVec.ofNat 64 workCap ∧
      src.length + workCap < 2 ^ 64

/-- Base-0 `SpecAt` postcondition for `cbor_validate_det`. -/
def CborValidateDetFiPost (workCap : Nat) :
    Tup Val [i64, i64, i64, i64] → List UInt8 → BitVec 64 → Mem 64 → Prop
  | (_, _, _, _, ()), mem, rc, _ =>
    ∀ src : List UInt8,
      mem = src ++ List.replicate workCap 0 → src.length + workCap < 2 ^ 64 →
      rc = (if cborValidDetDepth (workCap / 40) src then 1#64 else 0#64)

/-- Base-0 `SpecAt` precondition for `json_validate_bytes`. -/
def JsonValidateFiPre (workCap : Nat) :
    Tup Val [i64, i64, i64, i64] → List UInt8 → Prop
  | (pSrc, lSrc, pWork, cWork, ()), mem =>
    ∃ src : List UInt8,
      mem = src ++ List.replicate workCap 0 ∧
      pSrc = 0#64 ∧ lSrc = BitVec.ofNat 64 src.length ∧
      pWork = BitVec.ofNat 64 src.length ∧ cWork = BitVec.ofNat 64 workCap ∧
      src.length < 2 ^ 64 - 1 ∧ src.length + workCap < 2 ^ 64

/-- Base-0 `SpecAt` postcondition for `json_validate_bytes`. -/
def JsonValidateFiPost (workCap : Nat) :
    Tup Val [i64, i64, i64, i64] → List UInt8 → BitVec 64 → Mem 64 → Prop
  | (_, _, _, _, ()), mem, rc, _ =>
    ∀ src : List UInt8,
      mem = src ++ List.replicate workCap 0 → src.length < 2 ^ 64 - 1 →
      src.length + workCap < 2 ^ 64 →
      rc = (if (jsonScanStatsSpec workCap src).isSome then 1#64 else 0#64)

/-- Base-0 `SpecAt` precondition for `json_scan_stats`. -/
def JsonScanStatsFiPre (workCap : Nat) :
    Tup Val [i64, i64, i64, i64, i64] → List UInt8 → Prop
  | (pSrc, lSrc, pWork, cWork, pOut, ()), mem =>
    ∃ src : List UInt8,
      mem = src ++ List.replicate (workCap + jsonStatsOutBytes) 0 ∧
      pSrc = 0#64 ∧ lSrc = BitVec.ofNat 64 src.length ∧
      pWork = BitVec.ofNat 64 src.length ∧ cWork = BitVec.ofNat 64 workCap ∧
      pOut = BitVec.ofNat 64 (src.length + workCap) ∧
      src.length < 2 ^ 64 - 1 ∧ src.length + workCap + jsonStatsOutBytes < 2 ^ 64

/-- Base-0 `SpecAt` postcondition for `json_scan_stats`. -/
def JsonScanStatsFiPost (workCap : Nat) :
    Tup Val [i64, i64, i64, i64, i64] → List UInt8 → BitVec 64 → Mem 64 → Prop
  | (_, _, _, _, _, ()), mem, rc, m' =>
    ∀ src : List UInt8,
      mem = src ++ List.replicate (workCap + jsonStatsOutBytes) 0 →
      src.length < 2 ^ 64 - 1 → src.length + workCap + jsonStatsOutBytes < 2 ^ 64 →
      match jsonScanStatsSpec workCap src with
      | some (vc, md, rk) =>
        rc = 1#64 ∧
        m'.loadBytes (BitVec.ofNat 64 (src.length + workCap)) jsonStatsOutBytes =
          some (bytesOf (t := i64) [BitVec.ofNat 64 vc, BitVec.ofNat 64 md, BitVec.ofNat 64 rk])
      | none => rc = 0#64

end

public section

private theorem cj_sep_at0_append2 (a b : List UInt8) (hle : a.length + b.length ≤ 2 ^ 64) :
    (bytes 0#64 a ⋆ bytes (BitVec.ofNat 64 a.length) b) ((a ++ b).At 0#64) := by
  have hsep := Mem.At_append_sep a b 0#64 hle
  rw [BitVec.zero_add] at hsep
  change (Eq (a.At 0#64) ⋆ Eq (b.At (BitVec.ofNat 64 a.length))) ((a ++ b).At 0#64)
  rw [← hsep]

private theorem cj_sep_at0_append3 (a b c : List UInt8)
    (hle : a.length + b.length + c.length ≤ 2 ^ 64) :
    (bytes 0#64 a ⋆ bytes (BitVec.ofNat 64 a.length) b ⋆
      bytes (BitVec.ofNat 64 (a.length + b.length)) c) ((a ++ b ++ c).At 0#64) := by
  have h1 := Mem.At_append_sep (a ++ b) c 0#64 (by simpa [List.length_append] using hle)
  have h2 := Mem.At_append_sep a b 0#64 (by omega)
  rw [BitVec.zero_add, List.length_append] at h1
  rw [BitVec.zero_add] at h2
  have hcomb :
      Eq (((a ++ b) ++ c).At 0#64) =
        (Eq (a.At 0#64) ⋆ Eq (b.At (BitVec.ofNat 64 a.length)) ⋆
          Eq (c.At (BitVec.ofNat 64 (a.length + b.length)))) :=
    h1.trans (congrArg (· ⋆ Eq (c.At (BitVec.ofNat 64 (a.length + b.length)))) h2)
  change (Eq (a.At 0#64) ⋆ Eq (b.At (BitVec.ofNat 64 a.length)) ⋆
    Eq (c.At (BitVec.ofNat 64 (a.length + b.length)))) (((a ++ b) ++ c).At 0#64)
  rw [← hcomb]

theorem cborEncode_specAt (isText : Bool) (dstCap : Nat) :
    SpecAt [i64, i64, i64, i64, i64] cborEnv cborModule cbor_encode_bytes
      (CborEncodeFiPre isText dstCap) (CborEncodeFiPost isText dstCap) := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  rintro ⟨pSrc, lSrc, pDst, cDst, fTxt, ⟨⟩⟩ mem ⟨src, rfl, rfl, rfl, rfl, rfl, rfl, hfit, _⟩ _
  have hm := cj_sep_at0_append2 src (List.replicate dstCap 0) (by simp; omega)
  have h1 := cj_bv64_lt (show src.length < 2 ^ 64 by omega)
  have h2 := cj_bv64_lt (show dstCap < 2 ^ 64 by omega)
  refine wp_ofMod_of_env cborModule_ok (by dsimp [cborModule, cbor_fns]; simp)
    (cborEnv_has_encodeBytes _ _ _ _
      ⟨src, List.replicate dstCap 0, emp, (by rw [h1]; exact Nat.le_refl _), (by omega),
        (by rw [h2]; simp), (by simp; omega), by framecalc using hm,
        fun rc dst' m' hdst' hpost hm' => ?_⟩)
  intro src' hmEq _ _
  have hlenEq : src.length = src'.length := by
    have := congrArg List.length hmEq; simp at this; omega
  obtain ⟨rfl, _⟩ := List.append_inj hmEq hlenEq
  have hdstLen : dst'.length = dstCap := by simpa using hdst'
  have hload : m'.loadBytes (BitVec.ofNat 64 src.length) dst'.length = some dst' :=
    loadBytes_sep_At (by omega) (by framecalc using hm')
  have htxtB : ((if isText then 1#64 else 0#64) != 0#64) = isText := by cases isText <;> decide
  rw [h1, List.take_length, h2, htxtB] at hpost
  cases henc : cborEncodeBytes isText src with
  | none => rw [henc] at hpost; exact hpost.1
  | some e =>
    rw [henc] at hpost
    dsimp only at hpost ⊢
    by_cases hle : e.length ≤ dstCap
    · rw [ite_eq_left hle] at hpost ⊢
      refine ⟨hpost.1, ?_⟩
      have hp := cj_loadBytes_prefix hle (hdstLen ▸ hload)
      rw [hpost.2] at hp
      exact hp
    · rw [ite_eq_right hle] at hpost ⊢; exact hpost.1

theorem cborDecode_specAt (expectedMt : UInt64) (dstCap : Nat) :
    SpecAt [i64, i64, i64, i64, i64] cborEnv cborModule cbor_decode_bytes
      (CborDecodeFiPre expectedMt dstCap) (CborDecodeFiPost expectedMt dstCap) := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  rintro ⟨pSrc, lSrc, pDst, cDst, fMt, ⟨⟩⟩ mem ⟨src, rfl, rfl, rfl, rfl, rfl, rfl, hfit, _⟩ _
  have hm := cj_sep_at0_append2 src (List.replicate dstCap 0) (by simp; omega)
  have h1 := cj_bv64_lt (show src.length < 2 ^ 64 by omega)
  have h2 := cj_bv64_lt (show dstCap < 2 ^ 64 by omega)
  refine wp_ofMod_of_env cborModule_ok (by dsimp [cborModule, cbor_fns]; simp)
    (cborEnv_has_decodeBytes _ _ _ _
      ⟨src, List.replicate dstCap 0, emp, (by rw [h1]; exact Nat.le_refl _), (by omega),
        (by rw [h2]; simp), (by simp; omega), by framecalc using hm,
        fun rc dst' m' hdst' hpost hm' => ?_⟩)
  intro src' hmEq _ _
  have hlenEq : src.length = src'.length := by
    have := congrArg List.length hmEq; simp at this; omega
  obtain ⟨rfl, _⟩ := List.append_inj hmEq hlenEq
  have hdstLen : dst'.length = dstCap := by simpa using hdst'
  have hload : m'.loadBytes (BitVec.ofNat 64 src.length) dst'.length = some dst' :=
    loadBytes_sep_At (by omega) (by framecalc using hm')
  rw [h1, List.take_length, h2] at hpost
  change match cborDecodeBytes expectedMt.toNat src with
    | some p => if p.length ≤ dstCap then rc = BitVec.ofNat 64 p.length ∧ dst'.take p.length = p
      else rc = 0xffffffffffffffff#64 ∧ dst' = List.replicate dstCap 0
    | none => rc = 0xffffffffffffffff#64 ∧ dst' = List.replicate dstCap 0 at hpost
  cases hdec : cborDecodeBytes expectedMt.toNat src with
  | none => rw [hdec] at hpost; exact hpost.1
  | some p =>
    rw [hdec] at hpost
    dsimp only at hpost ⊢
    by_cases hle : p.length ≤ dstCap
    · rw [ite_eq_left hle] at hpost ⊢
      refine ⟨hpost.1, ?_⟩
      have hp := cj_loadBytes_prefix hle (hdstLen ▸ hload)
      rw [hpost.2] at hp
      exact hp
    · rw [ite_eq_right hle] at hpost ⊢; exact hpost.1

theorem cborValidateDet_specAt (workCap : Nat) :
    SpecAt [i64, i64, i64, i64] cborEnv cborModule cbor_validate_det
      (CborValidateDetFiPre workCap) (CborValidateDetFiPost workCap) := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  rintro ⟨pSrc, lSrc, pWork, cWork, ⟨⟩⟩ mem ⟨src, rfl, rfl, rfl, rfl, rfl, hfit⟩ _
  have hm := cj_sep_at0_append2 src (List.replicate workCap 0) (by simp; omega)
  have h1 := cj_bv64_lt (show src.length < 2 ^ 64 by omega)
  have h2 := cj_bv64_lt (show workCap < 2 ^ 64 by omega)
  refine wp_ofMod_of_env cborModule_ok (by dsimp [cborModule, cbor_fns]; simp)
    (cborEnv_has_validateDet _ _ _ _
      ⟨src, List.replicate workCap 0, emp, (by rw [h1]; exact Nat.le_refl _), (by omega),
        (by rw [h2]; simp), (by simp; omega), by framecalc using hm,
        fun rc wb' m' _ hrc _ => ?_⟩)
  intro src' hmEq _
  have hlenEq : src.length = src'.length := by
    have := congrArg List.length hmEq; simp at this; omega
  obtain ⟨rfl, _⟩ := List.append_inj hmEq hlenEq
  simpa [h1, h2, List.take_length] using hrc

theorem jsonValidate_specAt (workCap : Nat) :
    SpecAt [i64, i64, i64, i64] jsonEnv jsonModule json_validate_bytes
      (JsonValidateFiPre workCap) (JsonValidateFiPost workCap) := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  rintro ⟨pSrc, lSrc, pWork, cWork, ⟨⟩⟩ mem ⟨src, rfl, rfl, rfl, rfl, rfl, hlt, hfit⟩ _
  have hm := cj_sep_at0_append2 src (List.replicate workCap 0) (by simp; omega)
  have h1 := cj_bv64_lt (show src.length < 2 ^ 64 by omega)
  have h2 := cj_bv64_lt (show workCap < 2 ^ 64 by omega)
  refine wp_ofMod_of_env jsonModule_ok (by dsimp [jsonModule, json_fns]; simp)
    (jsonEnv_has_validate _ _ _ _
      ⟨src, List.replicate workCap 0, emp, (by rw [h1]; exact Nat.le_refl _),
        (by rw [h1]; exact hlt), (by omega), (by rw [h2]; simp), (by simp; omega),
        by framecalc using hm, fun rc wb' m' _ hrc _ => ?_⟩)
  intro src' hmEq _ _
  have hlenEq : src.length = src'.length := by
    have := congrArg List.length hmEq; simp at this; omega
  obtain ⟨rfl, _⟩ := List.append_inj hmEq hlenEq
  simpa [h1, h2, List.take_length] using hrc

theorem jsonScanStats_specAt (workCap : Nat) :
    SpecAt [i64, i64, i64, i64, i64] jsonEnv jsonModule json_scan_stats
      (JsonScanStatsFiPre workCap) (JsonScanStatsFiPost workCap) := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  rintro ⟨pSrc, lSrc, pWork, cWork, pOut, ⟨⟩⟩ mem ⟨src, rfl, rfl, rfl, rfl, rfl, rfl, hlt, hfit⟩ _
  have hm := cj_sep_at0_append3 src (List.replicate workCap 0)
    (List.replicate jsonStatsOutBytes 0) (by simp; omega)
  have heqRep : List.replicate (workCap + jsonStatsOutBytes) (0 : UInt8) =
      List.replicate workCap 0 ++ List.replicate jsonStatsOutBytes 0 :=
    cj_list_replicate_add workCap jsonStatsOutBytes 0
  rw [heqRep, ← List.append_assoc]
  simp only [List.length_replicate] at hm
  have h1 := cj_bv64_lt (show src.length < 2 ^ 64 by omega)
  have h2 := cj_bv64_lt (show workCap < 2 ^ 64 by omega)
  refine wp_ofMod_of_env jsonModule_ok (by dsimp [jsonModule, json_fns]; simp)
    (jsonEnv_has_scanStats _ _ _ _
      ⟨src, List.replicate workCap 0, List.replicate jsonStatsOutBytes 0, emp,
        (by rw [h1]; exact Nat.le_refl _), (by rw [h1]; exact hlt), (by omega),
        (by rw [h2]; simp), (by simp; omega), (by decide), (by decide),
        by framecalc using hm, fun rc wb' outBs' m' _ hout' hpost hm' => ?_⟩)
  intro src' hmEq _ _
  have hlenEq : src.length = src'.length := by
    have := congrArg List.length hmEq; simp at this; omega
  rw [List.append_assoc, ← cj_list_replicate_add] at hmEq
  obtain ⟨rfl, _⟩ := List.append_inj hmEq hlenEq
  have houtLen : outBs'.length = jsonStatsOutBytes := by simpa using hout'
  have hout24 : outBs'.length = 24 := by simpa [jsonStatsOutBytes] using houtLen
  have hload : m'.loadBytes (BitVec.ofNat 64 (src.length + workCap)) jsonStatsOutBytes =
      some outBs' := by
    rw [← houtLen]
    exact loadBytes_sep_At (by omega) (by framecalc using hm')
  rw [h1, h2, List.take_length] at hpost
  cases hjs : jsonScanStatsSpec workCap src with
  | none => rw [hjs] at hpost; exact hpost.1
  | some t =>
    rcases t with ⟨vc, md, rk⟩
    rw [hjs] at hpost
    dsimp only at hpost ⊢
    have htake : outBs'.take 24 = outBs' := List.take_of_length_le (by omega)
    rw [htake] at hpost
    refine ⟨hpost.1, ?_⟩
    rw [← hpost.2]
    exact hload

end

@[expose] public section

/-- Extract verified `Pack64` entrypoint for `cbor_encode_bytes`. -/
def cborEncodeFiVerified {P : Prog} (hc : FastInterp.compile cborModule = .ok P)
    (isText : Bool) (dstCap : Nat := defaultCborCap) :
    Verified [i64, i64, i64, i64, i64] :=
  (cborVerifiedMod hc).entry cborModule_ok rfl
    (by dsimp [cborVerifiedMod, VerifiedMod.fuse, VerifiedMod.fuseWith, VerifiedMod.ofCompile,
      cborModule, cbor_fns]; simp)
    (cborEncode_specAt isText dstCap)

/-- Extract verified `Pack64` entrypoint for `cbor_decode_bytes`. -/
def cborDecodeFiVerified {P : Prog} (hc : FastInterp.compile cborModule = .ok P)
    (expectedMt : UInt64) (dstCap : Nat := defaultCborCap) :
    Verified [i64, i64, i64, i64, i64] :=
  (cborVerifiedMod hc).entry cborModule_ok rfl
    (by dsimp [cborVerifiedMod, VerifiedMod.fuse, VerifiedMod.fuseWith, VerifiedMod.ofCompile,
      cborModule, cbor_fns]; simp)
    (cborDecode_specAt expectedMt dstCap)

/-- Extract verified `Pack64` entrypoint for `cbor_validate_det`. -/
def cborValidateDetFiVerified {P : Prog} (hc : FastInterp.compile cborModule = .ok P)
    (workCap : Nat := cborWorkDetBytes) : Verified [i64, i64, i64, i64] :=
  (cborVerifiedMod hc).entry cborModule_ok rfl
    (by dsimp [cborVerifiedMod, VerifiedMod.fuse, VerifiedMod.fuseWith, VerifiedMod.ofCompile,
      cborModule, cbor_fns]; simp)
    (cborValidateDet_specAt workCap)

/-- Extract verified `Pack64` entrypoint for `json_validate_bytes`. -/
def jsonValidateFiVerified {P : Prog} (hc : FastInterp.compile jsonModule = .ok P)
    (workCap : Nat := jsonWorkBytes) : Verified [i64, i64, i64, i64] :=
  (jsonVerifiedMod hc).entry jsonModule_ok rfl
    (by dsimp [jsonVerifiedMod, VerifiedMod.fuse, VerifiedMod.fuseWith, VerifiedMod.ofCompile,
      jsonModule, json_fns]; simp)
    (jsonValidate_specAt workCap)

/-- Extract verified `Pack64` entrypoint for `json_scan_stats`. -/
def jsonScanStatsFiVerified {P : Prog} (hc : FastInterp.compile jsonModule = .ok P)
    (workCap : Nat := jsonWorkBytes) : Verified [i64, i64, i64, i64, i64] :=
  (jsonVerifiedMod hc).entry jsonModule_ok rfl
    (by dsimp [jsonVerifiedMod, VerifiedMod.fuse, VerifiedMod.fuseWith, VerifiedMod.ofCompile,
      jsonModule, json_fns]; simp)
    (jsonScanStats_specAt workCap)

/-- Fuel-free `Pack64` CBOR byte/text string encoding returning `some encoded` or `none`. -/
def cborEncodeFiRun {P : Prog} (hc : FastInterp.compile cborModule = .ok P)
    (pp : PackedProg := cborPackedProg hc)
    (isText : Bool) (dstCap : Nat := defaultCborCap) (src : ByteArray)
    (hFit : src.size + dstCap < USize.size) (hCapNe : dstCap < 2 ^ 64 - 1) : Option ByteArray :=
  let mem0 : ByteArray := src ++ ByteArray.mk (Array.replicate dstCap 0)
  runVerifiedPackedWith (cborEncodeFiVerified hc isText dstCap) pp
    (0#64, BitVec.ofNat 64 src.size, BitVec.ofNat 64 src.size, BitVec.ofNat 64 dstCap,
      (if isText then 1#64 else 0#64), ())
    mem0
    ⟨src.data.toList, by simp [mem0, ByteArray.data_append, Array.toList_replicate],
      rfl, rfl, rfl, rfl, rfl, Nat.lt_of_lt_of_le hFit USize.size_le, hCapNe⟩
    (by rw [cj_ba_append_rep_size]; exact hFit)
    fun rc mem' =>
      if rc == 0xffffffffffffffff then none
      else some (mem'.extract src.size (src.size + rc.toNat))

/-- Fuel-free `Pack64` CBOR byte/text string decoding returning `some payload` or `none`. -/
def cborDecodeFiRun {P : Prog} (hc : FastInterp.compile cborModule = .ok P)
    (pp : PackedProg := cborPackedProg hc)
    (expectedMt : UInt64) (dstCap : Nat := defaultCborCap) (src : ByteArray)
    (hFit : src.size + dstCap < USize.size) (hCapNe : dstCap < 2 ^ 64 - 1) : Option ByteArray :=
  let mem0 : ByteArray := src ++ ByteArray.mk (Array.replicate dstCap 0)
  runVerifiedPackedWith (cborDecodeFiVerified hc expectedMt dstCap) pp
    (0#64, BitVec.ofNat 64 src.size, BitVec.ofNat 64 src.size, BitVec.ofNat 64 dstCap,
      expectedMt.toBitVec, ())
    mem0
    ⟨src.data.toList, by simp [mem0, ByteArray.data_append, Array.toList_replicate],
      rfl, rfl, rfl, rfl, rfl, Nat.lt_of_lt_of_le hFit USize.size_le, hCapNe⟩
    (by rw [cj_ba_append_rep_size]; exact hFit)
    fun rc mem' =>
      if rc == 0xffffffffffffffff then none
      else some (mem'.extract src.size (src.size + rc.toNat))

/-- Fuel-free `Pack64` deterministic CBOR validation execution returning `1` (valid) or `0`. -/
def cborValidateDetFiRun {P : Prog} (hc : FastInterp.compile cborModule = .ok P)
    (pp : PackedProg := cborPackedProg hc)
    (workCap : Nat := cborWorkDetBytes) (src : ByteArray)
    (hFit : src.size + workCap < USize.size) : UInt64 :=
  let mem0 : ByteArray := src ++ ByteArray.mk (Array.replicate workCap 0)
  runVerifiedPackedRc (cborValidateDetFiVerified hc workCap) pp
    (0#64, BitVec.ofNat 64 src.size, BitVec.ofNat 64 src.size, BitVec.ofNat 64 workCap, ())
    mem0
    ⟨src.data.toList, by simp [mem0, ByteArray.data_append, Array.toList_replicate],
      rfl, rfl, rfl, rfl, Nat.lt_of_lt_of_le hFit USize.size_le⟩
    (by rw [cj_ba_append_rep_size]; exact hFit)

/-- Fuel-free `Pack64` strict JSON validation execution returning `1` (valid) or `0`. -/
def jsonValidateFiRun {P : Prog} (hc : FastInterp.compile jsonModule = .ok P)
    (pp : PackedProg := jsonPackedProg hc)
    (workCap : Nat := jsonWorkBytes) (src : ByteArray)
    (hLt : src.size < 2 ^ 64 - 1) (hFit : src.size + workCap < USize.size) : UInt64 :=
  let mem0 : ByteArray := src ++ ByteArray.mk (Array.replicate workCap 0)
  runVerifiedPackedRc (jsonValidateFiVerified hc workCap) pp
    (0#64, BitVec.ofNat 64 src.size, BitVec.ofNat 64 src.size, BitVec.ofNat 64 workCap, ())
    mem0
    ⟨src.data.toList, by simp [mem0, ByteArray.data_append, Array.toList_replicate],
      rfl, rfl, rfl, rfl, hLt, Nat.lt_of_lt_of_le hFit USize.size_le⟩
    (by rw [cj_ba_append_rep_size]; exact hFit)

/-- Fuel-free `Pack64` JSON stats scan returning `some stats24Bytes` or `none`. -/
def jsonScanStatsFiRun {P : Prog} (hc : FastInterp.compile jsonModule = .ok P)
    (pp : PackedProg := jsonPackedProg hc)
    (workCap : Nat := jsonWorkBytes) (src : ByteArray)
    (hLt : src.size < 2 ^ 64 - 1)
    (hFit : src.size + workCap + jsonStatsOutBytes < USize.size) : Option ByteArray :=
  let mem0 : ByteArray := src ++ ByteArray.mk (Array.replicate (workCap + jsonStatsOutBytes) 0)
  runVerifiedPackedWith (jsonScanStatsFiVerified hc workCap) pp
    (0#64, BitVec.ofNat 64 src.size, BitVec.ofNat 64 src.size, BitVec.ofNat 64 workCap,
      BitVec.ofNat 64 (src.size + workCap), ())
    mem0
    ⟨src.data.toList, by simp [mem0, ByteArray.data_append, Array.toList_replicate],
      rfl, rfl, rfl, rfl, rfl, hLt, Nat.lt_of_lt_of_le hFit USize.size_le⟩
    (by rw [cj_ba_append_rep_size]; omega)
    fun rc mem' =>
      if rc == 0 then none
      else some (mem'.extract (src.size + workCap) (src.size + workCap + jsonStatsOutBytes))

end

public section

private theorem cj_extract_of_loadBytes {mem' : ByteArray} {m' : Mem 64}
    {off k : Nat} {out : List UInt8}
    (href : MemRefines mem' m') (hsz : mem'.size < USize.size)
    (hfit : off + k ≤ mem'.size)
    (hload : m'.loadBytes (BitVec.ofNat 64 off) k = some out) :
    mem'.extract off (off + k) = ⟨out.toArray⟩ := by
  by_cases h0 : k = 0
  · subst h0
    rw [mem_loadBytes_def] at hload
    simp only [List.range_zero, List.map_nil, List.mapM_nil, Option.pure_def,
      Option.some.injEq] at hload
    subst hload
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [ByteArray.data_extract]
    simp
  · have hk : 1 ≤ k := Nat.pos_of_ne_zero h0
    have hmb := memRefines_loadBytes href hsz hk hload
    have husize : USize.size ≤ 2 ^ 64 := USize.size_le
    rw [cj_bv64_lt (by omega)] at hmb
    have hlist : (mem'.extract off (off + k)).data.toList = out := by
      rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
        show off + k - off = k by omega, ← baSlice_eq_drop_take mem' off k hfit]
      exact hmb.2
    exact ByteArray.ext (Array.toList_inj.mp hlist)

/-- Exact `Pack64` FastInterp correctness for `cbor_encode_bytes` (`≤ std3`). -/
theorem cborEncodeFiRun_eq {P : Prog} (hc : FastInterp.compile cborModule = .ok P)
    (pp : PackedProg := cborPackedProg hc)
    (isText : Bool) (dstCap : Nat := defaultCborCap) (src : ByteArray)
    (hFit : src.size + dstCap < USize.size) (hCapNe : dstCap < 2 ^ 64 - 1) :
    cborEncodeFiRun hc pp isText dstCap src hFit hCapNe =
      match cborEncodeBytes isText src.data.toList with
      | some e => if e.length ≤ dstCap then some ⟨e.toArray⟩ else none
      | none => none := by
  dsimp only [cborEncodeFiRun]
  let args : Tup Val [i64, i64, i64, i64, i64] :=
    (0#64, BitVec.ofNat 64 src.size, BitVec.ofNat 64 src.size, BitVec.ofNat 64 dstCap,
      (if isText then 1#64 else 0#64), ())
  let mem0 : ByteArray := src ++ ByteArray.mk (Array.replicate dstCap 0)
  have husize : USize.size ≤ 2 ^ 64 := USize.size_le
  have hsrcSz : src.data.toList.length = src.size := by simp
  have hPre : (cborEncodeFiVerified hc isText dstCap).Pre args mem0.data.toList :=
    ⟨src.data.toList, by simp [mem0, ByteArray.data_append, Array.toList_replicate],
      rfl, rfl, rfl, rfl, rfl, by omega, hCapNe⟩
  have hMemSz : mem0.size < USize.size := by rw [cj_ba_append_rep_size]; exact hFit
  obtain ⟨rc, mem', m', heq, hsz, href, hpost⟩ :=
    runVerifiedPackedWith_sound (cborEncodeFiVerified hc isText dstCap) pp args mem0 hPre hMemSz
      (fun rc mem' => if rc == 0xffffffffffffffff then none
        else some (mem'.extract src.size (src.size + rc.toNat)))
  erw [heq]
  have hmemSize : mem'.size = src.size + dstCap := by rw [hsz, cj_ba_append_rep_size]
  have hsp := hpost src.data.toList (by simp [mem0, ByteArray.data_append, Array.toList_replicate])
    (by omega) hCapNe
  cases henc : cborEncodeBytes isText src.data.toList with
  | none =>
    rw [henc] at hsp; dsimp only at hsp
    have hrc : rc = 0xffffffffffffffff := UInt64.eq_of_toBitVec_eq hsp
    simp [hrc]
  | some e =>
    rw [henc] at hsp; dsimp only at hsp ⊢
    by_cases hle : e.length ≤ dstCap
    · rw [ite_eq_left hle] at hsp ⊢
      rcases hsp with ⟨hrcBv, hload⟩
      have hrcLt : e.length < 2 ^ 64 := by omega
      have hrcNat : rc.toNat = e.length := by
        have ht := congrArg BitVec.toNat hrcBv
        rwa [cj_bv64_lt hrcLt] at ht
      have hrcNe : (rc == 0xffffffffffffffff) = false := by
        rw [beq_false_of_ne]
        intro hbad
        have ht := congrArg UInt64.toNat hbad
        change rc.toNat = 2 ^ 64 - 1 at ht
        omega
      rw [hrcNe]; simp only [Bool.false_eq_true, ↓reduceIte, hrcNat]
      exact congrArg some
        (cj_extract_of_loadBytes href (by rw [hmemSize]; exact hFit) (by omega) hload)
    · rw [ite_eq_right hle] at hsp ⊢
      have hrc : rc = 0xffffffffffffffff := UInt64.eq_of_toBitVec_eq hsp
      simp [hrc]

/-- Exact `Pack64` FastInterp correctness for `cbor_decode_bytes` (`≤ std3`). -/
theorem cborDecodeFiRun_eq {P : Prog} (hc : FastInterp.compile cborModule = .ok P)
    (pp : PackedProg := cborPackedProg hc)
    (expectedMt : UInt64) (dstCap : Nat := defaultCborCap) (src : ByteArray)
    (hFit : src.size + dstCap < USize.size) (hCapNe : dstCap < 2 ^ 64 - 1) :
    cborDecodeFiRun hc pp expectedMt dstCap src hFit hCapNe =
      match cborDecodeBytes expectedMt.toNat src.data.toList with
      | some p => if p.length ≤ dstCap then some ⟨p.toArray⟩ else none
      | none => none := by
  dsimp only [cborDecodeFiRun]
  let args : Tup Val [i64, i64, i64, i64, i64] :=
    (0#64, BitVec.ofNat 64 src.size, BitVec.ofNat 64 src.size, BitVec.ofNat 64 dstCap,
      expectedMt.toBitVec, ())
  let mem0 : ByteArray := src ++ ByteArray.mk (Array.replicate dstCap 0)
  have husize : USize.size ≤ 2 ^ 64 := USize.size_le
  have hsrcSz : src.data.toList.length = src.size := by simp
  have hPre : (cborDecodeFiVerified hc expectedMt dstCap).Pre args mem0.data.toList :=
    ⟨src.data.toList, by simp [mem0, ByteArray.data_append, Array.toList_replicate],
      rfl, rfl, rfl, rfl, rfl, by omega, hCapNe⟩
  have hMemSz : mem0.size < USize.size := by rw [cj_ba_append_rep_size]; exact hFit
  obtain ⟨rc, mem', m', heq, hsz, href, hpost⟩ :=
    runVerifiedPackedWith_sound (cborDecodeFiVerified hc expectedMt dstCap) pp args mem0 hPre
      hMemSz (fun rc mem' => if rc == 0xffffffffffffffff then none
        else some (mem'.extract src.size (src.size + rc.toNat)))
  erw [heq]
  have hmemSize : mem'.size = src.size + dstCap := by rw [hsz, cj_ba_append_rep_size]
  have hsp := hpost src.data.toList (by simp [mem0, ByteArray.data_append, Array.toList_replicate])
    (by omega) hCapNe
  cases hdec : cborDecodeBytes expectedMt.toNat src.data.toList with
  | none =>
    rw [hdec] at hsp; dsimp only at hsp
    have hrc : rc = 0xffffffffffffffff := UInt64.eq_of_toBitVec_eq hsp
    simp [hrc]
  | some p =>
    rw [hdec] at hsp; dsimp only at hsp ⊢
    by_cases hle : p.length ≤ dstCap
    · rw [ite_eq_left hle] at hsp ⊢
      rcases hsp with ⟨hrcBv, hload⟩
      have hrcLt : p.length < 2 ^ 64 := by omega
      have hrcNat : rc.toNat = p.length := by
        have ht := congrArg BitVec.toNat hrcBv
        rwa [cj_bv64_lt hrcLt] at ht
      have hrcNe : (rc == 0xffffffffffffffff) = false := by
        rw [beq_false_of_ne]
        intro hbad
        have ht := congrArg UInt64.toNat hbad
        change rc.toNat = 2 ^ 64 - 1 at ht
        omega
      rw [hrcNe]; simp only [Bool.false_eq_true, ↓reduceIte, hrcNat]
      exact congrArg some
        (cj_extract_of_loadBytes href (by rw [hmemSize]; exact hFit) (by omega) hload)
    · rw [ite_eq_right hle] at hsp ⊢
      have hrc : rc = 0xffffffffffffffff := UInt64.eq_of_toBitVec_eq hsp
      simp [hrc]

/-- Exact `Pack64` FastInterp correctness for `cbor_validate_det` (`≤ std3`). -/
theorem cborValidateDetFiRun_eq {P : Prog} (hc : FastInterp.compile cborModule = .ok P)
    (pp : PackedProg := cborPackedProg hc)
    (workCap : Nat := cborWorkDetBytes) (src : ByteArray)
    (hFit : src.size + workCap < USize.size) :
    (cborValidateDetFiRun hc pp workCap src hFit).toBitVec =
      (if cborValidDetDepth (workCap / 40) src.data.toList then 1#64 else 0#64) := by
  dsimp only [cborValidateDetFiRun]
  obtain ⟨_, _, _, _, hpost⟩ := runVerifiedPackedRc_post (cborValidateDetFiVerified hc workCap)
    pp _ _ _ _
  have hsrcSz : src.data.toList.length = src.size := by simp
  exact hpost src.data.toList (by simp [ByteArray.data_append, Array.toList_replicate])
    (by have := USize.size_le; omega)

/-- Exact `Pack64` FastInterp correctness for `json_validate_bytes` (`≤ std3`). -/
theorem jsonValidateFiRun_eq {P : Prog} (hc : FastInterp.compile jsonModule = .ok P)
    (pp : PackedProg := jsonPackedProg hc)
    (workCap : Nat := jsonWorkBytes) (src : ByteArray)
    (hLt : src.size < 2 ^ 64 - 1) (hFit : src.size + workCap < USize.size) :
    (jsonValidateFiRun hc pp workCap src hLt hFit).toBitVec =
      (if (jsonScanStatsSpec workCap src.data.toList).isSome then 1#64 else 0#64) := by
  dsimp only [jsonValidateFiRun]
  obtain ⟨_, _, _, _, hpost⟩ := runVerifiedPackedRc_post (jsonValidateFiVerified hc workCap)
    pp _ _ _ _
  have hsrcSz : src.data.toList.length = src.size := by simp
  exact hpost src.data.toList (by simp [ByteArray.data_append, Array.toList_replicate])
    (by omega) (by have := USize.size_le; omega)

/-- Exact `Pack64` FastInterp correctness for `json_scan_stats` (`≤ std3`). -/
theorem jsonScanStatsFiRun_eq {P : Prog} (hc : FastInterp.compile jsonModule = .ok P)
    (pp : PackedProg := jsonPackedProg hc)
    (workCap : Nat := jsonWorkBytes) (src : ByteArray)
    (hLt : src.size < 2 ^ 64 - 1)
    (hFit : src.size + workCap + jsonStatsOutBytes < USize.size) :
    jsonScanStatsFiRun hc pp workCap src hLt hFit =
      match jsonScanStatsSpec workCap src.data.toList with
      | some (vc, md, rk) =>
        some ⟨(bytesOf (t := i64)
          [BitVec.ofNat 64 vc, BitVec.ofNat 64 md, BitVec.ofNat 64 rk]).toArray⟩
      | none => none := by
  dsimp only [jsonScanStatsFiRun]
  let args : Tup Val [i64, i64, i64, i64, i64] :=
    (0#64, BitVec.ofNat 64 src.size, BitVec.ofNat 64 src.size, BitVec.ofNat 64 workCap,
      BitVec.ofNat 64 (src.size + workCap), ())
  let mem0 : ByteArray := src ++ ByteArray.mk (Array.replicate (workCap + jsonStatsOutBytes) 0)
  have husize : USize.size ≤ 2 ^ 64 := USize.size_le
  have hsrcSz : src.data.toList.length = src.size := by simp
  have hPre : (jsonScanStatsFiVerified hc workCap).Pre args mem0.data.toList :=
    ⟨src.data.toList, by simp [mem0, ByteArray.data_append, Array.toList_replicate],
      rfl, rfl, rfl, rfl, rfl, by omega, by omega⟩
  have hMemSz : mem0.size < USize.size := by rw [cj_ba_append_rep_size]; omega
  obtain ⟨rc, mem', m', heq, hsz, href, hpost⟩ :=
    runVerifiedPackedWith_sound (jsonScanStatsFiVerified hc workCap) pp args mem0 hPre hMemSz
      (fun rc mem' => if rc == 0 then none
        else some (mem'.extract (src.size + workCap) (src.size + workCap + jsonStatsOutBytes)))
  erw [heq]
  have hmemSize : mem'.size = src.size + (workCap + jsonStatsOutBytes) := by
    rw [hsz, cj_ba_append_rep_size]
  have hsp := hpost src.data.toList (by simp [mem0, ByteArray.data_append, Array.toList_replicate])
    (by omega) (by omega)
  cases hjs : jsonScanStatsSpec workCap src.data.toList with
  | none =>
    rw [hjs] at hsp; dsimp only at hsp
    have hrc : rc = 0 := UInt64.eq_of_toBitVec_eq hsp
    simp [hrc]
  | some t =>
    rcases t with ⟨vc, md, rk⟩
    rw [hjs] at hsp; dsimp only at hsp ⊢
    rcases hsp with ⟨hrcBv, hload⟩
    have hrc1 : rc = 1 := UInt64.eq_of_toBitVec_eq hrcBv
    simp only [hrc1, show ((1 : UInt64) == 0) = false from by decide,
      Bool.false_eq_true, ↓reduceIte]
    rw [hsrcSz] at hload
    exact congrArg some (cj_extract_of_loadBytes href
      (by rw [hmemSize]; exact hFit) (by unfold jsonStatsOutBytes at *; omega) hload)

/-- End-to-end zero-copy, fuel-free `Pack64` FastInterp CBOR round-trip theorem (`≤ std3`). -/
theorem cbor_fastInterp_roundtrip {P : Prog} (hc : FastInterp.compile cborModule = .ok P)
    (pp : PackedProg := cborPackedProg hc)
    (isText : Bool) (encCap decCap : Nat) (src : ByteArray)
    (hUtf : isText = true → validUtf8 src.data.toList = true)
    (hEncCap : 9 + src.size ≤ encCap) (hDecCap : src.size ≤ decCap)
    (hFitE : src.size + encCap < USize.size) (_hFitD : encCap + decCap < USize.size)
    (hEncNe : encCap < 2 ^ 64 - 1) (hDecNe : decCap < 2 ^ 64 - 1) :
    ∃ enc : ByteArray,
      cborEncodeFiRun hc pp isText encCap src hFitE hEncNe = some enc ∧
      enc.size ≤ encCap ∧
      ∀ hFitD' : enc.size + decCap < USize.size,
        cborDecodeFiRun hc pp (if isText then 3 else 2) decCap enc hFitD' hDecNe = some src := by
  have husize : USize.size ≤ 2 ^ 64 := USize.size_le
  have hsrcSz : src.data.toList.length = src.size := by simp
  have hutfB : (isText && !validUtf8 src.data.toList) = false := by
    cases isText with
    | false => rfl
    | true => simp [hUtf rfl]
  have hltSrc : src.data.toList.length < 0x10000000000000000 := by simp; omega
  have hencSome : cborEncodeBytes isText src.data.toList =
      some (cborHeadBytes (if isText then 3 else 2) src.data.toList.length ++ src.data.toList) := by
    unfold cborEncodeBytes
    rw [ite_eq_right (by simpa using hutfB), ite_eq_left hltSrc]
  let encL := cborHeadBytes (if isText then 3 else 2) src.data.toList.length ++ src.data.toList
  have hencLen : encL.length ≤ encCap := by
    dsimp [encL]; rw [List.length_append, hsrcSz]
    have hb := cborHeadBytes_len_le9 (if isText then 3 else 2) src.data.toList.length
    exact Nat.le_trans (Nat.add_le_add_right hb src.size) hEncCap
  let enc : ByteArray := ⟨encL.toArray⟩
  refine ⟨enc, ?_, hencLen, fun hFitD' => ?_⟩
  · rw [cborEncodeFiRun_eq hc pp isText encCap src hFitE hEncNe, hencSome]
    dsimp only; rw [ite_eq_left hencLen]
  · have hdec : cborDecodeBytes (if isText then 3 else 2) enc.data.toList = some src.data.toList :=
      cborDecodeBytes_cborEncodeBytes hencSome
    have hmt : ((if isText then (3 : UInt64) else 2) : UInt64).toNat =
        (if isText then 3 else 2) := by cases isText <;> decide
    rw [cborDecodeFiRun_eq hc pp _ decCap enc hFitD' hDecNe, hmt, hdec]
    dsimp only; rw [ite_eq_left (by simpa using hDecCap)]

end

/-! ## 6. Strict `≤ std3` Axiom Assertions -/

public section

#assert_std3 cborDecodeBytes_cborEncodeBytes
#assert_std3 jsonScanStatsSpec_bounds
#assert_std3 cborModule_ok
#assert_std3 jsonModule_ok
#assert_std3 cbor_encode_decode_roundtrip_wp
#assert_std3 cborUnit
#assert_std3 cborInterpReal
#assert_std3 jsonUnit
#assert_std3 jsonInterpReal
#assert_std3 cborEncode_callSpec
#assert_std3 cborDecode_callSpec
#assert_std3 cborValidateDet_callSpec
#assert_std3 jsonValidate_callSpec
#assert_std3 jsonScanStats_callSpec
#assert_std3 cborEncodeProc
#assert_std3 cborDecodeProc
#assert_std3 cborValidateDetProc
#assert_std3 jsonValidateProc
#assert_std3 jsonScanStatsProc
#assert_std3 DualArchCborJsonCert.cborValidateDet_cross_arch_eq
#assert_std3 DualArchCborJsonCert.jsonValidate_cross_arch_eq
#assert_std3 DualArchCborJsonCert.jsonScanStats_cross_arch_eq
#assert_std3 cbor_roundtrip_real
#assert_std3 cborEncode_specAt
#assert_std3 cborDecode_specAt
#assert_std3 cborValidateDet_specAt
#assert_std3 jsonValidate_specAt
#assert_std3 jsonScanStats_specAt
#assert_std3 cborVerifiedMod
#assert_std3 jsonVerifiedMod

run_meta do
  for nm in [
    ``cborVerifiedMod, ``jsonVerifiedMod,
    ``cborEncodeFiVerified, ``cborDecodeFiVerified, ``cborValidateDetFiVerified,
    ``jsonValidateFiVerified, ``jsonScanStatsFiVerified,
    ``cborEncodeFiRun_eq, ``cborDecodeFiRun_eq, ``cborValidateDetFiRun_eq,
    ``jsonValidateFiRun_eq, ``jsonScanStatsFiRun_eq,
    ``cbor_fastInterp_roundtrip
  ] do
    let env ← Lean.getEnv
    let some ci := env.find? nm
      | throwError "{nm}: missing constant"
    if ci.isUnsafe then
      throwError "{nm}: marked unsafe"
    for ax in ← Lean.collectAxioms nm do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{nm}: unexpected axiom outside std3: {ax}"

end

end LeanQbe.T.Examples.Codecs
