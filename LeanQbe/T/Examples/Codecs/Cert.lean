/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Codecs.Proofs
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
# Arch-Free Verified `Codecs` Certificates, Dual-Arch `Realization`, & `Pack64` FastInterp
  (`Codecs.Cert`)

OS-neutral, ISA-independent (`0` `X64`/`Arm64` imports, `≤ std3`, `0` sorry) verification bundle
wiring all four systems codecs (`crc32c_bytes`, `lz4_compress_block`, `lz4_decompress_block`,
`utf8_validate_bytes`) into:

1. `codecsUnit` (`QbeUnit`) + `codecsInterpReal` (`@[interp_realization codecsUnit]`).
2. `NativeAbi` / `NativeDom` / `NativePost` / `QbeCallSpec` / `NativeProc` for all 4 entrypoints.
3. Arch-parametric `Realization sem codecsUnit` lifting (`CodeImage.Spec`, totality,
   cross-architecture determinism, and end-to-end dual-arch LZ4 round-trip soundness).
4. Single-compile fused `Pack64` `VerifiedMod` + 4 verified `Pack64` FastInterp entrypoints
   (`crc32cFiRun`, `utf8FiRun`, `lz4CompressFiRun`, `lz4DecompressFiRun`) with fuel-free
   soundness & end-to-end `ByteArray` LZ4 round-trip theorem (`≤ std3`).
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

/-! ## 1. Verified Unit & Interpreter Realization -/

/-- Verified QBE module bundle covering all 10 `codecsModule` C0 functions (`≤ std3`). -/
def codecsUnit : QbeUnit :=
  ⟨codecsModule, codecsEnv, codecsModule_ok⟩

/-- Kernel-sound interpreter realization for `codecsUnit`. -/
@[interp_realization codecsUnit]
def codecsInterpReal : InterpRealization codecsUnit :=
  InterpRealization.ofUnit codecsUnit rfl

/-! ## 2. Native ABIs, Domains, & Postconditions (`crc32c`, `lz4`, `utf8`) -/

/-- Scratch size (`8192` B = `2048 × u32`) for Slicing-by-8 CRC32C table workspace. -/
def codecsWorkCrcBytes : Nat := 8192

/-- Scratch size (`16384` B = `4096 × u32`) for LZ4 block hash table workspace. -/
def codecsWorkLz4Bytes : Nat := 16384

/-- Default native LZ4 output/recovery scratch capacity (`70000` B, sufficient for 64 KiB). -/
def defaultLz4Cap : Nat := 70000

/-- Native ABI for `crc32c_bytes(buf, len, work, work_len)`: 1 RO input + 8 KiB scratch. -/
def crc32cAbi : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0] #[codecsWorkCrcBytes] #[]

/-- Native ABI for `utf8_validate_bytes(buf, len)`: 1 RO input, 0 scratch. -/
def utf8Abi : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0]

/-- Native ABI for `lz4_compress_block(src, src_len, dst, dst_cap, work, work_len)`. -/
def lz4CompressAbi (dstCap : Nat := defaultLz4Cap) : NativeAbi :=
  NativeAbi.ofArgs
    #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0, .scratchPtr 1, .scratchLen 1]
    #[dstCap, codecsWorkLz4Bytes] #[(0, dstCap)]

/-- Native ABI for `lz4_decompress_block(src, src_len, dst, dst_cap)`. -/
def lz4DecompressAbi (dstCap : Nat := defaultLz4Cap) : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0]
    #[dstCap] #[(0, dstCap)]

/-- Single-input arena domain helper checking `abi` layout and `extra bs`. -/
def buf1Dom (abi : NativeAbi) (extra : List UInt8 → Bool := fun _ => true) : NativeDom :=
  fun ins =>
    nativeArenaDom abi maxNativeArenaBytes ins &&
      match ins.toList with
      | [bs] => extra bs
      | _ => false

/-- Admissible input domain for `crc32c_bytes`. -/
def crc32cDom : NativeDom :=
  buf1Dom crc32cAbi

/-- Admissible input domain for `utf8_validate_bytes`. -/
def utf8Dom : NativeDom :=
  buf1Dom utf8Abi

/-- Admissible input domain for `lz4_compress_block` (`dstCap` accommodates worst-case). -/
def lz4CompressDom (dstCap : Nat := defaultLz4Cap) : NativeDom :=
  buf1Dom (lz4CompressAbi dstCap) fun src =>
    decide (src.length ≤ 0x7E000000 ∧ lz4MaxCompressedSize src.length ≤ dstCap)

/-- Admissible input domain for `lz4_decompress_block`. -/
def lz4DecompressDom (dstCap : Nat := defaultLz4Cap) : NativeDom :=
  buf1Dom (lz4DecompressAbi dstCap)

/-- Native postcondition for `crc32c_bytes`: exact RFC 3720 bitwise Castagnoli CRC32C. -/
def Crc32cNativePost : NativePost :=
  fun ins obs =>
    ∃ bs : List UInt8, ins = #[bs] ∧ obs.rc = (crc32cSpec bs).setWidth 64 ∧ obs.outs = #[]

/-- Native postcondition for `utf8_validate_bytes`: exact RFC 3629 UTF-8 validity boolean. -/
def Utf8NativePost : NativePost :=
  fun ins obs =>
    ∃ bs : List UInt8, ins = #[bs] ∧
      obs.rc = (if validUtf8 bs then 1#64 else 0#64) ∧ obs.outs = #[]

/-- Native postcondition for `lz4_compress_block`: valid LZ4 stream encoding `src`. -/
def Lz4CompressNativePost (dstCap : Nat := defaultLz4Cap) : NativePost :=
  fun ins obs =>
    ∃ (src dst' : List UInt8),
      ins = #[src] ∧
      obs.outs = #[dst'] ∧
      dst'.length = dstCap ∧
      obs.rc.toNat ≤ lz4MaxCompressedSize src.length ∧
      Lz4Encodes [] src (dst'.take obs.rc.toNat)

/-- Native postcondition for `lz4_decompress_block`: exact `lz4Decode` match or `-1` reject. -/
def Lz4DecompressNativePost (dstCap : Nat := defaultLz4Cap) : NativePost :=
  fun ins obs =>
    ∃ (src dst' : List UInt8),
      ins = #[src] ∧
      obs.outs = #[dst'] ∧
      dst'.length = dstCap ∧
      match lz4Decode src with
      | some out =>
        if out.length ≤ dstCap then
          obs.rc = BitVec.ofNat 64 out.length ∧ dst'.take out.length = out
        else
          obs.rc = 0xFFFFFFFFFFFFFFFF#64
      | none => obs.rc = 0xFFFFFFFFFFFFFFFF#64

end

/-! ## 3. Arena & Separation Helpers and `QbeCallSpec` / `NativeProc` -/

public section

private theorem wp_ofModule_of_env {fn : Fn} (hfn : fn ∈ codecsModule.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (h : codecsEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp (Env.ofModule codecsModule codecsEnv) fn.body xs m Q X := by
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hfn
  exact (codecsModule_ok.ofModule.fnsOk pre fn post hsplit).2.2 xs m Q X
    ⟨List.mem_append_left _ (List.mem_map_of_mem hfn), h⟩

private theorem buf1Dom_spec {abi : NativeAbi} {extra : List UInt8 → Bool}
    {ins : NativeInputs} (h : buf1Dom abi extra ins = true) :
    nativeArenaDom abi maxNativeArenaBytes ins = true ∧
      ∃ bs : List UInt8, ins = #[bs] ∧ extra bs = true := by
  simp only [buf1Dom, Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  cases htl : ins.toList with
  | nil => simp [htl] at h
  | cons bs tl =>
    cases tl with
    | cons _ _ => simp [htl] at h
    | nil =>
      have hex : extra bs = true := by simpa [htl] using h.2
      have hins : ins = #[bs] := by
        apply Array.toList_inj.mp
        exact htl
      exact ⟨bs, hins, hex⟩

theorem buf1Dom_of {abi : NativeAbi} {extra : List UInt8 → Bool} {bs : List UInt8}
    (hwf : abi.wellFormed 1 = true)
    (hfit : bs.length + abi.scratch.toList.sum ≤ maxNativeArenaBytes)
    (hex : extra bs = true) :
    buf1Dom abi extra #[bs] = true := by
  simp only [buf1Dom, Bool.and_eq_true]
  refine ⟨?_, hex⟩
  simp only [nativeArenaDom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hwf, by simpa using hfit⟩

private theorem list_replicate_add (n m : Nat) (x : UInt8) :
    List.replicate (n + m) x = List.replicate n x ++ List.replicate m x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih]
    rfl

private theorem ba_append_rep_size (a : ByteArray) (n : Nat) :
    (a ++ ByteArray.mk (Array.replicate n 0)).size = a.size + n := by
  rw [ByteArray.size_append]
  change a.size + (Array.replicate n 0).size = a.size + n
  rw [Array.size_replicate]

private theorem list_range_add (k d : Nat) :
    List.range (k + d) = List.range k ++ (List.range d).map (k + ·) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append,
      List.map_singleton, List.append_assoc]

private theorem list_range_split {k n : Nat} (hk : k ≤ n) :
    List.range n = List.range k ++ (List.range (n - k)).map (k + ·) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  exact list_range_add k d

private theorem option_mapM_append {α β : Type} (f : α → Option β) :
    ∀ (xs ys : List α) {zs : List β},
      (xs ++ ys).mapM f = some zs →
      ∃ xs' ys', xs.mapM f = some xs' ∧ ys.mapM f = some ys' ∧ zs = xs' ++ ys' ∧
        xs'.length = xs.length := by
  intro xs
  induction xs with
  | nil =>
    intro ys zs h
    exact ⟨[], zs, rfl, h, rfl, rfl⟩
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

private theorem loadBytes_prefix {m : Mem 64} {a : BitVec 64} {k n : Nat} {bs : List UInt8}
    (hk : k ≤ n) (h : m.loadBytes a n = some bs) : m.loadBytes a k = some (bs.take k) := by
  rw [mem_loadBytes_def] at h ⊢
  rw [list_range_split hk, List.map_append] at h
  obtain ⟨xs', _, hxs', _, hzs, hlen⟩ := option_mapM_append id _ _ h
  have htake : bs.take k = xs' := by
    rw [hzs, List.take_left' (by simp [hlen])]
  rw [htake]
  exact hxs'

private theorem arena_in1_unpack {ins : NativeInputs} {inBufs : List (BitVec 64 × List UInt8)}
    {bs : List UInt8} (heq : ins = #[bs]) (hin : ArenaMatchesInputs inBufs ins)
    (hnw : ArenaNoWrap inBufs) :
    ∃ p0 : BitVec 64,
      inBufs = [(p0, bs)] ∧
      p0.toNat + bs.length < 2 ^ 64 ∧
      arenaMem inBufs = bytes p0 bs := by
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

private theorem arena_scr0_empty {scrBufs : List (BitVec 64 × List UInt8)}
    (hscr : ArenaMatchesScratch scrBufs #[]) :
    scrBufs = [] ∧ arenaMem scrBufs = Std.ExtHashMap.emp := by
  rcases hscr with ⟨hl, _⟩
  cases scrBufs with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ => simp at hl

private theorem arena_scr1_unpack {cap : Nat} {scrBufs : List (BitVec 64 × List UInt8)}
    (hscr : ArenaMatchesScratch scrBufs #[cap]) (hnw : ArenaNoWrap scrBufs) :
    ∃ (p : BitVec 64) (wb : List UInt8),
      scrBufs = [(p, wb)] ∧
      wb.length = cap ∧
      p.toNat + wb.length < 2 ^ 64 ∧
      arenaMem scrBufs = bytes p wb := by
  rcases hscr with ⟨hl, hg⟩
  cases scrBufs with
  | nil => simp at hl
  | cons a tl =>
    cases tl with
    | cons _ _ => simp at hl
    | nil =>
      rcases a with ⟨p, wb⟩
      have hwb : wb = List.replicate cap 0 := by simpa using hg 0 (by simp)
      refine ⟨p, wb, rfl, by simp [hwb], hnw (p, wb) (by simp), ?_⟩
      funext m
      simp [arenaMem, bytes, Std.ExtHashMap.sep_emp]

private theorem arena_scr2_unpack {c0 c1 : Nat} {scrBufs : List (BitVec 64 × List UInt8)}
    (hscr : ArenaMatchesScratch scrBufs #[c0, c1]) (hnw : ArenaNoWrap scrBufs) :
    ∃ (p0 p1 : BitVec 64) (w0 w1 : List UInt8),
      scrBufs = [(p0, w0), (p1, w1)] ∧
      w0.length = c0 ∧
      w1.length = c1 ∧
      p0.toNat + w0.length < 2 ^ 64 ∧
      p1.toNat + w1.length < 2 ^ 64 ∧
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
        refine ⟨p0, p1, w0, w1, rfl, by simp [hw0], by simp [hw1],
          hnw (p0, w0) (by simp), hnw (p1, w1) (by simp), ?_⟩
        rw [arenaMem, arenaMem, arenaMem, Std.ExtHashMap.sep_emp]
        rfl

private theorem lz4CompressAbi_wf (dstCap : Nat) :
    (lz4CompressAbi dstCap).wellFormed 1 = true := by
  dsimp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, lz4CompressAbi, NativeAbi.ofArgs]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.le_refl, and_true]
  rw [show #[dstCap, codecsWorkLz4Bytes].size = 2 from rfl]
  clear dstCap
  decide

private theorem lz4DecompressAbi_wf (dstCap : Nat) :
    (lz4DecompressAbi dstCap).wellFormed 1 = true := by
  dsimp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, lz4DecompressAbi, NativeAbi.ofArgs]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.le_refl, and_true]
  rw [show #[dstCap].size = 1 from rfl]
  clear dstCap
  decide

/-- `QbeCallSpec` for `crc32c_bytes(buf, len, work, work_len)` over `codecsUnit` (`≤ std3`). -/
theorem crc32c_callSpec :
    QbeCallSpec codecsUnit "crc32c_bytes" crc32cAbi crc32cDom Crc32cNativePost := by
  refine QbeCallSpec.ofIn (U := codecsUnit)
    ⟨⟨crc32c_bytes, by dsimp [codecsUnit, codecsModule, codecs_fns]; simp, rfl⟩,
      rfl, (fun ins hdom => (buf1Dom_spec hdom).1), ?_⟩
  intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  obtain ⟨_, bs, hins, _⟩ := buf1Dom_spec hdom
  obtain ⟨p0, rfl, hp0, haIn⟩ := arena_in1_unpack hins hin hnwi
  obtain ⟨pw, wb, rfl, hwb, hpw, haScr⟩ := arena_scr1_unpack hscr hnws
  rw [haIn, haScr] at hm
  dsimp only [codecsUnit, crc32cAbi, NativeAbi.ofArgs, nativeSig, nativeArgs, evalNativeArg]
  rw [show [(p0, bs)].getD 0 (0#64, []) = (p0, bs) from rfl,
    show [(pw, wb)].getD 0 (0#64, []) = (pw, wb) from rfl]
  dsimp only
  refine codecsEnv_has_crc32cBytes _ m _ _
    ⟨bs, wb, emp,
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact Nat.le_refl _),
      by omega,
      (by rw [hwb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact Nat.le_refl _),
      by omega, by framecalc using hm, fun wb' m' _ _ => ?_⟩
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show bs.length < 2 ^ 64 by omega),
    List.take_length]
  exact ⟨#[], ArenaReadsOuts.empty, bs, hins, rfl, rfl⟩

/-- `QbeCallSpec` for `utf8_validate_bytes(buf, len)` over `codecsUnit` (`≤ std3`). -/
theorem utf8_callSpec :
    QbeCallSpec codecsUnit "utf8_validate_bytes" utf8Abi utf8Dom Utf8NativePost := by
  refine QbeCallSpec.ofIn (U := codecsUnit)
    ⟨⟨utf8_validate_bytes, by dsimp [codecsUnit, codecsModule, codecs_fns]; simp, rfl⟩,
      rfl, (fun ins hdom => (buf1Dom_spec hdom).1), ?_⟩
  intro ins hdom inBufs scrBufs hin hscr hnwi _ m hm
  obtain ⟨_, bs, hins, _⟩ := buf1Dom_spec hdom
  obtain ⟨p0, rfl, hp0, haIn⟩ := arena_in1_unpack hins hin hnwi
  obtain ⟨rfl, haScr⟩ := arena_scr0_empty hscr
  rw [haIn, haScr, Std.ExtHashMap.sep_emp] at hm
  dsimp only [codecsUnit, utf8Abi, NativeAbi.ofArgs, nativeSig, nativeArgs, evalNativeArg]
  rw [show [(p0, bs)].getD 0 (0#64, []) = (p0, bs) from rfl]
  dsimp only
  refine codecsEnv_has_utf8Validate _ m _ _
    ⟨bs, emp,
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact Nat.le_refl _),
      by omega, by framecalc using hm, ?_⟩
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show bs.length < 2 ^ 64 by omega),
    List.take_length]
  exact ⟨#[], ArenaReadsOuts.empty, bs, hins, rfl, rfl⟩

/-- `QbeCallSpec` for `lz4_compress_block` at buffer capacity `dstCap` (`≤ std3`). -/
theorem lz4Compress_callSpec (dstCap : Nat := defaultLz4Cap) :
    QbeCallSpec codecsUnit "lz4_compress_block"
      (lz4CompressAbi dstCap) (lz4CompressDom dstCap) (Lz4CompressNativePost dstCap) := by
  refine QbeCallSpec.ofIn (U := codecsUnit)
    ⟨⟨lz4_compress_block, by dsimp [codecsUnit, codecsModule, codecs_fns]; simp, rfl⟩,
      NativeAbi.scratchWellFormed_of_wellFormed (lz4CompressAbi_wf dstCap),
      (fun ins hdom => (buf1Dom_spec hdom).1), ?_⟩
  intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  obtain ⟨_, src, hins, hex⟩ := buf1Dom_spec hdom
  simp only [decide_eq_true_eq] at hex
  rcases hex with ⟨hsrcMax, hcap⟩
  obtain ⟨p0, rfl, hp0, haIn⟩ := arena_in1_unpack hins hin hnwi
  obtain ⟨pd, pw, dst, wb, rfl, hdstLen, hwbLen, hpd, hpw, haScr⟩ := arena_scr2_unpack hscr hnws
  rw [haIn, haScr] at hm
  dsimp only [codecsUnit, lz4CompressAbi, NativeAbi.ofArgs, nativeSig, nativeArgs, evalNativeArg]
  rw [show [(p0, src)].getD 0 (0#64, []) = (p0, src) from rfl,
    show [(pd, dst), (pw, wb)].getD 0 (0#64, []) = (pd, dst) from rfl,
    show [(pd, dst), (pw, wb)].getD 1 (0#64, []) = (pw, wb) from rfl]
  dsimp only
  have hlenSrc : (BitVec.ofNat 64 src.length).toNat = src.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlenCap : (BitVec.ofNat 64 dst.length).toNat = dstCap := by
    rw [hdstLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlenWork : (BitVec.ofNat 64 wb.length).toNat = codecsWorkLz4Bytes := by
    rw [hwbLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine codecsEnv_has_lz4Compress _ m _ _
    ⟨src, dst, wb, emp,
      (by rw [hlenSrc]; exact hsrcMax), (by rw [hlenSrc]; exact Nat.le_refl _), (by omega),
      (by rw [hlenSrc, hlenCap]; exact hcap),
      (by rw [hlenCap, hdstLen]; exact Nat.le_refl _), (by omega),
      (by rw [hlenWork, hwbLen]; exact Nat.le_refl _), (by omega), by framecalc using hm,
      fun outLen dst' wb' m' hdst' hwb' houtLe henc hm' => ?_⟩
  have hdst'Len : dst'.length = dstCap := hdst'.trans hdstLen
  have hload : m'.loadBytes pd dst'.length = some dst' :=
    loadBytes_sep_At (by omega) (by framecalc using hm')
  rw [hdst'Len] at hload
  refine ⟨#[dst'], ArenaReadsOuts.singleton (j := 0) (len := dstCap) hload,
    src, dst', hins, rfl, hdst'Len, ?_, ?_⟩
  · simpa [hlenSrc] using houtLe
  · simpa [hlenSrc, List.take_length] using henc

/-- `QbeCallSpec` for `lz4_decompress_block` at output capacity `dstCap` (`≤ std3`). -/
theorem lz4Decompress_callSpec (dstCap : Nat := defaultLz4Cap) :
    QbeCallSpec codecsUnit "lz4_decompress_block"
      (lz4DecompressAbi dstCap) (lz4DecompressDom dstCap) (Lz4DecompressNativePost dstCap) := by
  refine QbeCallSpec.ofIn (U := codecsUnit)
    ⟨⟨lz4_decompress_block, by dsimp [codecsUnit, codecsModule, codecs_fns]; simp, rfl⟩,
      NativeAbi.scratchWellFormed_of_wellFormed (lz4DecompressAbi_wf dstCap),
      (fun ins hdom => (buf1Dom_spec hdom).1), ?_⟩
  intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  obtain ⟨harena, src, hins, _⟩ := buf1Dom_spec hdom
  obtain ⟨p0, rfl, hp0, haIn⟩ := arena_in1_unpack hins hin hnwi
  obtain ⟨pd, dst, rfl, hdstLen, hpd, haScr⟩ := arena_scr1_unpack hscr hnws
  have hsum : (ins.toList.map List.length).sum +
      (lz4DecompressAbi dstCap).scratch.toList.sum ≤ maxNativeArenaBytes := by
    have hx := NativeAbi.extra_of_guardDom harena
    simpa using hx
  have hcapMax : dstCap ≤ maxNativeArenaBytes := by
    simp only [hins, lz4DecompressAbi, NativeAbi.ofArgs] at hsum
    simp at hsum
    omega
  have hcapLt64 : dstCap < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hcapMax (by unfold maxNativeArenaBytes; decide)
  have hcapNeMax : BitVec.ofNat 64 dst.length ≠ 0xFFFFFFFFFFFFFFFF#64 := by
    intro heq
    have htn := congrArg BitVec.toNat heq
    rw [hdstLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcapLt64,
      show (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 64 - 1 from rfl] at htn
    unfold maxNativeArenaBytes at hcapMax
    omega
  have hlenSrc : (BitVec.ofNat 64 src.length).toNat = src.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlenCap : (BitVec.ofNat 64 dst.length).toNat = dstCap := by
    rw [hdstLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcapLt64]
  rw [haIn, haScr] at hm
  dsimp only [codecsUnit, lz4DecompressAbi, NativeAbi.ofArgs, nativeSig, nativeArgs, evalNativeArg]
  rw [show [(p0, src)].getD 0 (0#64, []) = (p0, src) from rfl,
    show [(pd, dst)].getD 0 (0#64, []) = (pd, dst) from rfl]
  dsimp only
  refine codecsEnv_has_lz4Decompress _ m _ _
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
  cases hdec : lz4Decode src with
  | none =>
    rw [hdec] at hpost
    dsimp only at hpost
    exact hpost
  | some out =>
    rw [hdec] at hpost
    dsimp only at hpost
    by_cases hfit : out.length ≤ dstCap
    · rw [ite_eq_left ⟨hfit, hcapNeMax⟩] at hpost
      dsimp only
      rw [ite_eq_left hfit]
      exact hpost
    · rw [ite_eq_right (fun h => hfit h.1)] at hpost
      dsimp only
      rw [ite_eq_right hfit]
      exact hpost

end

@[expose] public section

/-- Verified `NativeProc` for `crc32c_bytes`. -/
def crc32cProc : NativeProc where
  unit := codecsUnit
  fn := "crc32c_bytes"
  abi := crc32cAbi
  dom := crc32cDom
  post := Crc32cNativePost
  spec := crc32c_callSpec

/-- Verified `NativeProc` for `utf8_validate_bytes`. -/
def utf8Proc : NativeProc where
  unit := codecsUnit
  fn := "utf8_validate_bytes"
  abi := utf8Abi
  dom := utf8Dom
  post := Utf8NativePost
  spec := utf8_callSpec

/-- Verified `NativeProc` for `lz4_compress_block`. -/
def lz4CompressProc (dstCap : Nat := defaultLz4Cap) : NativeProc where
  unit := codecsUnit
  fn := "lz4_compress_block"
  abi := lz4CompressAbi dstCap
  dom := lz4CompressDom dstCap
  post := Lz4CompressNativePost dstCap
  spec := lz4Compress_callSpec dstCap

/-- Verified `NativeProc` for `lz4_decompress_block`. -/
def lz4DecompressProc (dstCap : Nat := defaultLz4Cap) : NativeProc where
  unit := codecsUnit
  fn := "lz4_decompress_block"
  abi := lz4DecompressAbi dstCap
  dom := lz4DecompressDom dstCap
  post := Lz4DecompressNativePost dstCap
  spec := lz4Decompress_callSpec dstCap

end

/-! ## 4. Arch-Parametric `Realization` Lifting & Dual-Arch Round-Trip Soundness -/

public section

/-- Bundle of verified x86-64 and AArch64 native realizations over `codecsUnit`. -/
structure DualArchCodecsCert (x64Sem arm64Sem : NativeSem) where
  x64Real : Realization x64Sem codecsUnit
  arm64Real : Realization arm64Sem codecsUnit
  hx64Crc : "crc32c_bytes" ∈ x64Real.exports
  hx64Lz4Comp : "lz4_compress_block" ∈ x64Real.exports
  hx64Lz4Decomp : "lz4_decompress_block" ∈ x64Real.exports
  hx64Utf8 : "utf8_validate_bytes" ∈ x64Real.exports
  harmCrc : "crc32c_bytes" ∈ arm64Real.exports
  harmLz4Comp : "lz4_compress_block" ∈ arm64Real.exports
  harmLz4Decomp : "lz4_decompress_block" ∈ arm64Real.exports
  harmUtf8 : "utf8_validate_bytes" ∈ arm64Real.exports

/-- Construct `DualArchCodecsCert` from two `Realization`s using kernel `exported` checks. -/
def DualArchCodecsCert.ofExported {x64Sem arm64Sem : NativeSem}
    (rX : Realization x64Sem codecsUnit) (rA : Realization arm64Sem codecsUnit)
    (hx1 : exported "crc32c_bytes" rX.exports = true)
    (hx2 : exported "lz4_compress_block" rX.exports = true)
    (hx3 : exported "lz4_decompress_block" rX.exports = true)
    (hx4 : exported "utf8_validate_bytes" rX.exports = true)
    (ha1 : exported "crc32c_bytes" rA.exports = true)
    (ha2 : exported "lz4_compress_block" rA.exports = true)
    (ha3 : exported "lz4_decompress_block" rA.exports = true)
    (ha4 : exported "utf8_validate_bytes" rA.exports = true) :
    DualArchCodecsCert x64Sem arm64Sem :=
  { x64Real := rX
    arm64Real := rA
    hx64Crc := mem_of_exported hx1
    hx64Lz4Comp := mem_of_exported hx2
    hx64Lz4Decomp := mem_of_exported hx3
    hx64Utf8 := mem_of_exported hx4
    harmCrc := mem_of_exported ha1
    harmLz4Comp := mem_of_exported ha2
    harmLz4Decomp := mem_of_exported ha3
    harmUtf8 := mem_of_exported ha4 }

theorem real_crc32c_spec {sem : NativeSem} (R : Realization sem codecsUnit)
    (hfn : "crc32c_bytes" ∈ R.exports) :
    R.image.Spec sem crc32cDom "crc32c_bytes" crc32cAbi Crc32cNativePost :=
  R.lift hfn crc32c_callSpec

theorem real_utf8_spec {sem : NativeSem} (R : Realization sem codecsUnit)
    (hfn : "utf8_validate_bytes" ∈ R.exports) :
    R.image.Spec sem utf8Dom "utf8_validate_bytes" utf8Abi Utf8NativePost :=
  R.lift hfn utf8_callSpec

theorem real_lz4Compress_spec {sem : NativeSem} (R : Realization sem codecsUnit)
    (hfn : "lz4_compress_block" ∈ R.exports) (dstCap : Nat := defaultLz4Cap) :
    R.image.Spec sem (lz4CompressDom dstCap) "lz4_compress_block"
      (lz4CompressAbi dstCap) (Lz4CompressNativePost dstCap) :=
  R.lift hfn (lz4Compress_callSpec dstCap)

theorem real_lz4Decompress_spec {sem : NativeSem} (R : Realization sem codecsUnit)
    (hfn : "lz4_decompress_block" ∈ R.exports) (dstCap : Nat := defaultLz4Cap) :
    R.image.Spec sem (lz4DecompressDom dstCap) "lz4_decompress_block"
      (lz4DecompressAbi dstCap) (Lz4DecompressNativePost dstCap) :=
  R.lift hfn (lz4Decompress_callSpec dstCap)

theorem DualArchCodecsCert.crc32c_cross_arch_eq {x64Sem arm64Sem : NativeSem}
    (C : DualArchCodecsCert x64Sem arm64Sem)
    {bs : List UInt8} (hlen : bs.length + codecsWorkCrcBytes ≤ maxNativeArenaBytes)
    {obsX obsA : NativeObs}
    (hrX : C.x64Real.image.Returns x64Sem "crc32c_bytes" crc32cAbi #[bs] obsX)
    (hrA : C.arm64Real.image.Returns arm64Sem "crc32c_bytes" crc32cAbi #[bs] obsA) :
    obsX = obsA ∧ obsX.rc = (crc32cSpec bs).setWidth 64 := by
  have hdom : crc32cProc.dom #[bs] = true := by
    dsimp only [crc32cProc, crc32cDom]
    refine buf1Dom_of (abi := crc32cAbi) (extra := fun _ => true) (by decide) ?_ rfl
    change bs.length + [codecsWorkCrcBytes].sum ≤ maxNativeArenaBytes
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
    exact hlen
  have hpX := NativeProc.post_of_returns
    (C.x64Real.returns (P := crc32cProc) (ins := #[bs]) C.hx64Crc hdom hrX)
  have hpA := NativeProc.post_of_returns
    (C.arm64Real.returns (P := crc32cProc) (ins := #[bs]) C.harmCrc hdom hrA)
  rcases hpX with ⟨bsX, h1, hrcX, hoX⟩
  rcases hpA with ⟨bsA, h2, hrcA, hoA⟩
  have hbsX : bs = bsX := by simpa using h1
  have hbsA : bs = bsA := by simpa using h2
  subst hbsX; subst hbsA
  cases obsX; cases obsA
  simp only at hrcX hoX hrcA hoA
  subst hrcX; subst hoX; subst hrcA; subst hoA
  exact ⟨rfl, rfl⟩

theorem DualArchCodecsCert.utf8_cross_arch_eq {x64Sem arm64Sem : NativeSem}
    (C : DualArchCodecsCert x64Sem arm64Sem)
    {bs : List UInt8} (hlen : bs.length ≤ maxNativeArenaBytes)
    {obsX obsA : NativeObs}
    (hrX : C.x64Real.image.Returns x64Sem "utf8_validate_bytes" utf8Abi #[bs] obsX)
    (hrA : C.arm64Real.image.Returns arm64Sem "utf8_validate_bytes" utf8Abi #[bs] obsA) :
    obsX = obsA ∧ obsX.rc = (if validUtf8 bs then 1#64 else 0#64) := by
  have hdom : utf8Proc.dom #[bs] = true :=
    buf1Dom_of (abi := utf8Abi) (extra := fun _ => true) rfl
      (by dsimp [utf8Abi, NativeAbi.ofArgs]; simpa using hlen) rfl
  have hpX := NativeProc.post_of_returns
    (C.x64Real.returns (P := utf8Proc) (ins := #[bs]) C.hx64Utf8 hdom hrX)
  have hpA := NativeProc.post_of_returns
    (C.arm64Real.returns (P := utf8Proc) (ins := #[bs]) C.harmUtf8 hdom hrA)
  rcases hpX with ⟨bsX, h1, hrcX, hoX⟩
  rcases hpA with ⟨bsA, h2, hrcA, hoA⟩
  have hbsX : bs = bsX := by simpa using h1
  have hbsA : bs = bsA := by simpa using h2
  subst hbsX; subst hbsA
  cases obsX; cases obsA
  simp only at hrcX hoX hrcA hoA
  subst hrcX; subst hoX; subst hrcA; subst hoA
  exact ⟨rfl, rfl⟩

/-- End-to-end native LZ4 compress-then-decompress round-trip across ANY two realized machines
    (`semC`, `semD`), including cross-ISA compression on x86-64 -> decompression on AArch64. -/
theorem lz4_roundtrip_real {semC semD : NativeSem}
    (RC : Realization semC codecsUnit) (RD : Realization semD codecsUnit)
    (hfc : "lz4_compress_block" ∈ RC.exports) (hfd : "lz4_decompress_block" ∈ RD.exports)
    {compCap recCap : Nat} {src : List UInt8}
    (hmax : src.length ≤ 0x7E000000)
    (hcc : lz4MaxCompressedSize src.length ≤ compCap)
    (hrc : src.length ≤ recCap)
    (hfitC : src.length + (compCap + codecsWorkLz4Bytes) ≤ maxNativeArenaBytes)
    (hfitD : compCap + recCap ≤ maxNativeArenaBytes)
    {obsC : NativeObs}
    (hretC : RC.image.Returns semC "lz4_compress_block" (lz4CompressAbi compCap) #[src] obsC) :
    let comp := obsC.outs[0]!.take obsC.rc.toNat
    lz4Decode comp = some src ∧
    ∃ obsD : NativeObs,
      RD.image.Returns semD "lz4_decompress_block" (lz4DecompressAbi recCap) #[comp] obsD ∧
      obsD.rc = BitVec.ofNat 64 src.length ∧
      obsD.outs.size = 1 ∧
      obsD.outs[0]!.take src.length = src := by
  have hdomC : (lz4CompressProc compCap).dom #[src] = true := by
    dsimp only [lz4CompressProc, lz4CompressDom]
    exact buf1Dom_of (abi := lz4CompressAbi compCap)
      (extra := fun src =>
        decide (src.length ≤ 0x7E000000 ∧ lz4MaxCompressedSize src.length ≤ compCap))
      (lz4CompressAbi_wf compCap)
      (by change src.length + [compCap, codecsWorkLz4Bytes].sum ≤ maxNativeArenaBytes
          simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
          exact hfitC)
      (decide_eq_true ⟨hmax, hcc⟩)
  have hpC := NativeProc.post_of_returns
    (RC.returns (P := lz4CompressProc compCap) (ins := #[src]) hfc hdomC hretC)
  rcases hpC with ⟨src', dstC, heqIn, heqOut, hdstC, hleC, henc⟩
  have heqS : src = src' := by
    have h0 := congrArg (fun a : NativeInputs => a[0]?) heqIn
    simpa using h0
  subst heqS
  have hcompEq : obsC.outs[0]!.take obsC.rc.toNat = dstC.take obsC.rc.toNat := by
    simp [heqOut]
  rw [hcompEq]
  have hdec : lz4Decode (dstC.take obsC.rc.toNat) = some src := lz4Decode_of_encodes henc
  refine ⟨hdec, ?_⟩
  have hcompLen : (dstC.take obsC.rc.toNat).length ≤ compCap := by
    rw [List.length_take]; omega
  have hdomD : (lz4DecompressProc recCap).dom #[dstC.take obsC.rc.toNat] = true := by
    dsimp only [lz4DecompressProc, lz4DecompressDom]
    refine buf1Dom_of (abi := lz4DecompressAbi recCap) (extra := fun _ => true)
      (lz4DecompressAbi_wf recCap) ?_ rfl
    change (dstC.take obsC.rc.toNat).length + [recCap].sum ≤ maxNativeArenaBytes
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
    omega
  obtain ⟨obsD, hretD, _, hpD⟩ :=
    RD.exists_returns (P := lz4DecompressProc recCap) hfd hdomD
  rcases hpD with ⟨srcD, dstD, heqInD, heqOutD, _, hpostD⟩
  have h0D : dstC.take obsC.rc.toNat = srcD := by
    have h0 := congrArg (fun a : NativeInputs => a[0]?) heqInD
    simpa using h0
  rw [← h0D, hdec] at hpostD
  dsimp only at hpostD
  rw [ite_eq_left hrc] at hpostD
  exact ⟨obsD, hretD, hpostD.1, by simp [heqOutD], by simpa [heqOutD] using hpostD.2⟩

end

/-! ## 5. Single-Compile Fused `Pack64` FastInterp Verification (`≤ std3`) -/

@[expose] public section

/-- Single-compile fused `VerifiedMod` covering all 10 functions in `codecsModule`. -/
def codecsVerifiedMod {P : Prog} (hc : FastInterp.compile codecsModule = .ok P) : VerifiedMod :=
  (VerifiedMod.ofCompile hc).fuse

/-- Single shared `Pack64` bytecode bundle for `codecsVerifiedMod`. -/
def codecsPackedProg {P : Prog} (hc : FastInterp.compile codecsModule = .ok P) : PackedProg :=
  (codecsVerifiedMod hc).pack64

private theorem bv64_eq_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- Base-0 `SpecAt` contract for `crc32c_bytes` (`bs ++ replicate 8192 0` at `0#64`). -/
def Crc32cFiPre : Tup Val [i64, i64, i64, i64] → List UInt8 → Prop
  | (pBuf, len, pWork, wLen, ()), mem =>
    ∃ bs : List UInt8,
      mem = bs ++ List.replicate codecsWorkCrcBytes 0 ∧
      pBuf = 0#64 ∧
      len = BitVec.ofNat 64 bs.length ∧
      pWork = BitVec.ofNat 64 bs.length ∧
      wLen = BitVec.ofNat 64 codecsWorkCrcBytes ∧
      bs.length + codecsWorkCrcBytes < 2 ^ 64

/-- Base-0 `SpecAt` postcondition for `crc32c_bytes`. -/
def Crc32cFiPost : Tup Val [i64, i64, i64, i64] → List UInt8 → BitVec 64 → Mem 64 → Prop
  | (_, _, _, _, ()), mem, rc, _ =>
    ∀ bs : List UInt8,
      mem = bs ++ List.replicate codecsWorkCrcBytes 0 →
      bs.length + codecsWorkCrcBytes < 2 ^ 64 →
      rc = (crc32cSpec bs).setWidth 64

/-- Base-0 `SpecAt` precondition for `utf8_validate_bytes` (`bs` at `0#64`). -/
def Utf8FiPre : Tup Val [i64, i64] → List UInt8 → Prop
  | (pBuf, len, ()), bs => pBuf = 0#64 ∧ len = BitVec.ofNat 64 bs.length ∧ bs.length < 2 ^ 64

/-- Base-0 `SpecAt` postcondition for `utf8_validate_bytes`. -/
def Utf8FiPost : Tup Val [i64, i64] → List UInt8 → BitVec 64 → Mem 64 → Prop
  | (_, _, ()), bs, rc, _ => bs.length < 2 ^ 64 → rc = (if validUtf8 bs then 1#64 else 0#64)

/-- Base-0 `SpecAt` precondition for `lz4_compress_block` (`src ++ dst ++ work` at `0#64`). -/
def Lz4CompFiPre (dstCap : Nat) : Tup Val [i64, i64, i64, i64, i64, i64] → List UInt8 → Prop
  | (pSrc, lSrc, pDst, cDst, pWork, lWork, ()), mem =>
    ∃ src : List UInt8,
      mem = src ++ List.replicate (dstCap + codecsWorkLz4Bytes) 0 ∧
      pSrc = 0#64 ∧
      lSrc = BitVec.ofNat 64 src.length ∧
      pDst = BitVec.ofNat 64 src.length ∧
      cDst = BitVec.ofNat 64 dstCap ∧
      pWork = BitVec.ofNat 64 (src.length + dstCap) ∧
      lWork = BitVec.ofNat 64 codecsWorkLz4Bytes ∧
      src.length ≤ 0x7E000000 ∧
      lz4MaxCompressedSize src.length ≤ dstCap ∧
      src.length + dstCap + codecsWorkLz4Bytes < 2 ^ 64

/-- Base-0 `SpecAt` postcondition for `lz4_compress_block`. -/
def Lz4CompFiPost (dstCap : Nat) :
    Tup Val [i64, i64, i64, i64, i64, i64] → List UInt8 → BitVec 64 → Mem 64 → Prop
  | (_, _, _, _, _, _, ()), mem, rc, m' =>
    ∀ src : List UInt8,
      mem = src ++ List.replicate (dstCap + codecsWorkLz4Bytes) 0 →
      src.length ≤ 0x7E000000 →
      lz4MaxCompressedSize src.length ≤ dstCap →
      src.length + dstCap + codecsWorkLz4Bytes < 2 ^ 64 →
      rc.toNat ≤ lz4MaxCompressedSize src.length ∧
      ∃ dst' : List UInt8,
        dst'.length = dstCap ∧
        m'.loadBytes (BitVec.ofNat 64 src.length) dstCap = some dst' ∧
        Lz4Encodes [] src (dst'.take rc.toNat)

/-- Base-0 `SpecAt` precondition for `lz4_decompress_block` (`src ++ dst` at `0#64`). -/
def Lz4DecFiPre (dstCap : Nat) : Tup Val [i64, i64, i64, i64] → List UInt8 → Prop
  | (pSrc, lSrc, pDst, cDst, ()), mem =>
    ∃ src : List UInt8,
      mem = src ++ List.replicate dstCap 0 ∧
      pSrc = 0#64 ∧
      lSrc = BitVec.ofNat 64 src.length ∧
      pDst = BitVec.ofNat 64 src.length ∧
      cDst = BitVec.ofNat 64 dstCap ∧
      src.length + dstCap < 2 ^ 64 ∧
      dstCap < 2 ^ 64 - 1

/-- Base-0 `SpecAt` postcondition for `lz4_decompress_block`. -/
def Lz4DecFiPost (dstCap : Nat) :
    Tup Val [i64, i64, i64, i64] → List UInt8 → BitVec 64 → Mem 64 → Prop
  | (_, _, _, _, ()), mem, rc, m' =>
    ∀ src : List UInt8,
      mem = src ++ List.replicate dstCap 0 →
      src.length + dstCap < 2 ^ 64 →
      dstCap < 2 ^ 64 - 1 →
      match lz4Decode src with
      | some out =>
        if out.length ≤ dstCap then
          rc = BitVec.ofNat 64 out.length ∧
          m'.loadBytes (BitVec.ofNat 64 src.length) out.length = some out
        else
          rc = 0xFFFFFFFFFFFFFFFF#64
      | none => rc = 0xFFFFFFFFFFFFFFFF#64

end

public section

private theorem sep_at0_append2 (a b : List UInt8) (hle : a.length + b.length ≤ 2 ^ 64) :
    (bytes 0#64 a ⋆ bytes (BitVec.ofNat 64 a.length) b) ((a ++ b).At 0#64) := by
  have hsep := Mem.At_append_sep a b 0#64 hle
  rw [BitVec.zero_add] at hsep
  change (Eq (a.At 0#64) ⋆ Eq (b.At (BitVec.ofNat 64 a.length))) ((a ++ b).At 0#64)
  rw [← hsep]

private theorem sep_at0_append3 (a b c : List UInt8)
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

theorem crc32c_specAt :
    SpecAt [i64, i64, i64, i64] codecsEnv codecsModule crc32c_bytes Crc32cFiPre Crc32cFiPost := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  rintro ⟨pBuf, len, pWork, wLen, ⟨⟩⟩ mem ⟨bs, rfl, rfl, rfl, rfl, rfl, hfit⟩ _
  have hm := sep_at0_append2 bs (List.replicate codecsWorkCrcBytes 0) (by simp; omega)
  refine wp_ofModule_of_env (by dsimp [codecsModule, codecs_fns]; simp)
    (codecsEnv_has_crc32cBytes _ _ _ _
      ⟨bs, List.replicate codecsWorkCrcBytes 0, emp,
        (by rw [bv64_eq_ofNat_lt (by omega)]; exact Nat.le_refl _), (by omega),
        (by rw [bv64_eq_ofNat_lt (by unfold codecsWorkCrcBytes; decide)]; simp),
        (by simp; omega), by framecalc using hm, fun wb' m' _ _ => ?_⟩)
  intro bs' hmEq hfit'
  have hlenEq : bs.length = bs'.length := by
    have := congrArg List.length hmEq
    simp only [List.length_append, List.length_replicate] at this
    omega
  obtain ⟨rfl, _⟩ := List.append_inj hmEq hlenEq
  rw [bv64_eq_ofNat_lt (by omega), List.take_length]

theorem utf8_specAt :
    SpecAt [i64, i64] codecsEnv codecsModule utf8_validate_bytes Utf8FiPre Utf8FiPost := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  rintro ⟨pBuf, len, ⟨⟩⟩ bs ⟨rfl, rfl, hfit⟩ _
  refine wp_ofModule_of_env (by dsimp [codecsModule, codecs_fns]; simp)
    (codecsEnv_has_utf8Validate _ _ _ _
      ⟨bs, emp, (by rw [bv64_eq_ofNat_lt hfit]; exact Nat.le_refl _), (by omega),
        by change (Eq (bs.At 0#64) ⋆ emp) (bs.At 0#64); simp [Std.ExtHashMap.sep_emp], ?_⟩)
  intro _
  rw [bv64_eq_ofNat_lt hfit, List.take_length]

theorem lz4Compress_specAt (dstCap : Nat) :
    SpecAt [i64, i64, i64, i64, i64, i64] codecsEnv codecsModule lz4_compress_block
      (Lz4CompFiPre dstCap) (Lz4CompFiPost dstCap) := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  rintro ⟨pSrc, lSrc, pDst, cDst, pWork, lWork, ⟨⟩⟩ mem
    ⟨src, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmax, hcap, hfit⟩ _
  have hm := sep_at0_append3 src (List.replicate dstCap 0)
    (List.replicate codecsWorkLz4Bytes 0) (by simp; omega)
  have heqRep : List.replicate (dstCap + codecsWorkLz4Bytes) (0 : UInt8) =
      List.replicate dstCap 0 ++ List.replicate codecsWorkLz4Bytes 0 :=
    list_replicate_add dstCap codecsWorkLz4Bytes 0
  rw [heqRep, ← List.append_assoc]
  simp only [List.length_replicate] at hm
  have h1 := bv64_eq_ofNat_lt (show src.length < 2 ^ 64 by omega)
  have h2 := bv64_eq_ofNat_lt (show dstCap < 2 ^ 64 by omega)
  have h3 := bv64_eq_ofNat_lt
    (show codecsWorkLz4Bytes < 2 ^ 64 by unfold codecsWorkLz4Bytes; decide)
  refine wp_ofModule_of_env (by dsimp [codecsModule, codecs_fns]; simp)
    (codecsEnv_has_lz4Compress _ _ _ _
      ⟨src, List.replicate dstCap 0, List.replicate codecsWorkLz4Bytes 0, emp,
        (by rw [h1]; exact hmax), (by rw [h1]; exact Nat.le_refl _), (by omega),
        (by rw [h1, h2]; exact hcap), (by rw [h2]; simp), (by simp; omega),
        (by rw [h3]; simp), (by simp; omega), by framecalc using hm,
        fun outLen dst' wb' m' hdst' hwb' houtLe henc hm' => ?_⟩)
  intro src' hmEq hmax' hcap' hfit'
  have hlenEq : src.length = src'.length := by
    have := congrArg List.length hmEq
    simp only [List.length_append, List.length_replicate] at this
    omega
  rw [List.append_assoc, ← list_replicate_add] at hmEq
  obtain ⟨rfl, _⟩ := List.append_inj hmEq hlenEq
  have hdstLen : dst'.length = dstCap := by simpa using hdst'
  have hload : m'.loadBytes (BitVec.ofNat 64 src.length) dstCap = some dst' := by
    rw [← hdstLen]
    exact loadBytes_sep_At (by omega) (by framecalc using hm')
  exact ⟨by simpa [h1] using houtLe, dst', hdstLen, hload,
    by simpa [h1, List.take_length] using henc⟩

theorem lz4Decompress_specAt (dstCap : Nat) :
    SpecAt [i64, i64, i64, i64] codecsEnv codecsModule lz4_decompress_block
      (Lz4DecFiPre dstCap) (Lz4DecFiPost dstCap) := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  rintro ⟨pSrc, lSrc, pDst, cDst, ⟨⟩⟩ mem
    ⟨src, rfl, rfl, rfl, rfl, rfl, hfit, hcapNe⟩ _
  have hm := sep_at0_append2 src (List.replicate dstCap 0) (by simp; omega)
  have h1 := bv64_eq_ofNat_lt (show src.length < 2 ^ 64 by omega)
  have h2 := bv64_eq_ofNat_lt (show dstCap < 2 ^ 64 by omega)
  have hne : BitVec.ofNat 64 dstCap ≠ 0xFFFFFFFFFFFFFFFF#64 := by
    intro heq
    have ht := congrArg BitVec.toNat heq
    rw [h2, show (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 64 - 1 from rfl] at ht
    omega
  refine wp_ofModule_of_env (by dsimp [codecsModule, codecs_fns]; simp)
    (codecsEnv_has_lz4Decompress _ _ _ _
      ⟨src, List.replicate dstCap 0, emp, (by rw [h1]; exact Nat.le_refl _), (by omega),
        (by rw [h2]; simp), (by simp; omega), by framecalc using hm,
        fun rc dst' m' hdst' hpost hm' => ?_⟩)
  intro src' hmEq hfit' hcapNe'
  have hlenEq : src.length = src'.length := by
    have := congrArg List.length hmEq
    simp only [List.length_append, List.length_replicate] at this
    omega
  obtain ⟨rfl, _⟩ := List.append_inj hmEq hlenEq
  have hdstLen : dst'.length = dstCap := by simpa using hdst'
  have hload : m'.loadBytes (BitVec.ofNat 64 src.length) dst'.length = some dst' :=
    loadBytes_sep_At (by omega) (by framecalc using hm')
  rw [h1, List.take_length, h2] at hpost
  cases hdec : lz4Decode src with
  | none =>
    rw [hdec] at hpost
    dsimp only at hpost
    exact hpost
  | some out =>
    rw [hdec] at hpost
    dsimp only at hpost
    by_cases hfitOut : out.length ≤ dstCap
    · rw [ite_eq_left ⟨hfitOut, hne⟩] at hpost
      dsimp only
      rw [ite_eq_left hfitOut]
      rcases hpost with ⟨rfl, htake⟩
      refine ⟨rfl, ?_⟩
      have hp := loadBytes_prefix hfitOut (hdstLen ▸ hload)
      rw [htake] at hp
      exact hp
    · rw [ite_eq_right (fun h => hfitOut h.1)] at hpost
      dsimp only
      rw [ite_eq_right hfitOut]
      exact hpost

end

@[expose] public section

/-- Extract verified `Pack64` entrypoint for `crc32c_bytes`. -/
def crc32cFiVerified {P : Prog} (hc : FastInterp.compile codecsModule = .ok P) :
    Verified [i64, i64, i64, i64] :=
  (codecsVerifiedMod hc).entry codecsModule_ok rfl
    (by dsimp [codecsVerifiedMod, VerifiedMod.fuse, VerifiedMod.fuseWith, VerifiedMod.ofCompile,
      codecsModule, codecs_fns]; simp)
    crc32c_specAt

/-- Extract verified `Pack64` entrypoint for `utf8_validate_bytes`. -/
def utf8FiVerified {P : Prog} (hc : FastInterp.compile codecsModule = .ok P) :
    Verified [i64, i64] :=
  (codecsVerifiedMod hc).entry codecsModule_ok rfl
    (by dsimp [codecsVerifiedMod, VerifiedMod.fuse, VerifiedMod.fuseWith, VerifiedMod.ofCompile,
      codecsModule, codecs_fns]; simp)
    utf8_specAt

/-- Extract verified `Pack64` entrypoint for `lz4_compress_block`. -/
def lz4CompressFiVerified {P : Prog} (hc : FastInterp.compile codecsModule = .ok P)
    (dstCap : Nat := defaultLz4Cap) : Verified [i64, i64, i64, i64, i64, i64] :=
  (codecsVerifiedMod hc).entry codecsModule_ok rfl
    (by dsimp [codecsVerifiedMod, VerifiedMod.fuse, VerifiedMod.fuseWith, VerifiedMod.ofCompile,
      codecsModule, codecs_fns]; simp)
    (lz4Compress_specAt dstCap)

/-- Extract verified `Pack64` entrypoint for `lz4_decompress_block`. -/
def lz4DecompressFiVerified {P : Prog} (hc : FastInterp.compile codecsModule = .ok P)
    (dstCap : Nat := defaultLz4Cap) : Verified [i64, i64, i64, i64] :=
  (codecsVerifiedMod hc).entry codecsModule_ok rfl
    (by dsimp [codecsVerifiedMod, VerifiedMod.fuse, VerifiedMod.fuseWith, VerifiedMod.ofCompile,
      codecsModule, codecs_fns]; simp)
    (lz4Decompress_specAt dstCap)

/-- Fuel-free `Pack64` CRC32C execution over `bs : ByteArray`. -/
def crc32cFiRun {P : Prog} (hc : FastInterp.compile codecsModule = .ok P)
    (pp : PackedProg := codecsPackedProg hc)
    (bs : ByteArray) (hFit : bs.size + codecsWorkCrcBytes < USize.size) : UInt64 :=
  let mem0 : ByteArray := bs ++ ByteArray.mk (Array.replicate codecsWorkCrcBytes 0)
  runVerifiedPackedRc (crc32cFiVerified hc) pp
    (0#64, BitVec.ofNat 64 bs.size, BitVec.ofNat 64 bs.size,
      BitVec.ofNat 64 codecsWorkCrcBytes, ())
    mem0
    ⟨bs.data.toList, by simp [mem0, ByteArray.data_append, Array.toList_replicate],
      rfl, rfl, rfl, rfl, Nat.lt_of_lt_of_le hFit USize.size_le⟩
    (by rw [ba_append_rep_size]; exact hFit)

/-- Fuel-free `Pack64` UTF-8 validation execution over `bs : ByteArray`. -/
def utf8FiRun {P : Prog} (hc : FastInterp.compile codecsModule = .ok P)
    (pp : PackedProg := codecsPackedProg hc)
    (bs : ByteArray) (hFit : bs.size < USize.size) : UInt64 :=
  runVerifiedPackedRc (utf8FiVerified hc) pp
    (0#64, BitVec.ofNat 64 bs.size, ())
    bs
    ⟨rfl, rfl, Nat.lt_of_lt_of_le hFit USize.size_le⟩
    hFit

/-- Fuel-free `Pack64` LZ4 compression execution returning `(compressedLen, compressedSlice)`. -/
def lz4CompressFiRun {P : Prog} (hc : FastInterp.compile codecsModule = .ok P)
    (pp : PackedProg := codecsPackedProg hc)
    (dstCap : Nat := defaultLz4Cap) (src : ByteArray)
    (hMax : src.size ≤ 0x7E000000) (hCap : lz4MaxCompressedSize src.size ≤ dstCap)
    (hFit : src.size + dstCap + codecsWorkLz4Bytes < USize.size) : UInt64 × ByteArray :=
  let mem0 : ByteArray := src ++ ByteArray.mk (Array.replicate (dstCap + codecsWorkLz4Bytes) 0)
  runVerifiedPackedWith (lz4CompressFiVerified hc dstCap) pp
    (0#64, BitVec.ofNat 64 src.size, BitVec.ofNat 64 src.size, BitVec.ofNat 64 dstCap,
      BitVec.ofNat 64 (src.size + dstCap), BitVec.ofNat 64 codecsWorkLz4Bytes, ())
    mem0
    ⟨src.data.toList, by simp [mem0, ByteArray.data_append, Array.toList_replicate],
      rfl, rfl, rfl, rfl, rfl, rfl, hMax, hCap, Nat.lt_of_lt_of_le hFit USize.size_le⟩
    (by rw [ba_append_rep_size]; omega)
    fun rc mem' => (rc, mem'.extract src.size (src.size + rc.toNat))

/-- Fuel-free `Pack64` LZ4 decompression returning `some dst` or `none` on reject (`-1`). -/
def lz4DecompressFiRun {P : Prog} (hc : FastInterp.compile codecsModule = .ok P)
    (pp : PackedProg := codecsPackedProg hc)
    (dstCap : Nat := defaultLz4Cap) (src : ByteArray)
    (hFit : src.size + dstCap < USize.size) (hCapNe : dstCap < 2 ^ 64 - 1) :
    Option ByteArray :=
  let mem0 : ByteArray := src ++ ByteArray.mk (Array.replicate dstCap 0)
  runVerifiedPackedWith (lz4DecompressFiVerified hc dstCap) pp
    (0#64, BitVec.ofNat 64 src.size, BitVec.ofNat 64 src.size, BitVec.ofNat 64 dstCap, ())
    mem0
    ⟨src.data.toList, by simp [mem0, ByteArray.data_append, Array.toList_replicate],
      rfl, rfl, rfl, rfl, Nat.lt_of_lt_of_le hFit USize.size_le, hCapNe⟩
    (by rw [ba_append_rep_size]; exact hFit)
    fun rc mem' =>
      if rc == 0xFFFFFFFFFFFFFFFF then none
      else some (mem'.extract src.size (src.size + rc.toNat))

end

public section

private theorem extract_of_loadBytes {mem' : ByteArray} {m' : Mem 64}
    {off k : Nat} {out : List UInt8}
    (href : MemRefines mem' m') (hsz : mem'.size < USize.size)
    (hfit : off + k ≤ mem'.size)
    (hload : m'.loadBytes (BitVec.ofNat 64 off) k = some out) :
    mem'.extract off (off + k) = ⟨out.toArray⟩ := by
  have husize : USize.size ≤ 2 ^ 64 := USize.size_le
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
    rw [bv64_eq_ofNat_lt (by omega)] at hmb
    have hlist : (mem'.extract off (off + k)).data.toList = out := by
      rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
        show off + k - off = k by omega, ← baSlice_eq_drop_take mem' off k hfit]
      exact hmb.2
    apply ByteArray.ext
    exact Array.toList_inj.mp hlist

/-- Exact `Pack64` FastInterp correctness for `crc32c_bytes` (`≤ std3`). -/
theorem crc32cFiRun_eq {P : Prog} (hc : FastInterp.compile codecsModule = .ok P)
    (pp : PackedProg := codecsPackedProg hc)
    (bs : ByteArray) (hFit : bs.size + codecsWorkCrcBytes < USize.size) :
    (crc32cFiRun hc pp bs hFit).toBitVec = (crc32cSpec bs.data.toList).setWidth 64 := by
  dsimp only [crc32cFiRun]
  obtain ⟨_, _, _, _, hpost⟩ := runVerifiedPackedRc_post (crc32cFiVerified hc) pp _ _ _ _
  exact hpost bs.data.toList
    (by simp [ByteArray.data_append, Array.toList_replicate])
    (Nat.lt_of_lt_of_le hFit USize.size_le)

/-- Exact `Pack64` FastInterp correctness for `utf8_validate_bytes` (`≤ std3`). -/
theorem utf8FiRun_eq {P : Prog} (hc : FastInterp.compile codecsModule = .ok P)
    (pp : PackedProg := codecsPackedProg hc)
    (bs : ByteArray) (hFit : bs.size < USize.size) :
    (utf8FiRun hc pp bs hFit).toBitVec = (if validUtf8 bs.data.toList then 1#64 else 0#64) := by
  dsimp only [utf8FiRun]
  obtain ⟨_, _, _, _, hpost⟩ := runVerifiedPackedRc_post (utf8FiVerified hc) pp _ _ _ _
  exact hpost (Nat.lt_of_lt_of_le hFit USize.size_le)

/-- Exact `Pack64` FastInterp soundness for `lz4_compress_block` (`≤ std3`). -/
theorem lz4CompressFiRun_sound {P : Prog} (hc : FastInterp.compile codecsModule = .ok P)
    (pp : PackedProg := codecsPackedProg hc)
    (dstCap : Nat := defaultLz4Cap) (src : ByteArray)
    (hMax : src.size ≤ 0x7E000000) (hCap : lz4MaxCompressedSize src.size ≤ dstCap)
    (hFit : src.size + dstCap + codecsWorkLz4Bytes < USize.size) :
    let res := lz4CompressFiRun hc pp dstCap src hMax hCap hFit
    res.1.toNat ≤ lz4MaxCompressedSize src.size ∧
    res.2.size = res.1.toNat ∧
    Lz4Encodes [] src.data.toList res.2.data.toList ∧
    lz4Decode res.2.data.toList = some src.data.toList := by
  dsimp only [lz4CompressFiRun]
  let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
    (0#64, BitVec.ofNat 64 src.size, BitVec.ofNat 64 src.size, BitVec.ofNat 64 dstCap,
      BitVec.ofNat 64 (src.size + dstCap), BitVec.ofNat 64 codecsWorkLz4Bytes, ())
  let mem0 : ByteArray := src ++ ByteArray.mk (Array.replicate (dstCap + codecsWorkLz4Bytes) 0)
  have hPre : (lz4CompressFiVerified hc dstCap).Pre args mem0.data.toList :=
    ⟨src.data.toList, by simp [mem0, ByteArray.data_append, Array.toList_replicate],
      rfl, rfl, rfl, rfl, rfl, rfl, hMax, hCap, Nat.lt_of_lt_of_le hFit USize.size_le⟩
  have hMemSz : mem0.size < USize.size := by rw [ba_append_rep_size]; omega
  obtain ⟨rc, mem', m', heq, hsz, href, hpost⟩ :=
    runVerifiedPackedWith_sound (lz4CompressFiVerified hc dstCap) pp args mem0 hPre hMemSz
      (fun rc mem' => (rc, mem'.extract src.size (src.size + rc.toNat)))
  erw [heq]
  have hmemSize : mem'.size = src.size + (dstCap + codecsWorkLz4Bytes) := by
    rw [hsz, ba_append_rep_size]
  have hsp := hpost src.data.toList
    (by simp [mem0, ByteArray.data_append, Array.toList_replicate]) hMax hCap
    (Nat.lt_of_lt_of_le hFit USize.size_le)
  rcases hsp with ⟨hle, dst', hdstLen, hload, henc⟩
  have hrcNat : rc.toBitVec.toNat = rc.toNat := rfl
  rw [hrcNat] at hle henc
  have hfitDst : src.size + dstCap ≤ mem'.size := by rw [hmemSize]; omega
  have hfitOut : rc.toNat ≤ dstCap := Nat.le_trans hle hCap
  have htake : m'.loadBytes (BitVec.ofNat 64 src.size) rc.toNat = some (dst'.take rc.toNat) :=
    loadBytes_prefix hfitOut hload
  have hex : mem'.extract src.size (src.size + rc.toNat) = ⟨(dst'.take rc.toNat).toArray⟩ :=
    extract_of_loadBytes href (by rw [hmemSize]; exact Nat.lt_of_le_of_lt (by omega) hFit)
      (by omega) htake
  rw [hex]
  refine ⟨hle, ?_, henc, lz4Decode_of_encodes henc⟩
  change (dst'.take rc.toNat).length = rc.toNat
  simp [hdstLen, Nat.min_eq_left hfitOut]

/-- Exact `Pack64` FastInterp correctness for `lz4_decompress_block` (`≤ std3`). -/
theorem lz4DecompressFiRun_eq {P : Prog} (hc : FastInterp.compile codecsModule = .ok P)
    (pp : PackedProg := codecsPackedProg hc)
    (dstCap : Nat := defaultLz4Cap) (src : ByteArray)
    (hFit : src.size + dstCap < USize.size) (hCapNe : dstCap < 2 ^ 64 - 1) :
    lz4DecompressFiRun hc pp dstCap src hFit hCapNe =
      match lz4Decode src.data.toList with
      | some out => if out.length ≤ dstCap then some ⟨out.toArray⟩ else none
      | none => none := by
  dsimp only [lz4DecompressFiRun]
  let args : Tup Val [i64, i64, i64, i64] :=
    (0#64, BitVec.ofNat 64 src.size, BitVec.ofNat 64 src.size, BitVec.ofNat 64 dstCap, ())
  let mem0 : ByteArray := src ++ ByteArray.mk (Array.replicate dstCap 0)
  have hPre : (lz4DecompressFiVerified hc dstCap).Pre args mem0.data.toList :=
    ⟨src.data.toList, by simp [mem0, ByteArray.data_append, Array.toList_replicate],
      rfl, rfl, rfl, rfl, Nat.lt_of_lt_of_le hFit USize.size_le, hCapNe⟩
  have hMemSz : mem0.size < USize.size := by rw [ba_append_rep_size]; exact hFit
  obtain ⟨rc, mem', m', heq, hsz, href, hpost⟩ :=
    runVerifiedPackedWith_sound (lz4DecompressFiVerified hc dstCap) pp args mem0 hPre hMemSz
      (fun rc mem' =>
        if rc == 0xFFFFFFFFFFFFFFFF then none
        else some (mem'.extract src.size (src.size + rc.toNat)))
  erw [heq]
  have hmemSize : mem'.size = src.size + dstCap := by rw [hsz, ba_append_rep_size]
  have hsp := hpost src.data.toList
    (by simp [mem0, ByteArray.data_append, Array.toList_replicate])
    (Nat.lt_of_lt_of_le hFit USize.size_le) hCapNe
  cases hdec : lz4Decode src.data.toList with
  | none =>
    rw [hdec] at hsp
    dsimp only at hsp
    have hrc : rc = 0xFFFFFFFFFFFFFFFF := UInt64.eq_of_toBitVec_eq hsp
    simp [hrc]
  | some out =>
    rw [hdec] at hsp
    dsimp only at hsp
    by_cases hfitOut : out.length ≤ dstCap
    · rw [ite_eq_left hfitOut] at hsp
      rcases hsp with ⟨hrcBv, hload⟩
      have husize : USize.size ≤ 2 ^ 64 := USize.size_le
      have hrcLt : out.length < 2 ^ 64 := by omega
      have hrcNat : rc.toNat = out.length := by
        have ht := congrArg BitVec.toNat hrcBv
        rwa [bv64_eq_ofNat_lt hrcLt] at ht
      have hrcNe : (rc == 0xFFFFFFFFFFFFFFFF) = false := by
        rw [beq_false_of_ne]
        intro hbad
        have ht := congrArg UInt64.toNat hbad
        change rc.toNat = 2 ^ 64 - 1 at ht
        omega
      dsimp only
      rw [hrcNe, ite_eq_left hfitOut]
      simp only [Bool.false_eq_true, ↓reduceIte, hrcNat]
      apply congrArg some
      exact extract_of_loadBytes href (by rw [hmemSize]; exact hFit) (by omega) hload
    · rw [ite_eq_right hfitOut] at hsp
      have hrc : rc = 0xFFFFFFFFFFFFFFFF := UInt64.eq_of_toBitVec_eq hsp
      simp [hrc, hfitOut]

/-- End-to-end zero-copy, fuel-free `Pack64` FastInterp LZ4 round-trip theorem (`≤ std3`):
    compressing `src` then decompressing always returns `some src`. -/
theorem lz4_fastInterp_roundtrip {P : Prog} (hc : FastInterp.compile codecsModule = .ok P)
    (pp : PackedProg := codecsPackedProg hc)
    (compCap recCap : Nat) (src : ByteArray)
    (hMax : src.size ≤ 0x7E000000)
    (hCompCap : lz4MaxCompressedSize src.size ≤ compCap)
    (hRecCap : src.size ≤ recCap)
    (hFitC : src.size + compCap + codecsWorkLz4Bytes < USize.size)
    (_hFitD : compCap + recCap < USize.size)
    (hCapNe : recCap < 2 ^ 64 - 1) :
    let comp := (lz4CompressFiRun hc pp compCap src hMax hCompCap hFitC).2
    comp.size ≤ compCap ∧
    ∀ hFitD' : comp.size + recCap < USize.size,
      lz4DecompressFiRun hc pp recCap comp hFitD' hCapNe = some src := by
  have hs := lz4CompressFiRun_sound hc pp compCap src hMax hCompCap hFitC
  dsimp only at hs ⊢
  refine ⟨Nat.le_trans (by rw [hs.2.1]; exact hs.1) hCompCap, fun hFitD' => ?_⟩
  rw [lz4DecompressFiRun_eq hc pp recCap _ hFitD' hCapNe, hs.2.2.2]
  dsimp only
  have hlen : src.data.toList.length ≤ recCap := by simpa using hRecCap
  rw [ite_eq_left hlen]

/-! ## 6. Strict `≤ std3` Axiom Assertions -/

#assert_std3 crc32cByteBits_eq_step0
#assert_std3 crc32cSlice8Update_eq_bitUpdate
#assert_std3 lz4Decode_lz4Encode
#assert_std3 validUtf8Dfa_eq_validUtf8
#assert_std3 crc32cBytes_wp
#assert_std3 lz4CompressBlock_wp
#assert_std3 lz4DecompressBlock_wp
#assert_std3 utf8ValidateBytes_wp
#assert_std3 codecsModule_ok
#assert_std3 lz4Roundtrip_wp
#assert_std3 lz4_compress_decompress_roundtrip_wp
#assert_std3 codecsUnit
#assert_std3 codecsInterpReal
#assert_std3 crc32c_callSpec
#assert_std3 utf8_callSpec
#assert_std3 lz4Compress_callSpec
#assert_std3 lz4Decompress_callSpec
#assert_std3 crc32cProc
#assert_std3 utf8Proc
#assert_std3 lz4CompressProc
#assert_std3 lz4DecompressProc
#assert_std3 DualArchCodecsCert.crc32c_cross_arch_eq
#assert_std3 DualArchCodecsCert.utf8_cross_arch_eq
#assert_std3 lz4_roundtrip_real
#assert_std3 crc32c_specAt
#assert_std3 utf8_specAt
#assert_std3 lz4Compress_specAt
#assert_std3 lz4Decompress_specAt
#assert_std3 codecsVerifiedMod

run_meta do
  for nm in [
    ``codecsVerifiedMod, ``crc32cFiVerified, ``utf8FiVerified,
    ``lz4CompressFiVerified, ``lz4DecompressFiVerified,
    ``crc32cFiRun_eq, ``utf8FiRun_eq,
    ``lz4CompressFiRun_sound, ``lz4DecompressFiRun_eq,
    ``lz4_fastInterp_roundtrip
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
