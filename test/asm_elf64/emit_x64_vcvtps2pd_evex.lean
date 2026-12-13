import LeanQbe.T.Frontend.C0.ToFlat
import LeanQbe.T.Amd64.AsmV2.ElfLower
import LeanQbe.T.Amd64.AsmV2.NativeBridge
import LeanQbe.T.Amd64.Native.ByteSemInterp
import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Driver
import Kraken.X64.PrintATT

/-!
Emit verified x86-64 ELF64 `.o` objects directly via LeanQbe's `AsmV2` ELF64 assembler for:
1. `vcvtps2pd_avx2.lean.o`: C0 `f32`-storage AVX2+FMA3 kernels (`f32_widen4_store`, `f32_dot_v4`,
   `f32_axpy_v4`) exercising fused `vcvtps2pd ymm, [mem_128]` + `vfmadd231pd`.
2. `evex512_v8f64.lean.o`: C0 + QBE IR EVEX-512 `v8f64` kernels (`v8f64_dot`, `v8f64_axpy`,
   `v8f64_add`, `v8f64_sub`, `v8f64_mul`, `v8f64_abs`, `v8f64_splat_zero`, `v8f64_neg`,
   `v8f64_vmovupd_copy2`) exercising all 13 EVEX-512 `zmm` opcodes.
3. Also executes all 9 EVEX-512 `v8f64` functions from their raw assembled `.text` machine bytes
   via verbatim Intel XED (`decodeXed?` → `decodeToKraken` → `Kraken.X64.Instr.interp`) and writes
   raw `uint64_t` bit vectors to `evex512_bytesem_out.txt` for bit-exact comparison against the
   independent C reference.
-/

open Kraken Kraken.X64
open LeanQbe.T LeanQbe.T.Frontend.C0 LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.Native

private def vcvtps2pdC0Src : String := "
void f32_widen4_store(const f32 *x32, f64 *out) {
  v4f64 v = c0_v4f64_loadu_f32(x32);
  c0_v4f64_storeu(out, v);
}

f64 f32_dot_v4(const f32 *x32, const f64 *v, u64 n4) {
  v4f64 acc = c0_v4f64_zero();
  u64 i = 0ULL;
  while (i < n4) {
    u64 off = i * 4ULL;
    v4f64 x = c0_v4f64_loadu_f32(x32 + off);
    v4f64 y = c0_v4f64_loadu(v + off);
    acc = c0_v4f64_fma(x, y, acc);
    i = i + 1ULL;
  }
  return c0_v4f64_hsum(acc);
}

void f32_axpy_v4(f64 *dst, const f32 *x32, f64 alpha, u64 n4) {
  v4f64 va = c0_v4f64_splat(alpha);
  u64 i = 0ULL;
  while (i < n4) {
    u64 off = i * 4ULL;
    v4f64 x = c0_v4f64_loadu_f32(x32 + off);
    v4f64 d = c0_v4f64_loadu(dst + off);
    v4f64 r = c0_v4f64_fma(va, x, d);
    c0_v4f64_storeu(dst + off, r);
    i = i + 1ULL;
  }
}
"

private def evexV8F64C0Src : String := "
f64 v8f64_dot(const f64 *a, const f64 *b, u64 n8) {
  v8f64 acc = c0_v8f64_zero();
  u64 i = 0ULL;
  while (i < n8) {
    u64 off = i * 8ULL;
    v8f64 va = c0_v8f64_loadu(a + off);
    v8f64 vb = c0_v8f64_loadu(b + off);
    acc = c0_v8f64_fma(va, vb, acc);
    i = i + 1ULL;
  }
  return c0_v8f64_hsum(acc);
}

void v8f64_axpy(f64 *dst, const f64 *x, f64 alpha, u64 n8) {
  v8f64 va = c0_v8f64_splat(alpha);
  u64 i = 0ULL;
  while (i < n8) {
    u64 off = i * 8ULL;
    v8f64 vx = c0_v8f64_loadu(x + off);
    v8f64 vd = c0_v8f64_loadu(dst + off);
    v8f64 vr = c0_v8f64_fma(va, vx, vd);
    c0_v8f64_storeu(dst + off, vr);
    i = i + 1ULL;
  }
}

void v8f64_add(const f64 *a, const f64 *b, f64 *out) {
  c0_v8f64_storeu(out, c0_v8f64_add(c0_v8f64_loadu(a), c0_v8f64_loadu(b)));
}

void v8f64_sub(const f64 *a, const f64 *b, f64 *out) {
  c0_v8f64_storeu(out, c0_v8f64_sub(c0_v8f64_loadu(a), c0_v8f64_loadu(b)));
}

void v8f64_mul(const f64 *a, const f64 *b, f64 *out) {
  c0_v8f64_storeu(out, c0_v8f64_mul(c0_v8f64_loadu(a), c0_v8f64_loadu(b)));
}

void v8f64_abs(const f64 *a, f64 *out) {
  c0_v8f64_storeu(out, c0_v8f64_abs(c0_v8f64_loadu(a)));
}

void v8f64_splat_zero(f64 x, f64 *out_splat, f64 *out_zero) {
  c0_v8f64_storeu(out_splat, c0_v8f64_splat(x));
  c0_v8f64_storeu(out_zero, c0_v8f64_zero());
}
"

private def v8f64NegFn : Fn :=
  ⟨"v8f64_neg", [i64, i64], [],
    fun _ _ (pa, pout, ()) =>
      .load v8f64 (.var pa) fun va =>
      .let_ (op1 (.fneg v8f64) (.var va)) fun (vr, ()) =>
      .store (.var vr) (.var pout) (.ret ())⟩

private def v8f64VmovupdDirs : List Directive :=
  let mRdi0 : AddrExpr := { base := some (.reg .rdi), idx := none, disp := .int64 0 }
  let mRdi64 : AddrExpr := { base := some (.reg .rdi), idx := none, disp := .int64 64 }
  let mRsi0 : AddrExpr := { base := some (.reg .rsi), idx := none, disp := .int64 0 }
  let mRsi64 : AddrExpr := { base := some (.reg .rsi), idx := none, disp := .int64 64 }
  [ .label "v8f64_vmovupd_copy2"
  , .instr (.avx .W64 .W512 (.vmovupd (.avx (.zmm .mm0)) (.mem mRdi0)))
  , .instr (.avx .W64 .W512 (.vmovupd (.avx (.zmm .mm8)) (.mem mRdi64)))
  , .instr (.avx .W64 .W512 (.vmovupd (.mem mRsi0) (.avx (.zmm .mm0))))
  , .instr (.avx .W64 .W512 (.vmovupd (.mem mRsi64) (.avx (.zmm .mm8))))
  , .instr (.avx .W64 .W128 .vzeroupper)
  , .instr (.regular .W64 .W64 .ret) ]

private def compileC0ToX64 (lt : LegalTarget) (src : String) :
    Except String (List String × List Directive) :=
  match compileC0SourceToModuleRo [] src with
  | .error e => .error e
  | .ok m =>
    match Driver.compileFns x64Isa lt m.fns with
    | .error e => .error e
    | .ok ds => .ok (m.fns.map (·.name), ds)

/-! ## Concrete Byte-Fetching XED + Kraken ByteSem Execution of EVEX-512 Machine Bytes -/

private def storeU64List (m : Mem 64) (base : BitVec 64) (ws : List UInt64) : Mem 64 :=
  (ws.zipIdx).foldl (fun acc (w, i) =>
    acc.storeInt (base + BitVec.ofNat 64 (8 * i)) 8 w.toBitVec.toInt) m

private def loadU64List (m : Mem 64) (base : BitVec 64) (n : Nat) : Except String (List UInt64) :=
  (List.range n).mapM fun i =>
    match m.loadInt (base + BitVec.ofNat 64 (8 * i)) 8 with
    | some v => .ok (BitVec.ofInt 64 v).toNat.toUInt64
    | none => .error s!"unmapped memory at index {i}"

private def runByteSemCall (bytes : ByteArray) (entryOff : Nat) (initData : MachineData)
    (retAddr : Int64) (maxSteps : Nat := 10000) : Except String MachineData := do
  let base : Int64 := Int64.ofNat 0x400000
  let mut pc : Int64 := base + Int64.ofNat entryOff
  let mut st : MachineData := initData
  for _ in [:maxSteps] do
    if pc == retAddr then
      return st
    let offNat := (pc - base).toUInt64.toNat
    if offNat >= bytes.size then
      throw s!"pc out of text range: off={offNat}, size={bytes.size}"
    let slice := bytes.extract offNat (min bytes.size (offNat + 15))
    let some x := decodeXed? slice
      | throw s!"XED decode failed at off={offNat}"
    let some dec := decodeToKraken x
      | throw s!"decodeToKraken failed for {x.iclass} at off={offNat}"
    let nextPc := pc + Int64.ofNat dec.len
    let eff := @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, nextPc⟩
      (fun s' => .done (MachineState.mk s' nextPc))
      (fun tgt s' => .done (MachineState.mk s' tgt))
    let ms' ← Kraken.Effects.run (0 : UInt64) eff
    st := ms'.data
    pc := ms'.pc
  throw "ByteSem execution exceeded step limit"

private def hex64 (w : UInt64) : String :=
  let digits := "0123456789abcdef".toList
  let rec go (k : Nat) (v : Nat) (acc : List Char) : String :=
    match k with
    | 0 => String.ofList acc
    | k' + 1 => go k' (v / 16) (digits[v % 16]! :: acc)
  "0x" ++ go 16 w.toNat []

private def runEvexByteSemSuite (evexDirs : List Directive) (evexGlobals : List String) :
    Except String String := do
  let img ← NativeBridge.assembleX64CodeImage
    LeanQbe.T.Asm.RelaxChoices.allRel32 evexGlobals evexDirs
  let bytes := img.text
  let findOff (nm : String) : Except String Nat :=
    match img.entry? nm with
    | some off => .ok off
    | none => .error s!"missing label {nm}"
  let retAddr : Int64 := Int64.ofNat 0xdeadbeef0000
  let sp0 : BitVec 64 := 0x700000#64
  let mkBaseState (m : Mem 64) (rdi rsi rdx : BitVec 64) (xmm0 : UInt64 := 0) : MachineData :=
    let m' := m.storeInt sp0 8 retAddr.toBitVec.toInt
    let regs := (({} : Reg64s).set64 .rsp sp0).set64 .rdi rdi |>.set64 .rsi rsi |>.set64 .rdx rdx
    let zmms := ({} : RegZmms).set (.xmm .mm0) (xmm0.toBitVec.zeroExtend 128)
    { regs, zmms, dmem := m' }
  let edge16 : List UInt64 :=
    [ 0x0000000000000000, 0x8000000000000000, 0x0000000000000001, 0x8000000000000001
    , 0x000fffffffffffff, 0x800fffffffffffff, 0x0010000000000000, 0x7fefffffffffffff
    , 0xffefffffffffffff, 0x3ff0000000000000, 0xbff0000000000000, 0x400921fb54442d18
    , 0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000000, 0xfff8000000000123 ]
  let vecA : List UInt64 :=
    [ 0x0000000000000000, 0x8000000000000000, 0x0000000000000001, 0x800fffffffffffff
    , 0xc00e000000000000, 0x4029000000000000, 0x7ff0000000000000, 0xfff0000000000000 ]
  let vecB : List UInt64 :=
    [ 0x8000000000000000, 0x8000000000000000, 0x0000000000000002, 0x0010000000000000
    , 0x4002000000000000, 0xbfe0000000000000, 0x3ff0000000000000, 0x4000000000000000 ]
  let dotA24 : List UInt64 :=
    [ 0x0000000000000001, 0x8000000000000001, 0x000fffffffffffff, 0x8000000000000000
    , 0x3ff8000000000000, 0xc004000000000000, 0x3fd0000000000000, 0xbfc0000000000000
    , 0x400921fb54442d18, 0xbff0000000000000, 0x4024000000000000, 0xc010000000000000
    , 0x3fe0000000000000, 0x3fc0000000000000, 0xbfe8000000000000, 0x401c000000000000
    , 0x3ff0000000000000, 0x4000000000000000, 0x4008000000000000, 0x4010000000000000
    , 0x4014000000000000, 0x4018000000000000, 0x401c000000000000, 0x4020000000000000 ]
  let dotB24 : List UInt64 :=
    [ 0x6974e718d7d7625a, 0xe974e718d7d7625a, 0x3ff0000000000000, 0x8000000000000000
    , 0x4010000000000000, 0xc000000000000000, 0x4020000000000000, 0x4030000000000000
    , 0x3ff0000000000000, 0x4008000000000000, 0xbfe0000000000000, 0x3fd0000000000000
    , 0x4014000000000000, 0xc020000000000000, 0x3ff8000000000000, 0xbfc0000000000000
    , 0xbff0000000000000, 0x3fe0000000000000, 0xbfe0000000000000, 0x3fd0000000000000
    , 0xbfd0000000000000, 0x3fc0000000000000, 0xbfc0000000000000, 0x3fb0000000000000 ]
  let pA : BitVec 64 := 0x100000#64
  let pB : BitVec 64 := 0x110000#64
  let pOut : BitVec 64 := 0x120000#64
  let pOut2 : BitVec 64 := 0x130000#64
  let zeros16 := List.replicate 16 (0 : UInt64)
  let mut lines : List String := []
  let fmtRow (tag : String) (ws : List UInt64) : String :=
    tag ++ " " ++ String.intercalate " " (ws.map hex64)

  -- 1. v8f64_vmovupd_copy2 (16 lanes, disp=0 & disp8*64)
  let m0 := storeU64List (storeU64List {} pA edge16) pOut zeros16
  let s1 ← runByteSemCall bytes (← findOff "v8f64_vmovupd_copy2") (mkBaseState m0 pA pOut 0) retAddr
  lines := lines ++ [fmtRow "vmovupd_copy2" (← loadU64List s1.dmem pOut 16)]

  -- 2. v8f64_add / sub / mul / abs / neg
  let mAB := storeU64List (storeU64List (storeU64List {} pA vecA) pB vecB) pOut (List.replicate 8 0)
  for nm in ["v8f64_add", "v8f64_sub", "v8f64_mul"] do
    let sr ← runByteSemCall bytes (← findOff nm) (mkBaseState mAB pA pB pOut) retAddr
    lines := lines ++ [fmtRow nm (← loadU64List sr.dmem pOut 8)]
  for nm in ["v8f64_abs", "v8f64_neg"] do
    let sr ← runByteSemCall bytes (← findOff nm) (mkBaseState mAB pA pOut 0) retAddr
    lines := lines ++ [fmtRow nm (← loadU64List sr.dmem pOut 8)]

  -- 3. v8f64_splat_zero
  let mSZ := storeU64List (storeU64List {} pOut (List.replicate 8 1)) pOut2 (List.replicate 8 1)
  let sSZ ← runByteSemCall bytes (← findOff "v8f64_splat_zero")
    (mkBaseState mSZ pOut pOut2 0 0xc045100000000000) retAddr -- -42.125
  lines := lines ++ [fmtRow "v8f64_splat" (← loadU64List sSZ.dmem pOut 8)]
  lines := lines ++ [fmtRow "v8f64_zero" (← loadU64List sSZ.dmem pOut2 8)]

  -- 4. v8f64_dot for n8 = 0, 1, 2, 3
  let mDot := storeU64List (storeU64List {} pA dotA24) pB dotB24
  for n8 in [0, 1, 2, 3] do
    let sD ← runByteSemCall bytes (← findOff "v8f64_dot")
      (mkBaseState mDot pA pB (BitVec.ofNat 64 n8)) retAddr
    let rBits := ((sD.zmms.get512 .mm0).setWidth 64).toNat.toUInt64
    lines := lines ++ [fmtRow s!"v8f64_dot_{n8}" [rBits]]

  -- 5. v8f64_axpy for n8 = 2 (dst = dotB24[0..16), x = edge16, alpha = -2.625 = 0xc005000000000000)
  let mAx := storeU64List (storeU64List {} pOut (dotB24.take 16)) pA edge16
  let sAx ← runByteSemCall bytes (← findOff "v8f64_axpy")
    (mkBaseState mAx pOut pA 2#64 0xc005000000000000) retAddr
  lines := lines ++ [fmtRow "v8f64_axpy_2" (← loadU64List sAx.dmem pOut 16)]

  return String.intercalate "\n" lines ++ "\n"

def main (args : List String) : IO UInt32 := do
  let outDir ← match args with
    | [d] => pure (System.FilePath.mk d)
    | _ => IO.eprintln "usage: emit_x64_vcvtps2pd_evex.lean <out_dir>"; return 2
  IO.FS.createDirAll outDir

  -- 1. Emit AVX2+FMA3 vcvtps2pd f32-storage kernels
  let (avx2Globals, avx2Dirs) ← match compileC0ToX64 x64LegalTarget vcvtps2pdC0Src with
    | .ok p => pure p
    | .error e => IO.eprintln s!"x64 compile vcvtps2pd error: {e}"; return 1
  IO.FS.writeFile (outDir / "vcvtps2pd_avx2.s") (toATT avx2Dirs ++ "\n")
  match assembleDirectivesToElf64 avx2Globals avx2Dirs false with
  | .ok bs => IO.FS.writeBinFile (outDir / "vcvtps2pd_avx2.lean.o") bs
  | .error e => IO.eprintln s!"ELF64 assemble vcvtps2pd error: {e}"; return 1

  -- 2. Emit EVEX-512 v8f64 kernels (C0 + QBE IR fneg + direct vmovupd)
  let (evexC0Globals, evexC0Dirs) ← match compileC0ToX64 x64Avx512LegalTarget evexV8F64C0Src with
    | .ok p => pure p
    | .error e => IO.eprintln s!"x64 EVEX compile C0 error: {e}"; return 1
  let evexNegDirs ← match Driver.compileFns x64Isa x64Avx512LegalTarget [v8f64NegFn] with
    | .ok ds => pure ds
    | .error e => IO.eprintln s!"x64 EVEX compile v8f64_neg error: {e}"; return 1
  let evexAllDirs := evexC0Dirs ++ evexNegDirs ++ v8f64VmovupdDirs
  let evexGlobals := evexC0Globals ++ ["v8f64_neg", "v8f64_vmovupd_copy2"]
  IO.FS.writeFile (outDir / "evex512_v8f64.s") (toATT evexAllDirs ++ "\n")
  match assembleDirectivesToElf64 evexGlobals evexAllDirs false with
  | .ok bs => IO.FS.writeBinFile (outDir / "evex512_v8f64.lean.o") bs
  | .error e => IO.eprintln s!"ELF64 assemble evex512 error: {e}"; return 1

  -- 3. Execute all 9 EVEX-512 functions directly from raw machine bytes via XED + Kraken ByteSem
  match runEvexByteSemSuite evexAllDirs evexGlobals with
  | .ok txt => IO.FS.writeFile (outDir / "evex512_bytesem_out.txt") txt
  | .error e => IO.eprintln s!"EVEX-512 ByteSem exec error: {e}"; return 1

  IO.println (s!"emitted vcvtps2pd_avx2.lean.o ({avx2Globals.length} fns) + " ++
    s!"evex512_v8f64.lean.o ({evexGlobals.length} fns) + evex512_bytesem_out.txt to {outDir}")
  return 0
