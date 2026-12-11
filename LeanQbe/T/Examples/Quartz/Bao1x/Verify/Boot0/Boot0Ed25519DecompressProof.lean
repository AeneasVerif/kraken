/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519DecompressBase

/-!
# End-to-End Zero-Assumption Machine-Code Proof of `CompressedEdwardsY::decompress` (`0x6001_1232`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Ed25519DecompressProof`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`, zero-`native_decide`,
zero-`bv_decide`, zero-custom-axiom RV32IMAC machine-code proof of `curve25519-dalek`'s
`CompressedEdwardsY::decompress` (`0x6001_1232..0x6001_16ec`, `PC_VERIFYING_KEY_NEW`, 391 insns,
736-byte stack frame, 36 callee invocations including unaligned 40-byte `memcpy` round-trip)
directly over `Boot0Steps` on the exact `93,296`-byte `bao1x-boot0.img` binary:

- `bao1xBoot0_decompress_correct`: proves full execution from `PC_VERIFYING_KEY_NEW` to `ra`,
  `mmioLog` unchanged, `sp` restored, all 12 `rvCalleeSaved` preserved, output discriminant
  `tag = if (dalekDecompressSpec pk).1 then 1#32 else 0#32` at `outPtr`, valid tight-bounded
  `ExtPointRegion (outPtr + 4#32)` matching `(dalekDecompressSpec pk).2` (`ExtPoint.Valid`,
  `ExtPoint.OnCurve`, `Z = 1`, `T = feMul X Y`, `Y = yRaw % p25519`,
  `X ≠ 0 → X % 2 = (pk 31).toNat / 128`). Faithfully models `curve25519-dalek`'s non-canonical
  `yRaw ≥ p25519` reduction (`fe2625_reduce`) and negative-zero `(X = 0, sign = 1)` acceptance,
  and proves exact equivalence to RFC 8032 `Ed25519.Spec.edPointDecode` on canonical inputs
  (`yRaw < p25519 ∧ ¬(X = 0 ∧ sign = 1)` / `¬edIsSmallOrder`), which suffices both for all 4
  canonical burned-in root keys and for `verify_prehashed`/`verify_strict` (where
  `memcmp(R'.compress(), sig.take 32, 32) == 0` enforces canonical `edPointEncode` via
  `edPointDecode_edPointEncode`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV
open LeanQbe.T.Examples.Crypto.Ed25519

/-! ## 1. Machine-Code Traces & Branch/Return Decodes (`0x6001_13a8..0x6001_16ec`) -/

private abbrev DcTrace := List (BitVec 32 × Nat × Operation)

private noncomputable def tr_dec_s1 : DcTrace := [
  (0x600113a8#32, 2, .ADDI .a0 .sp (.int64 88)), (0x600113aa#32, 2, .ADDI .a1 .sp (.int64 248)),
  (0x600113ac#32, 4, .AUIPC .ra (.int64 0xfffff)), (0x600113b0#32, 4, .JALR .ra .ra (.int64 550))]
private noncomputable def tr_dec_s2 : DcTrace := [
  (0x600113b4#32, 2, .ADDI .a0 .sp (.int64 288)), (0x600113b6#32, 2, .ADDI .a1 .sp (.int64 88)),
  (0x600113b8#32, 4, .AUIPC .ra (.int64 0xffffe)),
  (0x600113bc#32, 4, .JALR .ra .ra (.int64 (-146)))]
private noncomputable def tr_dec_s3 : DcTrace := [
  (0x600113c0#32, 2, .ADDI .a0 .sp (.int64 372)), (0x600113c2#32, 2, .ADDI .a1 .sp (.int64 288)),
  (0x600113c4#32, 4, .ADDI .a2 .x0 (.int64 40)), (0x600113c8#32, 4, .AUIPC .ra (.int64 0x3)),
  (0x600113cc#32, 4, .JALR .ra .ra (.int64 (-1492)))]
private noncomputable def tr_dec_s4 : DcTrace := [
  (0x600113d0#32, 4, .LUI .s0 (.int64 0x60017)), (0x600113d4#32, 4, .ADDI .s0 .s0 (.int64 (-2000))),
  (0x600113d8#32, 2, .ADDI .a0 .sp (.int64 372)), (0x600113da#32, 2, .ADD .a1 .x0 .s0),
  (0x600113dc#32, 4, .AUIPC .ra (.int64 0xffffe)), (0x600113e0#32, 4, .JALR .ra .ra (.int64 378))]
private noncomputable def tr_dec_s5 : DcTrace := [
  (0x600113e4#32, 4, .LUI .a2 (.int64 0x60017)), (0x600113e8#32, 4, .ADDI .a2 .a2 (.int64 (-1760))),
  (0x600113ec#32, 2, .ADDI .a0 .sp (.int64 412)), (0x600113ee#32, 2, .ADDI .a1 .sp (.int64 288)),
  (0x600113f0#32, 2, .ADDI .s1 .sp (.int64 412)), (0x600113f2#32, 4, .AUIPC .ra (.int64 0xffffe)),
  (0x600113f6#32, 4, .JALR .ra .ra (.int64 574))]
private noncomputable def tr_dec_s6 : DcTrace := [(0x600113fa#32, 2, .ADDI .a0 .sp (.int64 452))]
private noncomputable def tr_dec_p2_1 : DcTrace := [
  (0x6001140c#32, 2, .ADDI .a0 .sp (.int64 88)), (0x6001140e#32, 2, .ADDI .a1 .sp (.int64 412)),
  (0x60011410#32, 4, .AUIPC .ra (.int64 0xfffff)), (0x60011414#32, 4, .JALR .ra .ra (.int64 450))]
private noncomputable def tr_dec_p2_2 : DcTrace := [
  (0x60011418#32, 2, .ADDI .a0 .sp (.int64 328)), (0x6001141a#32, 2, .ADDI .a1 .sp (.int64 88)),
  (0x6001141c#32, 4, .AUIPC .ra (.int64 0xffffe)),
  (0x60011420#32, 4, .JALR .ra .ra (.int64 (-246)))]
private noncomputable def tr_dec_p2_3 : DcTrace := [
  (0x60011424#32, 2, .ADDI .a0 .sp (.int64 452)), (0x60011426#32, 2, .ADDI .a1 .sp (.int64 328)),
  (0x60011428#32, 2, .ADDI .a2 .sp (.int64 412)), (0x6001142a#32, 4, .AUIPC .ra (.int64 0xffffe)),
  (0x6001142e#32, 4, .JALR .ra .ra (.int64 518))]
private noncomputable def tr_dec_p2_4 : DcTrace := [
  (0x60011432#32, 2, .ADDI .a0 .sp (.int64 88)), (0x60011434#32, 2, .ADDI .a1 .sp (.int64 452)),
  (0x60011436#32, 4, .AUIPC .ra (.int64 0xfffff)), (0x6001143a#32, 4, .JALR .ra .ra (.int64 412))]
private noncomputable def tr_dec_p2_5 : DcTrace := [
  (0x6001143e#32, 2, .ADDI .a0 .sp (.int64 328)), (0x60011440#32, 2, .ADDI .a1 .sp (.int64 88)),
  (0x60011442#32, 4, .AUIPC .ra (.int64 0xffffe)),
  (0x60011446#32, 4, .JALR .ra .ra (.int64 (-284)))]
private noncomputable def tr_dec_p2_6 : DcTrace := [
  (0x6001144a#32, 2, .ADDI .a0 .sp (.int64 492)), (0x6001144c#32, 2, .ADDI .a1 .sp (.int64 328)),
  (0x6001144e#32, 2, .ADDI .a2 .sp (.int64 412)), (0x60011450#32, 4, .AUIPC .ra (.int64 0xffffe)),
  (0x60011454#32, 4, .JALR .ra .ra (.int64 480))]
private noncomputable def tr_dec_p2_7 : DcTrace := [
  (0x60011458#32, 2, .ADDI .a0 .sp (.int64 572)), (0x6001145a#32, 2, .ADDI .a1 .sp (.int64 372)),
  (0x6001145c#32, 2, .ADDI .a2 .sp (.int64 452)), (0x6001145e#32, 4, .AUIPC .ra (.int64 0xffffe)),
  (0x60011462#32, 4, .JALR .ra .ra (.int64 466))]
private noncomputable def tr_dec_p2_8 : DcTrace := [
  (0x60011466#32, 2, .ADDI .a0 .sp (.int64 652)), (0x60011468#32, 2, .ADDI .a1 .sp (.int64 372)),
  (0x6001146a#32, 2, .ADDI .a2 .sp (.int64 492)), (0x6001146c#32, 4, .AUIPC .ra (.int64 0xffffe)),
  (0x60011470#32, 4, .JALR .ra .ra (.int64 452))]
private noncomputable def tr_dec_p2_9 : DcTrace := [
  (0x60011474#32, 2, .ADDI .a0 .sp (.int64 88)), (0x60011476#32, 2, .ADDI .a1 .sp (.int64 652)),
  (0x60011478#32, 4, .AUIPC .ra (.int64 0xfffff)),
  (0x6001147c#32, 4, .JALR .ra .ra (.int64 (-138)))]
private noncomputable def tr_dec_p2_10 : DcTrace := [
  (0x60011480#32, 2, .ADDI .a0 .sp (.int64 328)), (0x60011482#32, 2, .ADDI .a1 .sp (.int64 88)),
  (0x60011484#32, 4, .ADDI .a2 .x0 (.int64 40)), (0x60011488#32, 4, .AUIPC .ra (.int64 0x3)),
  (0x6001148c#32, 4, .JALR .ra .ra (.int64 (-1684)))]
private noncomputable def tr_dec_p2_11 : DcTrace := [
  (0x60011490#32, 2, .ADDI .a0 .sp (.int64 88)), (0x60011492#32, 2, .ADDI .a1 .sp (.int64 328)),
  (0x60011494#32, 2, .ADDI .a2 .x0 (.int64 2)), (0x60011496#32, 4, .AUIPC .ra (.int64 0xfffff)),
  (0x6001149a#32, 4, .JALR .ra .ra (.int64 226))]
private noncomputable def tr_dec_p2_12 : DcTrace := [
  (0x6001149e#32, 2, .ADDI .a0 .sp (.int64 612)), (0x600114a0#32, 2, .ADDI .a1 .sp (.int64 652)),
  (0x600114a2#32, 2, .ADDI .a2 .sp (.int64 88)), (0x600114a4#32, 4, .AUIPC .ra (.int64 0xffffe)),
  (0x600114a8#32, 4, .JALR .ra .ra (.int64 396))]
private noncomputable def tr_dec_p2_13 : DcTrace := [
  (0x600114ac#32, 2, .ADDI .a0 .sp (.int64 532)), (0x600114ae#32, 2, .ADDI .a1 .sp (.int64 572)),
  (0x600114b0#32, 2, .ADDI .a2 .sp (.int64 612)), (0x600114b2#32, 4, .AUIPC .ra (.int64 0xffffe)),
  (0x600114b6#32, 4, .JALR .ra .ra (.int64 382))]
private noncomputable def tr_dec_p2_14 : DcTrace := [
  (0x600114ba#32, 2, .ADDI .a0 .sp (.int64 88)), (0x600114bc#32, 2, .ADDI .a1 .sp (.int64 532)),
  (0x600114be#32, 4, .AUIPC .ra (.int64 0xfffff)), (0x600114c2#32, 4, .JALR .ra .ra (.int64 276))]
private noncomputable def tr_dec_p2_15 : DcTrace := [
  (0x600114c6#32, 2, .ADDI .a0 .sp (.int64 328)), (0x600114c8#32, 2, .ADDI .a1 .sp (.int64 88)),
  (0x600114ca#32, 4, .AUIPC .ra (.int64 0xffffe)),
  (0x600114ce#32, 4, .JALR .ra .ra (.int64 (-420)))]
private noncomputable def tr_dec_p2_16 : DcTrace := [
  (0x600114d2#32, 2, .ADDI .a0 .sp (.int64 572)), (0x600114d4#32, 2, .ADDI .a1 .sp (.int64 412)),
  (0x600114d6#32, 2, .ADDI .a2 .sp (.int64 328)), (0x600114d8#32, 4, .AUIPC .ra (.int64 0xffffe)),
  (0x600114dc#32, 4, .JALR .ra .ra (.int64 344))]
private noncomputable def tr_dec_p3_1 : DcTrace := [
  (0x600114e0#32, 2, .ADDI .a0 .sp (.int64 572)), (0x600114e2#32, 2, .ADDI .a1 .sp (.int64 372)),
  (0x600114e4#32, 4, .AUIPC .ra (.int64 0xffffe)),
  (0x600114e8#32, 4, .JALR .ra .ra (.int64 (-1080)))]
private noncomputable def tr_dec_p3_2 : DcTrace := [
  (0x600114ec#32, 2, .ADD .s3 .x0 .a0), (0x600114ee#32, 2, .ADDI .a0 .sp (.int64 652)),
  (0x600114f0#32, 2, .ADDI .a1 .sp (.int64 372)), (0x600114f2#32, 4, .ADDI .a2 .x0 (.int64 40)),
  (0x600114f6#32, 4, .AUIPC .ra (.int64 0x3)), (0x600114fa#32, 4, .JALR .ra .ra (.int64 (-1794)))]
private noncomputable def tr_dec_p3_3 : DcTrace := [
  (0x600114fe#32, 2, .ADDI .a0 .sp (.int64 652)), (0x60011500#32, 4, .AUIPC .ra (.int64 0x0)),
  (0x60011504#32, 4, .JALR .ra .ra (.int64 (-1328)))]
private noncomputable def tr_dec_p3_4 : DcTrace := [
  (0x60011508#32, 2, .ADDI .a0 .sp (.int64 572)), (0x6001150a#32, 2, .ADDI .a1 .sp (.int64 652)),
  (0x6001150c#32, 4, .AUIPC .ra (.int64 0xffffe)),
  (0x60011510#32, 4, .JALR .ra .ra (.int64 (-1120)))]
private noncomputable def tr_dec_p3_5 : DcTrace := [
  (0x60011514#32, 2, .ADD .s4 .x0 .a0), (0x60011516#32, 2, .ADDI .a0 .sp (.int64 372)),
  (0x60011518#32, 4, .AUIPC .ra (.int64 0x0)), (0x6001151c#32, 4, .JALR .ra .ra (.int64 (-1352)))]
private noncomputable def tr_dec_p3_6 : DcTrace := [
  (0x60011520#32, 4, .LUI .s1 (.int64 0x60017)), (0x60011524#32, 4, .ADDI .s1 .s1 (.int64 (-1720))),
  (0x60011528#32, 2, .ADDI .a0 .sp (.int64 88)), (0x6001152a#32, 2, .ADDI .a1 .sp (.int64 372)),
  (0x6001152c#32, 2, .ADD .a2 .x0 .s1), (0x6001152e#32, 4, .AUIPC .ra (.int64 0xffffe)),
  (0x60011532#32, 4, .JALR .ra .ra (.int64 258))]
private noncomputable def tr_dec_p3_7 : DcTrace := [
  (0x60011536#32, 2, .ADDI .a0 .sp (.int64 572)), (0x60011538#32, 2, .ADDI .a1 .sp (.int64 88)),
  (0x6001153a#32, 4, .AUIPC .ra (.int64 0xffffe)),
  (0x6001153e#32, 4, .JALR .ra .ra (.int64 (-1166)))]
private noncomputable def tr_dec_p3_8 : DcTrace := [
  (0x60011542#32, 2, .ADD .s0 .x0 .a0), (0x60011544#32, 2, .ADDI .a0 .sp (.int64 612)),
  (0x60011546#32, 2, .ADDI .a2 .sp (.int64 532)), (0x60011548#32, 2, .ADD .a1 .x0 .s1),
  (0x6001154a#32, 4, .AUIPC .ra (.int64 0xffffe)), (0x6001154e#32, 4, .JALR .ra .ra (.int64 230))]
private noncomputable def tr_dec_p3_9 : DcTrace := [
  (0x60011552#32, 4, .OR .a0 .s0 .s4), (0x60011556#32, 4, .ANDI .a0 .a0 (.int64 255)),
  (0x6001155a#32, 4, .AUIPC .ra (.int64 0xffffd)),
  (0x6001155e#32, 4, .JALR .ra .ra (.int64 (-1586)))]
private noncomputable def tr_dec_p3_10 : DcTrace := [
  (0x60011562#32, 4, .ANDI .a2 .a0 (.int64 255)), (0x60011566#32, 2, .ADDI .a0 .sp (.int64 532)),
  (0x60011568#32, 2, .ADDI .a1 .sp (.int64 612)), (0x6001156a#32, 4, .AUIPC .ra (.int64 0x0)),
  (0x6001156e#32, 4, .JALR .ra .ra (.int64 (-1266)))]
private noncomputable def tr_dec_p3_13 : DcTrace := [
  (0x6001158c#32, 2, .ADD .s0 .x0 .a0), (0x6001158e#32, 2, .ADDI .a0 .sp (.int64 88)),
  (0x60011590#32, 2, .ADDI .a1 .sp (.int64 532)), (0x60011592#32, 4, .ADDI .a2 .x0 (.int64 40)),
  (0x60011596#32, 4, .AUIPC .ra (.int64 0x3)), (0x6001159a#32, 4, .JALR .ra .ra (.int64 (-1954)))]
private noncomputable def tr_dec_p3_14 : DcTrace := [
  (0x6001159e#32, 2, .ADDI .a0 .sp (.int64 88)), (0x600115a0#32, 4, .AUIPC .ra (.int64 0x0)),
  (0x600115a4#32, 4, .JALR .ra .ra (.int64 (-1488)))]
private noncomputable def tr_dec_p3_15 : DcTrace := [
  (0x600115a8#32, 4, .ANDI .a2 .s0 (.int64 255)), (0x600115ac#32, 2, .ADDI .a0 .sp (.int64 532)),
  (0x600115ae#32, 2, .ADDI .a1 .sp (.int64 88)), (0x600115b0#32, 4, .AUIPC .ra (.int64 0x0)),
  (0x600115b4#32, 4, .JALR .ra .ra (.int64 (-1336)))]
private noncomputable def tr_dec_p3_16 : DcTrace := [
  (0x600115b8#32, 4, .OR .a0 .s4 .s3), (0x600115bc#32, 4, .ANDI .a0 .a0 (.int64 255)),
  (0x600115c0#32, 4, .AUIPC .ra (.int64 0xffffd)),
  (0x600115c4#32, 4, .JALR .ra .ra (.int64 (-1688)))]
private noncomputable def tr_dec_p3_19 : DcTrace := [
  (0x600115f0#32, 2, .ADDI .s0 .sp (.int64 128)), (0x600115f2#32, 2, .ADDI .a1 .sp (.int64 248)),
  (0x600115f4#32, 4, .ADDI .a2 .x0 (.int64 40)), (0x600115f8#32, 2, .ADD .a0 .x0 .s0),
  (0x600115fa#32, 4, .AUIPC .ra (.int64 0x2)), (0x600115fe#32, 4, .JALR .ra .ra (.int64 2042))]
private noncomputable def tr_dec_p3_20 : DcTrace := [
  (0x60011602#32, 2, .ADDI .a0 .sp (.int64 8)), (0x60011604#32, 2, .ADDI .a1 .sp (.int64 88)),
  (0x60011606#32, 4, .ADDI .a2 .x0 (.int64 40)), (0x6001160a#32, 4, .AUIPC .ra (.int64 0x2)),
  (0x6001160e#32, 4, .JALR .ra .ra (.int64 2026))]
private noncomputable def tr_dec_p3_21 : DcTrace := [
  (0x60011612#32, 2, .ADDI .a0 .sp (.int64 48)), (0x60011614#32, 4, .ADDI .a2 .x0 (.int64 40)),
  (0x60011618#32, 2, .ADD .a1 .x0 .s0), (0x6001161a#32, 4, .AUIPC .ra (.int64 0x2)),
  (0x6001161e#32, 4, .JALR .ra .ra (.int64 2010))]
private noncomputable def tr_dec_p4_1 : DcTrace := [
  (0x60011624#32, 4, .SRLI .a0 .s5 7), (0x60011628#32, 4, .AUIPC .ra (.int64 0xffffd)),
  (0x6001162c#32, 4, .JALR .ra .ra (.int64 (-1792)))]
private noncomputable def tr_dec_p4_2 : DcTrace := [
  (0x60011630#32, 2, .ADD .s0 .x0 .a0), (0x60011632#32, 2, .ADDI .a0 .sp (.int64 88)),
  (0x60011634#32, 2, .ADDI .a1 .sp (.int64 8)), (0x60011636#32, 4, .ADDI .a2 .x0 (.int64 40)),
  (0x6001163a#32, 4, .AUIPC .ra (.int64 0x2)), (0x6001163e#32, 4, .JALR .ra .ra (.int64 1978))]
private noncomputable def tr_dec_p4_3 : DcTrace := [
  (0x60011642#32, 2, .ADDI .a0 .sp (.int64 88)), (0x60011644#32, 4, .AUIPC .ra (.int64 0x0)),
  (0x60011648#32, 4, .JALR .ra .ra (.int64 (-1652)))]
private noncomputable def tr_dec_p4_4 : DcTrace := [
  (0x6001164c#32, 4, .ANDI .a2 .s0 (.int64 255)), (0x60011650#32, 2, .ADDI .a0 .sp (.int64 8)),
  (0x60011652#32, 2, .ADDI .a1 .sp (.int64 88)), (0x60011654#32, 4, .AUIPC .ra (.int64 0x0)),
  (0x60011658#32, 4, .JALR .ra .ra (.int64 (-1500)))]
private noncomputable def tr_dec_p4_5 : DcTrace := [
  (0x6001165c#32, 2, .ADDI .a0 .sp (.int64 88)), (0x6001165e#32, 2, .ADDI .a1 .sp (.int64 8)),
  (0x60011660#32, 4, .ADDI .a2 .x0 (.int64 40)), (0x60011664#32, 4, .AUIPC .ra (.int64 0x2)),
  (0x60011668#32, 4, .JALR .ra .ra (.int64 1936))]
private noncomputable def tr_dec_p4_6 : DcTrace := [
  (0x6001166c#32, 2, .ADDI .a0 .sp (.int64 208)), (0x6001166e#32, 2, .ADDI .a1 .sp (.int64 8)),
  (0x60011670#32, 2, .ADDI .a2 .sp (.int64 48)), (0x60011672#32, 4, .AUIPC .ra (.int64 0xffffe)),
  (0x60011676#32, 4, .JALR .ra .ra (.int64 (-66)))]
private noncomputable def tr_dec_p4_7 : DcTrace := [
  (0x6001167a#32, 2, .ADDI .a0 .sp (.int64 128)), (0x6001167c#32, 2, .ADDI .a1 .sp (.int64 48)),
  (0x6001167e#32, 4, .ADDI .a2 .x0 (.int64 40)), (0x60011682#32, 4, .AUIPC .ra (.int64 0x2)),
  (0x60011686#32, 4, .JALR .ra .ra (.int64 1906))]
private noncomputable def tr_dec_p4_8 : DcTrace := [
  (0x6001168a#32, 2, .ADDI .a0 .sp (.int64 168)), (0x6001168c#32, 4, .LUI .a1 (.int64 0x60017)),
  (0x60011690#32, 4, .ADDI .a1 .a1 (.int64 (-2000))), (0x60011694#32, 4, .ADDI .a2 .x0 (.int64 40)),
  (0x60011698#32, 4, .AUIPC .ra (.int64 0x2)), (0x6001169c#32, 4, .JALR .ra .ra (.int64 1884))]
private noncomputable def tr_dec_p4_9 : DcTrace := [
  (0x600116a0#32, 4, .ADDI .a0 .s2 (.int64 4)), (0x600116a4#32, 2, .ADDI .a1 .sp (.int64 88)),
  (0x600116a6#32, 4, .ADDI .a2 .x0 (.int64 160)), (0x600116aa#32, 4, .AUIPC .ra (.int64 0x2)),
  (0x600116ae#32, 4, .JALR .ra .ra (.int64 1866))]
private noncomputable def tr_dec_epi_t : DcTrace := [
  (0x600116b2#32, 2, .ADDI .a0 .x0 (.int64 1)), (0x600116b4#32, 2, .JAL .x0 (.int64 4))]
private noncomputable def tr_dec_epi_f : DcTrace := [(0x600116b6#32, 2, .ADDI .a0 .x0 (.int64 0))]
private noncomputable def tr_dec_epi : DcTrace := [
  (0x600116b8#32, 4, .SW .a0 ⟨.s2, (.int64 0)⟩), (0x600116bc#32, 4, .LW .ra ⟨.sp, (.int64 732)⟩),
  (0x600116c0#32, 4, .LW .s0 ⟨.sp, (.int64 728)⟩), (0x600116c4#32, 4, .LW .s1 ⟨.sp, (.int64 724)⟩),
  (0x600116c8#32, 4, .LW .s2 ⟨.sp, (.int64 720)⟩), (0x600116cc#32, 4, .LW .s3 ⟨.sp, (.int64 716)⟩),
  (0x600116d0#32, 4, .LW .s4 ⟨.sp, (.int64 712)⟩), (0x600116d4#32, 4, .LW .s5 ⟨.sp, (.int64 708)⟩),
  (0x600116d8#32, 4, .LW .s6 ⟨.sp, (.int64 704)⟩), (0x600116dc#32, 4, .LW .s7 ⟨.sp, (.int64 700)⟩),
  (0x600116e0#32, 4, .LW .s8 ⟨.sp, (.int64 696)⟩), (0x600116e4#32, 4, .LW .s9 ⟨.sp, (.int64 692)⟩),
  (0x600116e8#32, 4, .ADDI .sp .sp (.int64 736))]

private theorem chk_s1 : boot0CheckTrace tr_dec_s1 := by decide
private theorem chk_s2 : boot0CheckTrace tr_dec_s2 := by decide
private theorem chk_s3 : boot0CheckTrace tr_dec_s3 := by decide
private theorem chk_s4 : boot0CheckTrace tr_dec_s4 := by decide
private theorem chk_s5 : boot0CheckTrace tr_dec_s5 := by decide
private theorem chk_s6 : boot0CheckTrace tr_dec_s6 := by decide
private theorem chk_addl : boot0CheckTrace (add10Body 0x600113fc#32 .s1 .s0 .a1 .a2) := by decide
private theorem dec_bne_1408 :
    boot0FetchDecode (0x600113fc#32 + 12#32) = some (4, ⟨.BNE .s1 .a0 (.int64 (-12))⟩) := by decide
private theorem chk_p2_1 : boot0CheckTrace tr_dec_p2_1 := by decide
private theorem chk_p2_2 : boot0CheckTrace tr_dec_p2_2 := by decide
private theorem chk_p2_3 : boot0CheckTrace tr_dec_p2_3 := by decide
private theorem chk_p2_4 : boot0CheckTrace tr_dec_p2_4 := by decide
private theorem chk_p2_5 : boot0CheckTrace tr_dec_p2_5 := by decide
private theorem chk_p2_6 : boot0CheckTrace tr_dec_p2_6 := by decide
private theorem chk_p2_7 : boot0CheckTrace tr_dec_p2_7 := by decide
private theorem chk_p2_8 : boot0CheckTrace tr_dec_p2_8 := by decide
private theorem chk_p2_9 : boot0CheckTrace tr_dec_p2_9 := by decide
private theorem chk_p2_10 : boot0CheckTrace tr_dec_p2_10 := by decide
private theorem chk_p2_11 : boot0CheckTrace tr_dec_p2_11 := by decide
private theorem chk_p2_12 : boot0CheckTrace tr_dec_p2_12 := by decide
private theorem chk_p2_13 : boot0CheckTrace tr_dec_p2_13 := by decide
private theorem chk_p2_14 : boot0CheckTrace tr_dec_p2_14 := by decide
private theorem chk_p2_15 : boot0CheckTrace tr_dec_p2_15 := by decide
private theorem chk_p2_16 : boot0CheckTrace tr_dec_p2_16 := by decide
private theorem chk_p3_1 : boot0CheckTrace tr_dec_p3_1 := by decide
private theorem chk_p3_2 : boot0CheckTrace tr_dec_p3_2 := by decide
private theorem chk_p3_3 : boot0CheckTrace tr_dec_p3_3 := by decide
private theorem chk_p3_4 : boot0CheckTrace tr_dec_p3_4 := by decide
private theorem chk_p3_5 : boot0CheckTrace tr_dec_p3_5 := by decide
private theorem chk_p3_6 : boot0CheckTrace tr_dec_p3_6 := by decide
private theorem chk_p3_7 : boot0CheckTrace tr_dec_p3_7 := by decide
private theorem chk_p3_8 : boot0CheckTrace tr_dec_p3_8 := by decide
private theorem chk_p3_9 : boot0CheckTrace tr_dec_p3_9 := by decide
private theorem chk_p3_10 : boot0CheckTrace tr_dec_p3_10 := by decide
private theorem chk_p3_13 : boot0CheckTrace tr_dec_p3_13 := by decide
private theorem chk_p3_14 : boot0CheckTrace tr_dec_p3_14 := by decide
private theorem chk_p3_15 : boot0CheckTrace tr_dec_p3_15 := by decide
private theorem chk_p3_16 : boot0CheckTrace tr_dec_p3_16 := by decide
private theorem chk_p3_19 : boot0CheckTrace tr_dec_p3_19 := by decide
private theorem chk_p3_20 : boot0CheckTrace tr_dec_p3_20 := by decide
private theorem chk_p3_21 : boot0CheckTrace tr_dec_p3_21 := by decide
private theorem dec_beq_1622 :
    boot0FetchDecode 0x60011622#32 = some (2, ⟨.BEQ .s1 .x0 (.int64 148)⟩) := by decide
private theorem chk_p4_1 : boot0CheckTrace tr_dec_p4_1 := by decide
private theorem chk_p4_2 : boot0CheckTrace tr_dec_p4_2 := by decide
private theorem chk_p4_3 : boot0CheckTrace tr_dec_p4_3 := by decide
private theorem chk_p4_4 : boot0CheckTrace tr_dec_p4_4 := by decide
private theorem chk_p4_5 : boot0CheckTrace tr_dec_p4_5 := by decide
private theorem chk_p4_6 : boot0CheckTrace tr_dec_p4_6 := by decide
private theorem chk_p4_7 : boot0CheckTrace tr_dec_p4_7 := by decide
private theorem chk_p4_8 : boot0CheckTrace tr_dec_p4_8 := by decide
private theorem chk_p4_9 : boot0CheckTrace tr_dec_p4_9 := by decide
private theorem chk_epi_t : boot0CheckTrace tr_dec_epi_t := by decide
private theorem chk_epi_f : boot0CheckTrace tr_dec_epi_f := by decide
private theorem chk_epi : boot0CheckTrace tr_dec_epi := by decide
private theorem dec_ret_16ec :
    boot0FetchDecode 0x600116ec#32 = some (2, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide


/-! ## 2. Modular Congruence Helpers (`feSqr`/`feMul`/`feSub`/`feAdd`/`feNeg`/`fePow252m3`) -/

private theorem feSqr_congr {a a' : Nat} (h : a % p25519 = a') : feSqr a = feSqr a' := by
  have ha' : a' % p25519 = a' := by rw [← h, Nat.mod_mod]
  unfold feSqr; rw [Nat.mul_mod, h, ← ha', ← Nat.mul_mod]

private theorem feMul_congr {a a' b b' : Nat} (ha : a % p25519 = a') (hb : b % p25519 = b') :
    feMul a b = feMul a' b' := by
  have ha' : a' % p25519 = a' := by rw [← ha, Nat.mod_mod]
  have hb' : b' % p25519 = b' := by rw [← hb, Nat.mod_mod]
  unfold feMul; rw [Nat.mul_mod, ha, hb, ← ha', ← hb', ← Nat.mul_mod]

private theorem feSub_congr {a a' b b' : Nat} (ha : a % p25519 = a') (hb : b % p25519 = b') :
    feSub a b = feSub a' b' := by
  have ha' : a' % p25519 = a' := by rw [← ha, Nat.mod_mod]
  have hb' : b' % p25519 = b' := by rw [← hb, Nat.mod_mod]
  have hPos : 0 < p25519 := by decide
  unfold feSub
  rw [Nat.add_sub_assoc (Nat.le_of_lt (Nat.mod_lt b hPos)),
      Nat.add_sub_assoc (Nat.le_of_lt (Nat.mod_lt b' hPos)),
      Nat.add_mod a, Nat.add_mod a', ha, hb, ha', hb']

private theorem feAdd_congr {a a' b b' : Nat} (ha : a % p25519 = a') (hb : b % p25519 = b') :
    feAdd a b = feAdd a' b' := by
  have ha' : a' % p25519 = a' := by rw [← ha, Nat.mod_mod]
  have hb' : b' % p25519 = b' := by rw [← hb, Nat.mod_mod]
  unfold feAdd; rw [Nat.add_mod, ha, hb, ← ha', ← hb', ← Nat.add_mod]

private theorem feNeg_congr {a a' : Nat} (h : a % p25519 = a') : feNeg a = feNeg a' :=
  feSub_congr (by decide) h

private theorem fePow252m3_congr {a a' : Nat} (h : a % p25519 = a') :
    fePow252m3 a = fePow252m3 a' := by
  have ha' : a' % p25519 = a' := by rw [← h, Nat.mod_mod]
  rw [fePow252m3_eq_pow, fePow252m3_eq_pow, fePowMod_eq_pow, fePowMod_eq_pow,
      Nat.pow_mod, h, ← ha', ← Nat.pow_mod]

private def roOneW : Nat → BitVec 32 := fun i => boot0U32At (RODATA_FE2625_ONE_OFF + 4 * i)
private def roDW : Nat → BitVec 32 := fun i => boot0U32At (RODATA_EDWARDS_D_OFF + 4 * i)
private def roIW : Nat → BitVec 32 := fun i => boot0U32At (RODATA_SQRT_M1_OFF + 4 * i)

private theorem roOne_valid : (CryptoRegionV2.word 0x6001_6830#32 10 roOneW).Valid :=
  ⟨by decide, by decide⟩
private theorem roD_valid : (CryptoRegionV2.word 0x6001_6920#32 10 roDW).Valid :=
  ⟨by decide, by decide⟩
private theorem roI_valid : (CryptoRegionV2.word 0x6001_6948#32 10 roIW).Valid :=
  ⟨by decide, by decide⟩
private theorem roOneW_val : feVal roOneW % p25519 = 1 := by
  unfold roOneW; rw [rodata_one_val]; decide
private theorem roDW_val : feVal roDW % p25519 = edD := by
  have h : feVal roDW = edD := rodata_d_val
  rw [h]; exact Nat.mod_eq_of_lt (by decide)
private theorem roIW_val : feVal roIW % p25519 = edSqrtM1 := by
  have h : feVal roIW = edSqrtM1 := rodata_sqrt_m1_val
  rw [h]; exact Nat.mod_eq_of_lt (by decide)


/-! ## 3. Phase 1 (`0x6001_13a8..0x6001_140c`): `Y^2`, `u = Y^2 - 1`, `v = d*Y^2 + 1` -/

private theorem decompress_phase1 {env : MmioEnv 32} {st0 s : MmioState 32}
    {spBase : BitVec 32} {y : Nat} {c1 : CurveCal12}
    {calW s88 s128 yW s288 s372 s412 : Nat → BitVec 32} (fr : Mem 32 → Prop)
    (hSpAl : spBase.toNat % 4 = 0) (hSpWrap : spBase.toNat + 2448 < 2 ^ 32)
    (hYT : Fe2625TightBound (fun i => yW i.val)) (hYVal : feVal yW % p25519 = y)
    (hAt : CurveAt env st0 s 0x600113a8#32 (spBase + 1712#32) c1
      ((CryptoRegionV2.word spBase 428 calW).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 88#32) 10 s88).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 128#32) 10 s128).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 248#32) 10 yW).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 288#32) 10 s288).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 372#32) 10 s372).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 412#32) 10 s412).asSep ⋆
       (CryptoRegionV2.word 0x6001_6830#32 10 roOneW).asSep ⋆
       (CryptoRegionV2.word 0x6001_6920#32 10 roDW).asSep ⋆ fr)) :
    let spF := spBase + 1712#32
    let c4 : CurveCal12 :=
      { c1 with s0 := 0x6001_6830#32 + 40#32, s1 := spF + 412#32 + 40#32 }
    ∃ (s' : MmioState 32) (calW' s88' s128' y2W uW vW : Nat → BitVec 32),
      CurveAt env st0 s' 0x6001140c#32 spF c4
        ((CryptoRegionV2.word spBase 428 calW').asSep ⋆
         (CryptoRegionV2.word (spF + 88#32) 10 s88').asSep ⋆
         (CryptoRegionV2.word (spF + 128#32) 10 s128').asSep ⋆
         (CryptoRegionV2.word (spF + 248#32) 10 yW).asSep ⋆
         (CryptoRegionV2.word (spF + 288#32) 10 y2W).asSep ⋆
         (CryptoRegionV2.word (spF + 372#32) 10 uW).asSep ⋆
         (CryptoRegionV2.word (spF + 412#32) 10 vW).asSep ⋆
         (CryptoRegionV2.word 0x6001_6830#32 10 roOneW).asSep ⋆
         (CryptoRegionV2.word 0x6001_6920#32 10 roDW).asSep ⋆ fr) ∧
      feVal uW % p25519 = feSub (feSqr y) 1 ∧ Fe2625TightBound (fun i => uW i.val) ∧
      feVal vW % p25519 = feAdd (feMul edD (feSqr y)) 1 ∧ Fe2625Bnd (2 ^ 27) vW := by
  intro spF c4
  have hVC : (CryptoRegionV2.word spBase 428 calW).Valid := ⟨hSpAl, by omega⟩
  have hS88 := slot_valid hSpAl hSpWrap 88 20 s88 (by decide) (by decide)
  have hS248 := slot_valid hSpAl hSpWrap 248 10 yW (by decide) (by decide)
  have hS288 := slot_valid hSpAl hSpWrap 288 10 s288 (by decide) (by decide)
  have hS372 := slot_valid hSpAl hSpWrap 372 10 s372 (by decide) (by decide)
  have hS412 := slot_valid hSpAl hSpWrap 412 10 s412 (by decide) (by decide)
  let pCal0 := (CryptoRegionV2.word spBase 428 calW).asSep
  let p88 := (CryptoRegionV2.word (spF + 88#32) 10 s88).asSep
  let p128 := (CryptoRegionV2.word (spF + 128#32) 10 s128).asSep
  let pY := (CryptoRegionV2.word (spF + 248#32) 10 yW).asSep
  let p288 := (CryptoRegionV2.word (spF + 288#32) 10 s288).asSep
  let p372 := (CryptoRegionV2.word (spF + 372#32) 10 s372).asSep
  let p412 := (CryptoRegionV2.word (spF + 412#32) 10 s412).asSep
  let pOne := (CryptoRegionV2.word 0x6001_6830#32 10 roOneW).asSep
  let pD := (CryptoRegionV2.word 0x6001_6920#32 10 roDW).asSep
  -- 1. `y2 = Y^2` (`0x600113a8..0x600113c0`)
  obtain ⟨s1, calW1, y2W, s88', s128', hAt1, hY2Mod, hY2T⟩ :=
    dc_sq_red (p372 ⋆ p412 ⋆ pOne ⋆ pD ⋆ fr) tr_dec_s1 tr_dec_s2 chk_s1 chk_s2
      0x600113b4#32 0x600113c0#32 (spF + 88#32) (spF + 248#32) (spF + 288#32) (spF + 88#32)
      c1 c1 hVC hS288.1 hS248.1 hS88.1 (by decide) (by decide) (fe2625TightBound_lt27 hYT) hAt
      (by rw [show spF + 88#32 + 40#32 = spF + 128#32 by rw [BitVec.add_assoc]; rfl]
          change pCal0 ⋆ p88 ⋆ p128 ⋆ pY ⋆ p288 ⋆ p372 ⋆ p412 ⋆ pOne ⋆ pD ⋆ fr =
            pCal0 ⋆ p288 ⋆ pY ⋆ p88 ⋆ p128 ⋆ (p372 ⋆ p412 ⋆ pOne ⋆ pD ⋆ fr); ac_rfl)
      rfl rfl rfl rfl rfl (fun _ => rfl)
  rw [show spF + 88#32 + 40#32 = spF + 128#32 by rw [BitVec.add_assoc]; rfl] at hAt1
  have hY2Eq : feVal y2W % p25519 = feSqr y := hY2Mod.trans (feSqr_congr hYVal)
  let pCal1 := (CryptoRegionV2.word spBase 428 calW1).asSep
  let pY2 := (CryptoRegionV2.word (spF + 288#32) 10 y2W).asSep
  let p88' := (CryptoRegionV2.word (spF + 88#32) 10 s88').asSep
  let p128' := (CryptoRegionV2.word (spF + 128#32) 10 s128').asSep
  -- 2. `memcpy(sp+372, sp+288, 40)` (`0x600113c0..0x600113d0`)
  obtain ⟨s2, calW2, hAt2⟩ :=
    dc_memcpy (pY ⋆ p88' ⋆ p128' ⋆ p412 ⋆ pOne ⋆ pD ⋆ fr) tr_dec_s3 chk_s3
      0x600113d0#32 (spF + 372#32) (spF + 288#32) c1 hSpAl (by omega)
      hS372.2.1 hS372.2.2 hS288.2.1 hS288.2.2 (by decide) hAt1 rfl
      (by change pCal1 ⋆ pY2 ⋆ pY ⋆ p88' ⋆ p128' ⋆ (p372 ⋆ p412 ⋆ pOne ⋆ pD ⋆ fr) =
            pCal1 ⋆ p372 ⋆ pY2 ⋆ (pY ⋆ p88' ⋆ p128' ⋆ p412 ⋆ pOne ⋆ pD ⋆ fr); ac_rfl)
      rfl rfl rfl
  -- 3. `u = y2 - 1` (`0x600113d0..0x600113e4`)
  let c2 : CurveCal12 := { c1 with s0 := 0x6001_6830#32 }
  let pCal2 := (CryptoRegionV2.word spBase 428 calW2).asSep
  let pU0 := (CryptoRegionV2.word (spF + 372#32) 10 y2W).asSep
  obtain ⟨s3, calW3, uW, hAt3, hUMod, hUT⟩ :=
    dc_sub_assign (pY2 ⋆ pY ⋆ p88' ⋆ p128' ⋆ p412 ⋆ pD ⋆ fr) tr_dec_s4 chk_s4
      0x600113e4#32 (spF + 372#32) (0#32 + 0x6001_6830#32) c2 hSpAl (by omega)
      ⟨hS372.1.1, hS372.1.2⟩ hS372.2.2 roOne_valid (by decide)
      (fe2625TightBound_lt27 hY2T) (fe2625TightBound_lt27 rodata_one_tight) hAt2
      (by change pCal2 ⋆ pU0 ⋆ pY2 ⋆ (pY ⋆ p88' ⋆ p128' ⋆ p412 ⋆ pOne ⋆ pD ⋆ fr) =
            pCal2 ⋆ pU0 ⋆ pOne ⋆ (pY2 ⋆ pY ⋆ p88' ⋆ p128' ⋆ p412 ⋆ pD ⋆ fr); ac_rfl)
      rfl (BitVec.zero_add _) rfl
  have hUEq : feVal uW % p25519 = feSub (feSqr y) 1 := hUMod.trans (feSub_congr hY2Eq roOneW_val)
  -- 4. `dy2 = y2 * d` (`0x600113e4..0x600113fa`)
  let c3 : CurveCal12 := { c2 with s1 := spF + 412#32 }
  let pCal3 := (CryptoRegionV2.word spBase 428 calW3).asSep
  let pU := (CryptoRegionV2.word (spF + 372#32) 10 uW).asSep
  obtain ⟨s4, calW4, dy2W, hAt4, hDy2Mod, hDy2T⟩ :=
    dc_mul (pU ⋆ pOne ⋆ pY ⋆ p88' ⋆ p128' ⋆ fr) tr_dec_s5 chk_s5
      0x600113fa#32 (spF + 412#32) (spF + 288#32) 0x6001_6920#32 c3 ⟨hSpAl, by omega⟩
      hS412.1 ⟨hS288.1.1, hS288.1.2⟩ roD_valid (by decide)
      (fe2625TightBound_lt27 hY2T) (fe2625TightBound_lt27 rodata_d_tight) hAt3 rfl
      (by change pCal3 ⋆ pU ⋆ pOne ⋆ (pY2 ⋆ pY ⋆ p88' ⋆ p128' ⋆ p412 ⋆ pD ⋆ fr) =
            pCal3 ⋆ p412 ⋆ pY2 ⋆ pD ⋆ (pU ⋆ pOne ⋆ pY ⋆ p88' ⋆ p128' ⋆ fr); ac_rfl)
      rfl rfl rfl rfl
  have hDy2Eq : feVal dy2W % p25519 = feMul edD (feSqr y) := by
    rw [hDy2Mod, feMul_congr hY2Eq roDW_val]; unfold feMul; rw [Nat.mul_comm]
  -- 5. `v = dy2 + 1` (`0x600113fa..0x6001140c`, 10-limb `add10` loop!)
  let pCal4 := (CryptoRegionV2.word spBase 428 calW4).asSep
  let pDy2 := (CryptoRegionV2.word (spF + 412#32) 10 dy2W).asSep
  let frAdd := pCal4 ⋆ pY2 ⋆ pD ⋆ pU ⋆ pY ⋆ p88' ⋆ p128' ⋆ fr
  have hMF4 : pCal4 ⋆ pDy2 ⋆ pY2 ⋆ pD ⋆ (pU ⋆ pOne ⋆ pY ⋆ p88' ⋆ p128' ⋆ fr) =
      pDy2 ⋆ pOne ⋆ frAdd := by dsimp only [frAdd]; ac_rfl
  obtain ⟨s5, _, hAt5, hR5, hO5⟩ :=
    aluStep_curveAt tr_dec_s6 chk_s6
      (fun r => ((r.get .s1).eval, (r.get .s0).eval, (r.get .a0).eval))
      0x600113fc#32 spF c3 (spF + 412#32, 0x6001_6830#32, spF + 452#32)
      (hAt4.reframe hMF4) rfl
  obtain ⟨s6, hBLp, hLLp, hPc6, hS1_6, hS0_6, hRLp, hM6⟩ :=
    fe2625_add10_loop_sound env 0x600113fc#32 .s1 .s0 .a0 .a1 .a2
      (by decide) chk_addl dec_bne_1408 (by decide) (by decide) s5 frAdd
      (spF + 412#32) 0x6001_6830#32 dy2W roOneW hAt5.2.2.1
      ((hR5 .s1).trans (congrArg Prod.fst hO5))
      ((hR5 .s0).trans (congrArg (fun x => x.2.1) hO5))
      (((hR5 .a0).trans (congrArg (fun x => x.2.2) hO5)).trans (by rw [BitVec.add_assoc spF]; rfl))
      ⟨hS412.1.1, hS412.1.2⟩ roOne_valid hAt5.2.2.2.2.2
  let vW : Nat → BitVec 32 := fun i => if i < 10 then roOneW i + dy2W i else dy2W i
  have hAdd := feVal_add_limbs roOneW dy2W rodata_one_bnd (fe2625TightBound_lt26 hDy2T) (by decide)
  have hVEq : feVal vW % p25519 = feAdd (feMul edD (feSqr y)) 1 := by
    rw [feVal_congr vW (fun i => roOneW i + dy2W i) (fun i hi => by dsimp only [vW]; simp [hi]),
        hAdd.2, Nat.add_comm]
    exact feAdd_congr hDy2Eq roOneW_val
  have hVBnd : Fe2625Bnd (2 ^ 27) vW := fun i hi => by
    dsimp only [vW]; simp only [hi, ↓reduceIte]; exact hAdd.1 i hi
  have hCal6 : cal12OfRf s6.mach.data.regs = c4 := by
    have hC5 := hAt5.2.2.2.2.1
    have hK : ∀ r : Reg, r ≠ .s1 → r ≠ .s0 → r ≠ .a1 → r ≠ .a2 →
        s6.mach.data.regs.get r = s5.mach.data.regs.get r := hRLp
    exact CurveCal12.ext hS0_6 hS1_6
      ((hK .s2 (by decide) (by decide) (by decide) (by decide)).trans (congrArg CurveCal12.s2 hC5))
      ((hK .s3 (by decide) (by decide) (by decide) (by decide)).trans (congrArg CurveCal12.s3 hC5))
      ((hK .s4 (by decide) (by decide) (by decide) (by decide)).trans (congrArg CurveCal12.s4 hC5))
      ((hK .s5 (by decide) (by decide) (by decide) (by decide)).trans (congrArg CurveCal12.s5 hC5))
      ((hK .s6 (by decide) (by decide) (by decide) (by decide)).trans (congrArg CurveCal12.s6 hC5))
      ((hK .s7 (by decide) (by decide) (by decide) (by decide)).trans (congrArg CurveCal12.s7 hC5))
      ((hK .s8 (by decide) (by decide) (by decide) (by decide)).trans (congrArg CurveCal12.s8 hC5))
      ((hK .s9 (by decide) (by decide) (by decide) (by decide)).trans (congrArg CurveCal12.s9 hC5))
      ((hK .s10 (by decide) (by decide) (by decide) (by decide)).trans
        (congrArg CurveCal12.s10 hC5))
      ((hK .s11 (by decide) (by decide) (by decide) (by decide)).trans
        (congrArg CurveCal12.s11 hC5))
  rcases hAt5.1 with ⟨_, hB5⟩
  let pV := (CryptoRegionV2.word (spF + 412#32) 10 vW).asSep
  refine ⟨s6, calW4, s88', s128', y2W, uW, vW,
    ⟨⟨_, hB5.trans hBLp⟩, hLLp.trans hAt5.2.1, hPc6,
      (hRLp .sp (by decide) (by decide) (by decide) (by decide)).trans hAt5.2.2.2.1, hCal6, ?_⟩,
    hUEq, hUT, hVEq, hVBnd⟩
  change s6.mach.data.dmem =⋆ pV ⋆ pOne ⋆ frAdd at hM6
  change s6.mach.data.dmem =⋆ pCal4 ⋆ p88' ⋆ p128' ⋆ pY ⋆ pY2 ⋆ pU ⋆ pV ⋆ pOne ⋆ pD ⋆ fr
  exact sep_ac (by dsimp only [frAdd]; ac_rfl) hM6


/-! ## 4. Phase 2 (`0x6001_140c..0x6001_14e0`): `v3, v7, uv3, uv7, cand, check = v * cand^2` -/

private theorem decompress_phase2 {env : MmioEnv 32} {st0 s : MmioState 32}
    {spBase : BitVec 32} {y : Nat} {c4 : CurveCal12}
    {calW s88 s128 s328 uW vW s452 s492 s532 s572 s612 s652 : Nat → BitVec 32}
    (fr : Mem 32 → Prop)
    (hSpAl : spBase.toNat % 4 = 0) (hSpWrap : spBase.toNat + 2448 < 2 ^ 32)
    (hUVal : feVal uW % p25519 = feSub (feSqr y) 1) (hUT : Fe2625TightBound (fun i => uW i.val))
    (hVVal : feVal vW % p25519 = feAdd (feMul edD (feSqr y)) 1) (hVBnd : Fe2625Bnd (2 ^ 27) vW)
    (hAt : CurveAt env st0 s 0x6001140c#32 (spBase + 1712#32) c4
      ((CryptoRegionV2.word spBase 428 calW).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 88#32) 10 s88).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 128#32) 10 s128).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 328#32) 10 s328).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 372#32) 10 uW).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 412#32) 10 vW).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 452#32) 10 s452).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 492#32) 10 s492).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 532#32) 10 s532).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 572#32) 10 s572).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 612#32) 10 s612).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 652#32) 10 s652).asSep ⋆ fr)) :
    let spF := spBase + 1712#32
    let v := feAdd (feMul edD (feSqr y)) 1
    let cand := dalekDecompressCand y
    ∃ (s' : MmioState 32)
      (calW' s88' s128' s328' s452' s492' candW chkW s612' s652' : Nat → BitVec 32),
      CurveAt env st0 s' 0x600114e0#32 spF c4
        ((CryptoRegionV2.word spBase 428 calW').asSep ⋆
         (CryptoRegionV2.word (spF + 88#32) 10 s88').asSep ⋆
         (CryptoRegionV2.word (spF + 128#32) 10 s128').asSep ⋆
         (CryptoRegionV2.word (spF + 328#32) 10 s328').asSep ⋆
         (CryptoRegionV2.word (spF + 372#32) 10 uW).asSep ⋆
         (CryptoRegionV2.word (spF + 412#32) 10 vW).asSep ⋆
         (CryptoRegionV2.word (spF + 452#32) 10 s452').asSep ⋆
         (CryptoRegionV2.word (spF + 492#32) 10 s492').asSep ⋆
         (CryptoRegionV2.word (spF + 532#32) 10 candW).asSep ⋆
         (CryptoRegionV2.word (spF + 572#32) 10 chkW).asSep ⋆
         (CryptoRegionV2.word (spF + 612#32) 10 s612').asSep ⋆
         (CryptoRegionV2.word (spF + 652#32) 10 s652').asSep ⋆ fr) ∧
      feVal candW % p25519 = cand ∧ Fe2625TightBound (fun i => candW i.val) ∧
      feVal chkW % p25519 = feMul v (feSqr cand) ∧ Fe2625TightBound (fun i => chkW i.val) := by
  intro spF v cand
  let u := feSub (feSqr y) 1
  have h88_40 : spF + 88#32 + 40#32 = spF + 128#32 := by rw [BitVec.add_assoc]; rfl
  have hS88_20 := slot_valid hSpAl hSpWrap 88 20 s88 (by decide) (by decide)
  have hS88 := slot_valid hSpAl hSpWrap 88 10 s88 (by decide) (by decide)
  have hS328 := slot_valid hSpAl hSpWrap 328 10 s328 (by decide) (by decide)
  have hS372 := slot_valid hSpAl hSpWrap 372 10 uW (by decide) (by decide)
  have hS412 := slot_valid hSpAl hSpWrap 412 10 vW (by decide) (by decide)
  have hS452 := slot_valid hSpAl hSpWrap 452 10 s452 (by decide) (by decide)
  have hS492 := slot_valid hSpAl hSpWrap 492 10 s492 (by decide) (by decide)
  have hS532 := slot_valid hSpAl hSpWrap 532 10 s532 (by decide) (by decide)
  have hS572 := slot_valid hSpAl hSpWrap 572 10 s572 (by decide) (by decide)
  have hS612 := slot_valid hSpAl hSpWrap 612 10 s612 (by decide) (by decide)
  have hS652 := slot_valid hSpAl hSpWrap 652 10 s652 (by decide) (by decide)
  let pU := (CryptoRegionV2.word (spF + 372#32) 10 uW).asSep
  let pV := (CryptoRegionV2.word (spF + 412#32) 10 vW).asSep
  let p452i := (CryptoRegionV2.word (spF + 452#32) 10 s452).asSep
  let p492i := (CryptoRegionV2.word (spF + 492#32) 10 s492).asSep
  let p532i := (CryptoRegionV2.word (spF + 532#32) 10 s532).asSep
  let p572i := (CryptoRegionV2.word (spF + 572#32) 10 s572).asSep
  let p612i := (CryptoRegionV2.word (spF + 612#32) 10 s612).asSep
  let p652i := (CryptoRegionV2.word (spF + 652#32) 10 s652).asSep
  -- 1. `v2 = v^2` at `s328`
  obtain ⟨s1, calW1, v2W, s88_1, s128_1, hAt1, hV2Mod, hV2T⟩ :=
    dc_sq_red (pU ⋆ p452i ⋆ p492i ⋆ p532i ⋆ p572i ⋆ p612i ⋆ p652i ⋆ fr)
      tr_dec_p2_1 tr_dec_p2_2 chk_p2_1 chk_p2_2 0x60011418#32 0x60011424#32
      (spF + 88#32) (spF + 412#32) (spF + 328#32) (spF + 88#32) c4 c4 ⟨hSpAl, by omega⟩
      hS328.1 hS412.1 hS88_20.1 (by decide) (by decide) hVBnd hAt
      (by rw [h88_40]
          let pCal0 := (CryptoRegionV2.word spBase 428 calW).asSep
          let p88 := (CryptoRegionV2.word (spF + 88#32) 10 s88).asSep
          let p128 := (CryptoRegionV2.word (spF + 128#32) 10 s128).asSep
          let p328 := (CryptoRegionV2.word (spF + 328#32) 10 s328).asSep
          change pCal0 ⋆ p88 ⋆ p128 ⋆ p328 ⋆ pU ⋆ pV ⋆ p452i ⋆ p492i ⋆ p532i ⋆ p572i ⋆ p612i ⋆
            p652i ⋆ fr = pCal0 ⋆ p328 ⋆ pV ⋆ p88 ⋆ p128 ⋆
            (pU ⋆ p452i ⋆ p492i ⋆ p532i ⋆ p572i ⋆ p612i ⋆ p652i ⋆ fr); ac_rfl)
      rfl rfl rfl rfl rfl (fun _ => rfl)
  rw [h88_40] at hAt1
  have hV2Eq : feVal v2W % p25519 = feSqr v := hV2Mod.trans (feSqr_congr hVVal)
  -- 2. `v3 = v2 * v` at `s452`
  let pV2 := (CryptoRegionV2.word (spF + 328#32) 10 v2W).asSep
  let p88_1 := (CryptoRegionV2.word (spF + 88#32) 10 s88_1).asSep
  let p128_1 := (CryptoRegionV2.word (spF + 128#32) 10 s128_1).asSep
  obtain ⟨s2, calW2, v3W, hAt2, hV3Mod, hV3T⟩ :=
    dc_mul (p88_1 ⋆ p128_1 ⋆ pU ⋆ p492i ⋆ p532i ⋆ p572i ⋆ p612i ⋆ p652i ⋆ fr)
      tr_dec_p2_3 chk_p2_3 0x60011432#32 (spF + 452#32) (spF + 328#32) (spF + 412#32) c4
      ⟨hSpAl, by omega⟩ hS452.1 ⟨hS328.1.1, hS328.1.2⟩ hS412.1 (by decide)
      (fe2625TightBound_lt27 hV2T) hVBnd hAt1 rfl
      (by let pC := (CryptoRegionV2.word spBase 428 calW1).asSep
          change pC ⋆ pV2 ⋆ pV ⋆ p88_1 ⋆ p128_1 ⋆
            (pU ⋆ p452i ⋆ p492i ⋆ p532i ⋆ p572i ⋆ p612i ⋆ p652i ⋆ fr) =
            pC ⋆ p452i ⋆ pV2 ⋆ pV ⋆ (p88_1 ⋆ p128_1 ⋆ pU ⋆ p492i ⋆ p532i ⋆ p572i ⋆ p612i ⋆
            p652i ⋆ fr); ac_rfl)
      rfl rfl rfl rfl
  have hV3Eq : feVal v3W % p25519 = feMul (feSqr v) v := hV3Mod.trans (feMul_congr hV2Eq hVVal)
  -- 3. `v6 = v3^2` at `s328`
  let pV3 := (CryptoRegionV2.word (spF + 452#32) 10 v3W).asSep
  obtain ⟨s3, calW3, v6W, s88_3, s128_3, hAt3, hV6Mod, hV6T⟩ :=
    dc_sq_red (pV ⋆ pU ⋆ p492i ⋆ p532i ⋆ p572i ⋆ p612i ⋆ p652i ⋆ fr)
      tr_dec_p2_4 tr_dec_p2_5 chk_p2_4 chk_p2_5 0x6001143e#32 0x6001144a#32
      (spF + 88#32) (spF + 452#32) (spF + 328#32) (spF + 88#32) c4 c4 ⟨hSpAl, by omega⟩
      ⟨hS328.1.1, hS328.1.2⟩ ⟨hS452.1.1, hS452.1.2⟩ ⟨hS88_20.1.1, hS88_20.1.2⟩
      (by decide) (by decide) (fe2625TightBound_lt27 hV3T) hAt2
      (by rw [h88_40]; let pC := (CryptoRegionV2.word spBase 428 calW2).asSep
          change pC ⋆ pV3 ⋆ pV2 ⋆ pV ⋆ (p88_1 ⋆ p128_1 ⋆ pU ⋆ p492i ⋆ p532i ⋆ p572i ⋆ p612i ⋆
            p652i ⋆ fr) = pC ⋆ pV2 ⋆ pV3 ⋆ p88_1 ⋆ p128_1 ⋆
            (pV ⋆ pU ⋆ p492i ⋆ p532i ⋆ p572i ⋆ p612i ⋆ p652i ⋆ fr); ac_rfl)
      rfl rfl rfl rfl rfl (fun _ => rfl)
  rw [h88_40] at hAt3
  have hV6Eq : feVal v6W % p25519 = feSqr (feMul (feSqr v) v) := hV6Mod.trans (feSqr_congr hV3Eq)
  -- 4. `v7 = v6 * v` at `s492`
  let pV6 := (CryptoRegionV2.word (spF + 328#32) 10 v6W).asSep
  let p88_3 := (CryptoRegionV2.word (spF + 88#32) 10 s88_3).asSep
  let p128_3 := (CryptoRegionV2.word (spF + 128#32) 10 s128_3).asSep
  obtain ⟨s4, calW4, v7W, hAt4, hV7Mod, hV7T⟩ :=
    dc_mul (pV3 ⋆ p88_3 ⋆ p128_3 ⋆ pU ⋆ p532i ⋆ p572i ⋆ p612i ⋆ p652i ⋆ fr)
      tr_dec_p2_6 chk_p2_6 0x60011458#32 (spF + 492#32) (spF + 328#32) (spF + 412#32) c4
      ⟨hSpAl, by omega⟩ hS492.1 ⟨hS328.1.1, hS328.1.2⟩ hS412.1 (by decide)
      (fe2625TightBound_lt27 hV6T) hVBnd hAt3 rfl
      (by let pC := (CryptoRegionV2.word spBase 428 calW3).asSep
          change pC ⋆ pV6 ⋆ pV3 ⋆ p88_3 ⋆ p128_3 ⋆
            (pV ⋆ pU ⋆ p492i ⋆ p532i ⋆ p572i ⋆ p612i ⋆ p652i ⋆ fr) =
            pC ⋆ p492i ⋆ pV6 ⋆ pV ⋆ (pV3 ⋆ p88_3 ⋆ p128_3 ⋆ pU ⋆ p532i ⋆ p572i ⋆ p612i ⋆
            p652i ⋆ fr); ac_rfl)
      rfl rfl rfl rfl
  have hV7Eq : feVal v7W % p25519 = feMul (feSqr (feMul (feSqr v) v)) v :=
    hV7Mod.trans (feMul_congr hV6Eq hVVal)
  -- 5. `uv3 = u * v3` at `s572`
  let pV7 := (CryptoRegionV2.word (spF + 492#32) 10 v7W).asSep
  obtain ⟨s5, calW5, uv3W, hAt5, hUv3Mod, hUv3T⟩ :=
    dc_mul (pV7 ⋆ pV6 ⋆ pV ⋆ p88_3 ⋆ p128_3 ⋆ p532i ⋆ p612i ⋆ p652i ⋆ fr)
      tr_dec_p2_7 chk_p2_7 0x60011466#32 (spF + 572#32) (spF + 372#32) (spF + 452#32) c4
      ⟨hSpAl, by omega⟩ hS572.1 hS372.1 ⟨hS452.1.1, hS452.1.2⟩ (by decide)
      (fe2625TightBound_lt27 hUT) (fe2625TightBound_lt27 hV3T) hAt4 rfl
      (by let pC := (CryptoRegionV2.word spBase 428 calW4).asSep
          change pC ⋆ pV7 ⋆ pV6 ⋆ pV ⋆ (pV3 ⋆ p88_3 ⋆ p128_3 ⋆ pU ⋆ p532i ⋆ p572i ⋆ p612i ⋆
            p652i ⋆ fr) = pC ⋆ p572i ⋆ pU ⋆ pV3 ⋆ (pV7 ⋆ pV6 ⋆ pV ⋆ p88_3 ⋆ p128_3 ⋆ p532i ⋆
            p612i ⋆ p652i ⋆ fr); ac_rfl)
      rfl rfl rfl rfl
  have hUv3Eq : feVal uv3W % p25519 = feMul u (feMul (feSqr v) v) :=
    hUv3Mod.trans (feMul_congr hUVal hV3Eq)
  -- 6. `uv7 = u * v7` at `s652`
  let pUv3 := (CryptoRegionV2.word (spF + 572#32) 10 uv3W).asSep
  obtain ⟨s6, calW6, uv7W, hAt6, hUv7Mod, hUv7T⟩ :=
    dc_mul (pUv3 ⋆ pV3 ⋆ pV6 ⋆ pV ⋆ p88_3 ⋆ p128_3 ⋆ p532i ⋆ p612i ⋆ fr)
      tr_dec_p2_8 chk_p2_8 0x60011474#32 (spF + 652#32) (spF + 372#32) (spF + 492#32) c4
      ⟨hSpAl, by omega⟩ hS652.1 hS372.1 ⟨hS492.1.1, hS492.1.2⟩ (by decide)
      (fe2625TightBound_lt27 hUT) (fe2625TightBound_lt27 hV7T) hAt5 rfl
      (by let pC := (CryptoRegionV2.word spBase 428 calW5).asSep
          change pC ⋆ pUv3 ⋆ pU ⋆ pV3 ⋆ (pV7 ⋆ pV6 ⋆ pV ⋆ p88_3 ⋆ p128_3 ⋆ p532i ⋆ p612i ⋆
            p652i ⋆ fr) = pC ⋆ p652i ⋆ pU ⋆ pV7 ⋆ (pUv3 ⋆ pV3 ⋆ pV6 ⋆ pV ⋆ p88_3 ⋆ p128_3 ⋆
            p532i ⋆ p612i ⋆ fr); ac_rfl)
      rfl rfl rfl rfl
  have hUv7Eq : feVal uv7W % p25519 = feMul u (feMul (feSqr (feMul (feSqr v) v)) v) :=
    hUv7Mod.trans (feMul_congr hUVal hV7Eq)
  -- 7. `pow22501(uv7)` at `s88`/`s128`
  let pUv7 := (CryptoRegionV2.word (spF + 652#32) 10 uv7W).asSep
  obtain ⟨s7, calW7, p250W, s128_7, hAt7, hP250Mod, hP250T⟩ :=
    dc_pow22501 (pU ⋆ pV7 ⋆ pUv3 ⋆ pV3 ⋆ pV6 ⋆ pV ⋆ p532i ⋆ p612i ⋆ fr)
      tr_dec_p2_9 chk_p2_9 0x60011480#32 (spF + 88#32) (spF + 652#32) c4
      ⟨hSpAl, by omega⟩ hS88_20.2.1 hS88_20.2.2 ⟨hS652.1.1, hS652.1.2⟩ hUv7T (by decide) hAt6
      (by rw [h88_40]; let pC := (CryptoRegionV2.word spBase 428 calW6).asSep
          change pC ⋆ pUv7 ⋆ pU ⋆ pV7 ⋆ (pUv3 ⋆ pV3 ⋆ pV6 ⋆ pV ⋆ p88_3 ⋆ p128_3 ⋆ p532i ⋆
            p612i ⋆ fr) = pC ⋆ p88_3 ⋆ p128_3 ⋆ pUv7 ⋆ (pU ⋆ pV7 ⋆ pUv3 ⋆ pV3 ⋆ pV6 ⋆ pV ⋆
            p532i ⋆ p612i ⋆ fr); ac_rfl)
      rfl rfl rfl
  rw [h88_40] at hAt7
  -- 8. `memcpy(s328, s88, 40)`
  let pP250 := (CryptoRegionV2.word (spF + 88#32) 10 p250W).asSep
  let p128_7 := (CryptoRegionV2.word (spF + 128#32) 10 s128_7).asSep
  obtain ⟨s8, calW8, hAt8⟩ :=
    dc_memcpy (p128_7 ⋆ pUv7 ⋆ pU ⋆ pV7 ⋆ pUv3 ⋆ pV3 ⋆ pV ⋆ p532i ⋆ p612i ⋆ fr)
      tr_dec_p2_10 chk_p2_10 0x60011490#32 (spF + 328#32) (spF + 88#32) c4
      hSpAl (by omega) hS328.2.1 hS328.2.2 hS88.2.1 hS88.2.2 (by decide) hAt7 rfl
      (by let pC := (CryptoRegionV2.word spBase 428 calW7).asSep
          change pC ⋆ pP250 ⋆ p128_7 ⋆ pUv7 ⋆ (pU ⋆ pV7 ⋆ pUv3 ⋆ pV3 ⋆ pV6 ⋆ pV ⋆ p532i ⋆
            p612i ⋆ fr) = pC ⋆ pV6 ⋆ pP250 ⋆ (p128_7 ⋆ pUv7 ⋆ pU ⋆ pV7 ⋆ pUv3 ⋆ pV3 ⋆ pV ⋆
            p532i ⋆ p612i ⋆ fr); ac_rfl)
      rfl rfl rfl
  -- 9. `pow2k(s88, s328, 2)`
  let pP250c := (CryptoRegionV2.word (spF + 328#32) 10 p250W).asSep
  obtain ⟨s9, calW9, p2kW, hAt9, hP2kMod, hP2kT⟩ :=
    dc_pow2k (p128_7 ⋆ pUv7 ⋆ pU ⋆ pV7 ⋆ pUv3 ⋆ pV3 ⋆ pV ⋆ p532i ⋆ p612i ⋆ fr)
      tr_dec_p2_11 chk_p2_11 0x6001149e#32 (spF + 88#32) (spF + 328#32) c4
      ⟨hSpAl, by omega⟩ hS88.2.1 hS88.2.2 ⟨hS328.1.1, hS328.1.2⟩ hP250T (by decide) hAt8
      (by let pC := (CryptoRegionV2.word spBase 428 calW8).asSep
          change pC ⋆ pP250c ⋆ pP250 ⋆ (p128_7 ⋆ pUv7 ⋆ pU ⋆ pV7 ⋆ pUv3 ⋆ pV3 ⋆ pV ⋆ p532i ⋆
            p612i ⋆ fr) = pC ⋆ pP250 ⋆ pP250c ⋆ (p128_7 ⋆ pUv7 ⋆ pU ⋆ pV7 ⋆ pUv3 ⋆ pV3 ⋆ pV ⋆
            p532i ⋆ p612i ⋆ fr); ac_rfl)
      rfl rfl rfl
  -- 10. `pow = uv7 * p2k` at `s612` (`fePow252m3 uv7`)
  let pP2k := (CryptoRegionV2.word (spF + 88#32) 10 p2kW).asSep
  obtain ⟨s10, calW10, powW, hAt10, hPowMod, hPowT⟩ :=
    dc_mul (pP250c ⋆ p128_7 ⋆ pU ⋆ pV7 ⋆ pUv3 ⋆ pV3 ⋆ pV ⋆ p532i ⋆ fr)
      tr_dec_p2_12 chk_p2_12 0x600114ac#32 (spF + 612#32) (spF + 652#32) (spF + 88#32) c4
      ⟨hSpAl, by omega⟩ hS612.1 ⟨hS652.1.1, hS652.1.2⟩ ⟨hS88.1.1, hS88.1.2⟩ (by decide)
      (fe2625TightBound_lt27 hUv7T) (fe2625TightBound_lt27 hP2kT) hAt9 rfl
      (by let pC := (CryptoRegionV2.word spBase 428 calW9).asSep
          change pC ⋆ pP2k ⋆ pP250c ⋆ (p128_7 ⋆ pUv7 ⋆ pU ⋆ pV7 ⋆ pUv3 ⋆ pV3 ⋆ pV ⋆ p532i ⋆
            p612i ⋆ fr) = pC ⋆ p612i ⋆ pUv7 ⋆ pP2k ⋆ (pP250c ⋆ p128_7 ⋆ pU ⋆ pV7 ⋆ pUv3 ⋆
            pV3 ⋆ pV ⋆ p532i ⋆ fr); ac_rfl)
      rfl rfl rfl rfl
  have hPowEq : feVal powW % p25519 =
      fePow252m3 (feMul u (feMul (feSqr (feMul (feSqr v) v)) v)) :=
    (fePow252m3_of_pow250m1_pow2k_mul (feVal uv7W) (feVal p250W) (feVal p2kW) (feVal powW)
      hP250Mod hP2kMod hPowMod).trans (fePow252m3_congr hUv7Eq)
  -- 11. `cand = uv3 * pow` at `s532`
  let pPow := (CryptoRegionV2.word (spF + 612#32) 10 powW).asSep
  obtain ⟨s11, calW11, candW, hAt11, hCandMod, hCandT⟩ :=
    dc_mul (pUv7 ⋆ pP2k ⋆ pP250c ⋆ p128_7 ⋆ pU ⋆ pV7 ⋆ pV3 ⋆ pV ⋆ fr)
      tr_dec_p2_13 chk_p2_13 0x600114ba#32 (spF + 532#32) (spF + 572#32) (spF + 612#32) c4
      ⟨hSpAl, by omega⟩ hS532.1 ⟨hS572.1.1, hS572.1.2⟩ ⟨hS612.1.1, hS612.1.2⟩ (by decide)
      (fe2625TightBound_lt27 hUv3T) (fe2625TightBound_lt27 hPowT) hAt10 rfl
      (by let pC := (CryptoRegionV2.word spBase 428 calW10).asSep
          change pC ⋆ pPow ⋆ pUv7 ⋆ pP2k ⋆ (pP250c ⋆ p128_7 ⋆ pU ⋆ pV7 ⋆ pUv3 ⋆ pV3 ⋆ pV ⋆
            p532i ⋆ fr) = pC ⋆ p532i ⋆ pUv3 ⋆ pPow ⋆ (pUv7 ⋆ pP2k ⋆ pP250c ⋆ p128_7 ⋆ pU ⋆
            pV7 ⋆ pV3 ⋆ pV ⋆ fr); ac_rfl)
      rfl rfl rfl rfl
  have hCandEq : feVal candW % p25519 = cand := hCandMod.trans (feMul_congr hUv3Eq hPowEq)
  -- 12. `cand2 = cand^2` at `s328`
  let pCand := (CryptoRegionV2.word (spF + 532#32) 10 candW).asSep
  obtain ⟨s12, calW12, cand2W, s88_12, s128_12, hAt12, hCand2Mod, hCand2T⟩ :=
    dc_sq_red (pUv3 ⋆ pPow ⋆ pUv7 ⋆ pU ⋆ pV7 ⋆ pV3 ⋆ pV ⋆ fr)
      tr_dec_p2_14 tr_dec_p2_15 chk_p2_14 chk_p2_15 0x600114c6#32 0x600114d2#32
      (spF + 88#32) (spF + 532#32) (spF + 328#32) (spF + 88#32) c4 c4 ⟨hSpAl, by omega⟩
      ⟨hS328.1.1, hS328.1.2⟩ ⟨hS532.1.1, hS532.1.2⟩ ⟨hS88_20.1.1, hS88_20.1.2⟩
      (by decide) (by decide) (fe2625TightBound_lt27 hCandT) hAt11
      (by rw [h88_40]; let pC := (CryptoRegionV2.word spBase 428 calW11).asSep
          change pC ⋆ pCand ⋆ pUv3 ⋆ pPow ⋆ (pUv7 ⋆ pP2k ⋆ pP250c ⋆ p128_7 ⋆ pU ⋆ pV7 ⋆ pV3 ⋆
            pV ⋆ fr) = pC ⋆ pP250c ⋆ pCand ⋆ pP2k ⋆ p128_7 ⋆
            (pUv3 ⋆ pPow ⋆ pUv7 ⋆ pU ⋆ pV7 ⋆ pV3 ⋆ pV ⋆ fr); ac_rfl)
      rfl rfl rfl rfl rfl (fun _ => rfl)
  rw [h88_40] at hAt12
  have hCand2Eq : feVal cand2W % p25519 = feSqr cand := hCand2Mod.trans (feSqr_congr hCandEq)
  -- 13. `check = v * cand^2` at `s572`
  let pCand2 := (CryptoRegionV2.word (spF + 328#32) 10 cand2W).asSep
  let p88_12 := (CryptoRegionV2.word (spF + 88#32) 10 s88_12).asSep
  let p128_12 := (CryptoRegionV2.word (spF + 128#32) 10 s128_12).asSep
  obtain ⟨s13, calW13, chkW, hAt13, hChkMod, hChkT⟩ :=
    dc_mul (pCand ⋆ p88_12 ⋆ p128_12 ⋆ pPow ⋆ pUv7 ⋆ pU ⋆ pV7 ⋆ pV3 ⋆ fr)
      tr_dec_p2_16 chk_p2_16 0x600114e0#32 (spF + 572#32) (spF + 412#32) (spF + 328#32) c4
      ⟨hSpAl, by omega⟩ ⟨hS572.1.1, hS572.1.2⟩ hS412.1 ⟨hS328.1.1, hS328.1.2⟩ (by decide)
      hVBnd (fe2625TightBound_lt27 hCand2T) hAt12 rfl
      (by let pC := (CryptoRegionV2.word spBase 428 calW12).asSep
          change pC ⋆ pCand2 ⋆ pCand ⋆ p88_12 ⋆ p128_12 ⋆
            (pUv3 ⋆ pPow ⋆ pUv7 ⋆ pU ⋆ pV7 ⋆ pV3 ⋆ pV ⋆ fr) =
            pC ⋆ pUv3 ⋆ pV ⋆ pCand2 ⋆ (pCand ⋆ p88_12 ⋆ p128_12 ⋆ pPow ⋆ pUv7 ⋆ pU ⋆ pV7 ⋆
            pV3 ⋆ fr); ac_rfl)
      rfl rfl rfl rfl
  let pChk := (CryptoRegionV2.word (spF + 572#32) 10 chkW).asSep
  refine ⟨s13, calW13, s88_12, s128_12, cand2W, v3W, v7W, candW, chkW, powW, uv7W,
    hAt13.reframe ?_, hCandEq, hCandT, hChkMod.trans (feMul_congr hVVal hCand2Eq), hChkT⟩
  let pC := (CryptoRegionV2.word spBase 428 calW13).asSep
  change pC ⋆ pChk ⋆ pV ⋆ pCand2 ⋆ (pCand ⋆ p88_12 ⋆ p128_12 ⋆ pPow ⋆ pUv7 ⋆ pU ⋆ pV7 ⋆ pV3 ⋆ fr) =
    pC ⋆ p88_12 ⋆ p128_12 ⋆ pCand2 ⋆ pU ⋆ pV ⋆ pV3 ⋆ pV7 ⋆ pCand ⋆ pChk ⋆ pPow ⋆ pUv7 ⋆ fr
  ac_rfl


/-! ## 5. Phase 3 (`0x6001_14e0..0x6001_1622`): Selection, Parity, Unaligned Round-Trip -/

private theorem decompress_phase3a {env : MmioEnv 32} {st0 s : MmioState 32}
    {spBase : BitVec 32} {y : Nat} {c4 : CurveCal12}
    {calW s88 uW candW chkW s612 s652 : Nat → BitVec 32} (fr : Mem 32 → Prop)
    (hSpAl : spBase.toNat % 4 = 0) (hSpWrap : spBase.toNat + 2448 < 2 ^ 32)
    (hUVal : feVal uW % p25519 = feSub (feSqr y) 1) (hUT : Fe2625TightBound (fun i => uW i.val))
    (hCandVal : feVal candW % p25519 = dalekDecompressCand y)
    (hCandT : Fe2625TightBound (fun i => candW i.val))
    (hChkVal : feVal chkW % p25519 =
      feMul (feAdd (feMul edD (feSqr y)) 1) (feSqr (dalekDecompressCand y)))
    (hAt : CurveAt env st0 s 0x600114e0#32 (spBase + 1712#32) c4
      ((CryptoRegionV2.word spBase 428 calW).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 88#32) 10 s88).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 372#32) 10 uW).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 532#32) 10 candW).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 572#32) 10 chkW).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 612#32) 10 s612).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 652#32) 10 s652).asSep ⋆
       (CryptoRegionV2.word 0x6001_6948#32 10 roIW).asSep ⋆ fr)) :
    let spF := spBase + 1712#32
    let u := feSub (feSqr y) 1
    let v := feAdd (feMul edD (feSqr y)) 1
    let cand := dalekDecompressCand y
    let check := feMul v (feSqr cand)
    let b3 := decide (check = u)
    let b4 := decide (check = feNeg u)
    let b0 := decide (check = feMul (feNeg u) edSqrtM1)
    let r1 := if b4 || b0 then feMul cand edSqrtM1 else cand
    let cMid : CurveCal12 :=
      { c4 with
        s0 := if b0 then 1#32 else 0#32, s1 := 0x6001_6948#32,
        s3 := if b3 then 1#32 else 0#32, s4 := if b4 then 1#32 else 0#32 }
    ∃ (s' : MmioState 32) (calW' s88' uW' r1W s612' s652' : Nat → BitVec 32),
      CurveAt env st0 s' 0x60011572#32 spF cMid
        ((CryptoRegionV2.word spBase 428 calW').asSep ⋆
         (CryptoRegionV2.word (spF + 88#32) 10 s88').asSep ⋆
         (CryptoRegionV2.word (spF + 372#32) 10 uW').asSep ⋆
         (CryptoRegionV2.word (spF + 532#32) 10 r1W).asSep ⋆
         (CryptoRegionV2.word (spF + 572#32) 10 chkW).asSep ⋆
         (CryptoRegionV2.word (spF + 612#32) 10 s612').asSep ⋆
         (CryptoRegionV2.word (spF + 652#32) 10 s652').asSep ⋆
         (CryptoRegionV2.word 0x6001_6948#32 10 roIW).asSep ⋆ fr) ∧
      feVal r1W % p25519 = r1 ∧ Fe2625TightBound (fun i => r1W i.val) := by
  intro spF u v cand check b3 b4 b0 r1 cMid
  have hS88 := slot_valid hSpAl hSpWrap 88 10 s88 (by decide) (by decide)
  have hS372 := slot_valid hSpAl hSpWrap 372 10 uW (by decide) (by decide)
  have hS532 := slot_valid hSpAl hSpWrap 532 10 candW (by decide) (by decide)
  have hS572 := slot_valid hSpAl hSpWrap 572 10 chkW (by decide) (by decide)
  have hS612 := slot_valid hSpAl hSpWrap 612 10 s612 (by decide) (by decide)
  have hS652 := slot_valid hSpAl hSpWrap 652 10 s652 (by decide) (by decide)
  let p88i := (CryptoRegionV2.word (spF + 88#32) 10 s88).asSep
  let pU := (CryptoRegionV2.word (spF + 372#32) 10 uW).asSep
  let pCand := (CryptoRegionV2.word (spF + 532#32) 10 candW).asSep
  let pChk := (CryptoRegionV2.word (spF + 572#32) 10 chkW).asSep
  let p612i := (CryptoRegionV2.word (spF + 612#32) 10 s612).asSep
  let p652i := (CryptoRegionV2.word (spF + 652#32) 10 s652).asSep
  let pI := (CryptoRegionV2.word 0x6001_6948#32 10 roIW).asSep
  -- 1. `s3 = ct_eq(check, u)`
  obtain ⟨s1, calW1, hAt1, hA0_1⟩ :=
    dc_ct_eq (p88i ⋆ pCand ⋆ p612i ⋆ p652i ⋆ pI ⋆ fr) tr_dec_p3_1 chk_p3_1
      0x600114ec#32 (spF + 572#32) (spF + 372#32) c4 ⟨hSpAl, by omega⟩ hS572.1 hS372.1
      (by decide) hAt
      (by let pC := (CryptoRegionV2.word spBase 428 calW).asSep
          change pC ⋆ p88i ⋆ pU ⋆ pCand ⋆ pChk ⋆ p612i ⋆ p652i ⋆ pI ⋆ fr =
            pC ⋆ pChk ⋆ pU ⋆ (p88i ⋆ pCand ⋆ p612i ⋆ p652i ⋆ pI ⋆ fr); ac_rfl)
      rfl rfl rfl
  have hB3Eq : s1.mach.data.regs.get .a0 = if b3 then 1#32 else 0#32 := by
    rw [hA0_1, hChkVal, hUVal]
    change (if check = u then 1#32 else 0#32) = if b3 then 1#32 else 0#32
    dsimp only [b3]; by_cases h : check = u <;> simp [h]
  -- 2. `s3 := a0`; `memcpy(s652, s372, 40)`
  let c1 : CurveCal12 := { c4 with s3 := 0#32 + (if b3 then 1#32 else 0#32) }
  let c1' : CurveCal12 := { c4 with s3 := if b3 then 1#32 else 0#32 }
  obtain ⟨s2, calW2, hAt2r⟩ :=
    dc_memcpy (pChk ⋆ p88i ⋆ pCand ⋆ p612i ⋆ pI ⋆ fr) tr_dec_p3_2 chk_p3_2
      0x600114fe#32 (spF + 652#32) (spF + 372#32) c1 hSpAl (by omega)
      hS652.2.1 hS652.2.2 hS372.2.1 hS372.2.2 (by decide) hAt1 hB3Eq
      (by let pC := (CryptoRegionV2.word spBase 428 calW1).asSep
          change pC ⋆ pChk ⋆ pU ⋆ (p88i ⋆ pCand ⋆ p612i ⋆ p652i ⋆ pI ⋆ fr) =
            pC ⋆ p652i ⋆ pU ⋆ (pChk ⋆ p88i ⋆ pCand ⋆ p612i ⋆ pI ⋆ fr); ac_rfl)
      rfl rfl rfl
  have hAt2 := hAt2r.updCal (c2 := c1') (by dsimp only [c1, c1']; rw [BitVec.zero_add])
  -- 3. `neg(s652)` → `-u`
  let pUc := (CryptoRegionV2.word (spF + 652#32) 10 uW).asSep
  obtain ⟨s3, calW3, nuW, hAt3, hNuMod, _⟩ :=
    dc_neg (pU ⋆ pChk ⋆ p88i ⋆ pCand ⋆ p612i ⋆ pI ⋆ fr) tr_dec_p3_3 chk_p3_3
      0x60011508#32 (spF + 652#32) c1' hSpAl (by omega) ⟨hS652.1.1, hS652.1.2⟩ hS652.2.2
      (by decide) (fe2625TightBound_lt27 hUT) hAt2 rfl
      (by let pC := (CryptoRegionV2.word spBase 428 calW2).asSep
          change pC ⋆ pUc ⋆ pU ⋆ (pChk ⋆ p88i ⋆ pCand ⋆ p612i ⋆ pI ⋆ fr) =
            pC ⋆ pUc ⋆ (pU ⋆ pChk ⋆ p88i ⋆ pCand ⋆ p612i ⋆ pI ⋆ fr); ac_rfl)
      rfl rfl
  have hNuEq : feVal nuW % p25519 = feNeg u := hNuMod.trans (feNeg_congr hUVal)
  -- 4. `s4 = ct_eq(check, -u)`
  let pNu := (CryptoRegionV2.word (spF + 652#32) 10 nuW).asSep
  obtain ⟨s4, calW4, hAt4, hA0_4⟩ :=
    dc_ct_eq (pU ⋆ p88i ⋆ pCand ⋆ p612i ⋆ pI ⋆ fr) tr_dec_p3_4 chk_p3_4
      0x60011514#32 (spF + 572#32) (spF + 652#32) c1' ⟨hSpAl, by omega⟩ hS572.1
      ⟨hS652.1.1, hS652.1.2⟩ (by decide) hAt3
      (by let pC := (CryptoRegionV2.word spBase 428 calW3).asSep
          change pC ⋆ pNu ⋆ (pU ⋆ pChk ⋆ p88i ⋆ pCand ⋆ p612i ⋆ pI ⋆ fr) =
            pC ⋆ pChk ⋆ pNu ⋆ (pU ⋆ p88i ⋆ pCand ⋆ p612i ⋆ pI ⋆ fr); ac_rfl)
      rfl rfl rfl
  have hB4Eq : s4.mach.data.regs.get .a0 = if b4 then 1#32 else 0#32 := by
    rw [hA0_4, hChkVal, hNuEq]
    change (if check = feNeg u then 1#32 else 0#32) = if b4 then 1#32 else 0#32
    dsimp only [b4]; by_cases h : check = feNeg u <;> simp [h]
  -- 5. `s4 := a0`; `neg(s372)` → `-u`
  let c2 : CurveCal12 := { c1' with s4 := 0#32 + (if b4 then 1#32 else 0#32) }
  let c2' : CurveCal12 := { c1' with s4 := if b4 then 1#32 else 0#32 }
  obtain ⟨s5, calW5, nuW2, hAt5r, hNu2Mod, hNu2T⟩ :=
    dc_neg (pChk ⋆ pNu ⋆ p88i ⋆ pCand ⋆ p612i ⋆ pI ⋆ fr) tr_dec_p3_5 chk_p3_5
      0x60011520#32 (spF + 372#32) c2 hSpAl (by omega) hS372.1 hS372.2.2
      (by decide) (fe2625TightBound_lt27 hUT) hAt4 hB4Eq
      (by let pC := (CryptoRegionV2.word spBase 428 calW4).asSep
          change pC ⋆ pChk ⋆ pNu ⋆ (pU ⋆ p88i ⋆ pCand ⋆ p612i ⋆ pI ⋆ fr) =
            pC ⋆ pU ⋆ (pChk ⋆ pNu ⋆ p88i ⋆ pCand ⋆ p612i ⋆ pI ⋆ fr); ac_rfl)
      rfl rfl
  have hAt5 := hAt5r.updCal (c2 := c2') (by dsimp only [c2, c2']; rw [BitVec.zero_add])
  have hNu2Eq : feVal nuW2 % p25519 = feNeg u := hNu2Mod.trans (feNeg_congr hUVal)
  -- 6. `s1 := SQRT_M1`; `nui = (-u) * i` at `s88`
  let c3 : CurveCal12 := { c2' with s1 := 0x6001_6948#32 }
  let pNu2 := (CryptoRegionV2.word (spF + 372#32) 10 nuW2).asSep
  obtain ⟨s6, calW6, nuiW, hAt6, hNuiMod, _⟩ :=
    dc_mul (pChk ⋆ pNu ⋆ pCand ⋆ p612i ⋆ fr) tr_dec_p3_6 chk_p3_6
      0x60011536#32 (spF + 88#32) (spF + 372#32) (0#32 + 0x6001_6948#32) c3
      ⟨hSpAl, by omega⟩ hS88.1 ⟨hS372.1.1, hS372.1.2⟩ roI_valid (by decide)
      (fe2625TightBound_lt27 hNu2T) (fe2625TightBound_lt27 rodata_sqrt_m1_tight) hAt5 rfl
      (by let pC := (CryptoRegionV2.word spBase 428 calW5).asSep
          change pC ⋆ pNu2 ⋆ (pChk ⋆ pNu ⋆ p88i ⋆ pCand ⋆ p612i ⋆ pI ⋆ fr) =
            pC ⋆ p88i ⋆ pNu2 ⋆ pI ⋆ (pChk ⋆ pNu ⋆ pCand ⋆ p612i ⋆ fr); ac_rfl)
      rfl rfl (BitVec.zero_add _) rfl
  have hNuiEq : feVal nuiW % p25519 = feMul (feNeg u) edSqrtM1 :=
    hNuiMod.trans (feMul_congr hNu2Eq roIW_val)
  -- 7. `s0 = ct_eq(check, -u * i)`
  let pNui := (CryptoRegionV2.word (spF + 88#32) 10 nuiW).asSep
  obtain ⟨s7, calW7, hAt7, hA0_7⟩ :=
    dc_ct_eq (pNu2 ⋆ pI ⋆ pNu ⋆ pCand ⋆ p612i ⋆ fr) tr_dec_p3_7 chk_p3_7
      0x60011542#32 (spF + 572#32) (spF + 88#32) c3 ⟨hSpAl, by omega⟩ hS572.1
      ⟨hS88.1.1, hS88.1.2⟩ (by decide) hAt6
      (by let pC := (CryptoRegionV2.word spBase 428 calW6).asSep
          change pC ⋆ pNui ⋆ pNu2 ⋆ pI ⋆ (pChk ⋆ pNu ⋆ pCand ⋆ p612i ⋆ fr) =
            pC ⋆ pChk ⋆ pNui ⋆ (pNu2 ⋆ pI ⋆ pNu ⋆ pCand ⋆ p612i ⋆ fr); ac_rfl)
      rfl rfl rfl
  have hB0Eq : s7.mach.data.regs.get .a0 = if b0 then 1#32 else 0#32 := by
    rw [hA0_7, hChkVal, hNuiEq]
    change (if check = feMul (feNeg u) edSqrtM1 then 1#32 else 0#32) = if b0 then 1#32 else 0#32
    dsimp only [b0]; by_cases h : check = feMul (feNeg u) edSqrtM1 <;> simp [h]
  -- 8. `s0 := a0`; `ci = i * cand` at `s612`
  let c4' : CurveCal12 := { c3 with s0 := 0#32 + (if b0 then 1#32 else 0#32) }
  obtain ⟨s8, calW8, ciW, hAt8r, hCiMod, hCiT⟩ :=
    dc_mul (pChk ⋆ pNui ⋆ pNu2 ⋆ pNu ⋆ fr) tr_dec_p3_8 chk_p3_8
      0x60011552#32 (spF + 612#32) (0#32 + 0x6001_6948#32) (spF + 532#32) c4'
      ⟨hSpAl, by omega⟩ hS612.1 roI_valid hS532.1 (by decide)
      (fe2625TightBound_lt27 rodata_sqrt_m1_tight) (fe2625TightBound_lt27 hCandT) hAt7 hB0Eq
      (by let pC := (CryptoRegionV2.word spBase 428 calW7).asSep
          change pC ⋆ pChk ⋆ pNui ⋆ (pNu2 ⋆ pI ⋆ pNu ⋆ pCand ⋆ p612i ⋆ fr) =
            pC ⋆ p612i ⋆ pI ⋆ pCand ⋆ (pChk ⋆ pNui ⋆ pNu2 ⋆ pNu ⋆ fr); ac_rfl)
      rfl (BitVec.zero_add _) rfl rfl
  have hAt8 := hAt8r.updCal (c2 := cMid) (by
    dsimp only [c4', cMid, c3, c2', c1']; rw [BitVec.zero_add])
  have hCiEq : feVal ciW % p25519 = feMul cand edSqrtM1 := by
    rw [hCiMod, feMul_congr roIW_val hCandVal]; unfold feMul; rw [Nat.mul_comm]
  -- 9. `subtle_bb((s0 ||| s4) &&& 255)`
  let pCi := (CryptoRegionV2.word (spF + 612#32) 10 ciW).asSep
  let fr9 := pCi ⋆ pI ⋆ pCand ⋆ (pChk ⋆ pNui ⋆ pNu2 ⋆ pNu ⋆ fr)
  obtain ⟨s9, calW9, hAt9, hA0_9⟩ :=
    dc_subtle_bb fr9 tr_dec_p3_9 chk_p3_9 0x60011562#32
      (((if b0 then 1#32 else 0#32) ||| (if b4 then 1#32 else 0#32)) &&& 255#32) cMid
      ⟨hSpAl, by omega⟩ (by decide) hAt8
      (by let pC := (CryptoRegionV2.word spBase 428 calW8).asSep
          change pC ⋆ pCi ⋆ pI ⋆ pCand ⋆ (pChk ⋆ pNui ⋆ pNu2 ⋆ pNu ⋆ fr) = pC ⋆ fr9
          dsimp only [fr9]; ac_rfl)
      ((choice_or_and255 b0 b4).trans (by rw [Bool.or_comm])) rfl
  have hCh1 : s9.mach.data.regs.get .a0 = if (b4 || b0) then 1#32 else 0#32 :=
    hA0_9.trans (choice_and255 (b4 || b0))
  -- 10. `ct_assign(s532, s612, b4 || b0)` → `r1W`
  obtain ⟨s10, calW10, hAt10⟩ :=
    dc_ct_assign (pI ⋆ pChk ⋆ pNui ⋆ pNu2 ⋆ pNu ⋆ fr) tr_dec_p3_10 chk_p3_10
      0x60011572#32 (spF + 532#32) (spF + 612#32)
      ((if (b4 || b0) then 1#32 else 0#32) &&& 255#32) cMid
      ⟨hSpAl, by omega⟩ hS532.1 ⟨hS612.1.1, hS612.1.2⟩
      (by cases (b4 || b0) <;> simp) (by decide) hAt9 hCh1
      (by let pC := (CryptoRegionV2.word spBase 428 calW9).asSep
          change pC ⋆ fr9 = pC ⋆ pCand ⋆ pCi ⋆ (pI ⋆ pChk ⋆ pNui ⋆ pNu2 ⋆ pNu ⋆ fr)
          dsimp only [fr9]; ac_rfl)
      rfl rfl (choice_and255 (b4 || b0)) rfl
  let r1W : Nat → BitVec 32 := if (if (b4 || b0) then 1#32 else 0#32) = 1#32 then ciW else candW
  have hR1Eq : feVal r1W % p25519 = r1 := by
    dsimp only [r1W, r1]; cases (b4 || b0)
    · simp only [Bool.false_eq_true, ↓reduceIte, show (0#32 : BitVec 32) ≠ 1#32 by decide]
      exact hCandVal
    · simp only [↓reduceIte]; exact hCiEq
  have hR1T : Fe2625TightBound (fun i => r1W i.val) := by
    dsimp only [r1W]; cases (b4 || b0)
    · simp only [Bool.false_eq_true, ↓reduceIte, show (0#32 : BitVec 32) ≠ 1#32 by decide]
      exact hCandT
    · simp only [↓reduceIte]; exact hCiT
  let pR1 := (CryptoRegionV2.word (spF + 532#32) 10 r1W).asSep
  refine ⟨s10, calW10, nuiW, nuW2, r1W, ciW, nuW, hAt10.reframe ?_, hR1Eq, hR1T⟩
  let pC := (CryptoRegionV2.word spBase 428 calW10).asSep
  change pC ⋆ pR1 ⋆ pCi ⋆ (pI ⋆ pChk ⋆ pNui ⋆ pNu2 ⋆ pNu ⋆ fr) =
    pC ⋆ pNui ⋆ pNu2 ⋆ pR1 ⋆ pChk ⋆ pCi ⋆ pNu ⋆ pI ⋆ fr
  ac_rfl

private theorem decompress_phase3b {env : MmioEnv 32} {st0 s : MmioState 32}
    {spBase : BitVec 32} {r1 : Nat} {b3 b4 : Bool} {cMid : CurveCal12}
    {calW s8 s48 s88 s128 yW s328 s368 r1W : Nat → BitVec 32} (fr : Mem 32 → Prop)
    (hSpAl : spBase.toNat % 4 = 0) (hSpWrap : spBase.toNat + 2448 < 2 ^ 32)
    (hS3 : cMid.s3 = if b3 then 1#32 else 0#32) (hS4 : cMid.s4 = if b4 then 1#32 else 0#32)
    (hR1Val : feVal r1W % p25519 = r1) (hR1T : Fe2625TightBound (fun i => r1W i.val))
    (hAt : CurveAt env st0 s 0x60011572#32 (spBase + 1712#32) cMid
      ((CryptoRegionV2.word spBase 428 calW).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 8#32) 10 s8).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 48#32) 10 s48).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 88#32) 10 s88).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 128#32) 10 s128).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 248#32) 10 yW).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 328#32) 10 s328).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 368#32) 1 s368).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 532#32) 10 r1W).asSep ⋆ fr)) :
    let spF := spBase + 1712#32
    let r2 := if r1 % 2 = 1 then feNeg r1 else r1
    let cEnd : CurveCal12 :=
      { cMid with s0 := spF + 128#32, s1 := if b3 || b4 then 1#32 else 0#32 }
    ∃ (s' : MmioState 32) (calW' r2W s328' s368' : Nat → BitVec 32),
      CurveAt env st0 s' 0x60011622#32 spF cEnd
        ((CryptoRegionV2.word spBase 428 calW').asSep ⋆
         (CryptoRegionV2.word (spF + 8#32) 10 r2W).asSep ⋆
         (CryptoRegionV2.word (spF + 48#32) 10 yW).asSep ⋆
         (CryptoRegionV2.word (spF + 88#32) 10 r2W).asSep ⋆
         (CryptoRegionV2.word (spF + 128#32) 10 yW).asSep ⋆
         (CryptoRegionV2.word (spF + 248#32) 10 yW).asSep ⋆
         (CryptoRegionV2.word (spF + 328#32) 10 s328').asSep ⋆
         (CryptoRegionV2.word (spF + 368#32) 1 s368').asSep ⋆
         (CryptoRegionV2.word (spF + 532#32) 10 r2W).asSep ⋆ fr) ∧
      feVal r2W % p25519 = r2 ∧ Fe2625TightBound (fun i => r2W i.val) := by
  intro spF r2 cEnd
  have hS8 := slot_valid hSpAl hSpWrap 8 10 s8 (by decide) (by decide)
  have hS48 := slot_valid hSpAl hSpWrap 48 10 s48 (by decide) (by decide)
  have hS88 := slot_valid hSpAl hSpWrap 88 10 s88 (by decide) (by decide)
  have hS128 := slot_valid hSpAl hSpWrap 128 10 s128 (by decide) (by decide)
  have hS248 := slot_valid hSpAl hSpWrap 248 10 yW (by decide) (by decide)
  have hS532 := slot_valid hSpAl hSpWrap 532 10 r1W (by decide) (by decide)
  let p8i := (CryptoRegionV2.word (spF + 8#32) 10 s8).asSep
  let p48i := (CryptoRegionV2.word (spF + 48#32) 10 s48).asSep
  let p88i := (CryptoRegionV2.word (spF + 88#32) 10 s88).asSep
  let p128i := (CryptoRegionV2.word (spF + 128#32) 10 s128).asSep
  let pY := (CryptoRegionV2.word (spF + 248#32) 10 yW).asSep
  let p328i := (CryptoRegionV2.word (spF + 328#32) 10 s328).asSep
  let p368i := (CryptoRegionV2.word (spF + 368#32) 1 s368).asSep
  let pR1 := (CryptoRegionV2.word (spF + 532#32) 10 r1W).asSep
  let frPass := p8i ⋆ p48i ⋆ p128i ⋆ pY ⋆ p328i ⋆ p368i ⋆ fr
  -- 11. `to_bytes` + parity `LBU & 1` + `subtle_bb` (`0x60011572..0x6001158c`)
  obtain ⟨s12, calW12, s88_12, hAt12, hParA0⟩ :=
    dc_to_bytes_parity frPass hSpAl hSpWrap hAt
      (by let pC := (CryptoRegionV2.word spBase 428 calW).asSep
          change pC ⋆ p8i ⋆ p48i ⋆ p88i ⋆ p128i ⋆ pY ⋆ p328i ⋆ p368i ⋆ pR1 ⋆ fr =
            pC ⋆ p88i ⋆ pR1 ⋆ frPass; dsimp only [frPass]; ac_rfl)
  rw [hR1Val] at hParA0
  let bPar : Bool := decide (r1 % 2 = 1)
  have hParEq : s12.mach.data.regs.get .a0 = if bPar then 1#32 else 0#32 := by
    rw [hParA0]; dsimp only [bPar]; by_cases h : r1 % 2 = 1 <;> simp [h]
  -- 12. `s0 := a0`; `memcpy(s88, s532, 40)`
  let c5 : CurveCal12 := { cMid with s0 := 0#32 + (if bPar then 1#32 else 0#32) }
  let c5' : CurveCal12 := { cMid with s0 := if bPar then 1#32 else 0#32 }
  obtain ⟨s13, calW13, hAt13r⟩ :=
    dc_memcpy frPass tr_dec_p3_13 chk_p3_13 0x6001159e#32 (spF + 88#32) (spF + 532#32) c5
      hSpAl (by omega) hS88.2.1 hS88.2.2 hS532.2.1 hS532.2.2 (by decide) hAt12 hParEq
      rfl rfl rfl rfl
  have hAt13 := hAt13r.updCal (c2 := c5') (by dsimp only [c5, c5']; rw [BitVec.zero_add])
  -- 13. `neg(s88)` → `-r1`
  let pR1c := (CryptoRegionV2.word (spF + 88#32) 10 r1W).asSep
  obtain ⟨s14, calW14, nr1W, hAt14, hNr1Mod, hNr1T⟩ :=
    dc_neg (pR1 ⋆ frPass) tr_dec_p3_14 chk_p3_14 0x600115a8#32 (spF + 88#32) c5'
      hSpAl (by omega) ⟨hS88.1.1, hS88.1.2⟩ hS88.2.2 (by decide) (fe2625TightBound_lt27 hR1T)
      hAt13 rfl
      (by let pC := (CryptoRegionV2.word spBase 428 calW13).asSep
          change pC ⋆ pR1c ⋆ pR1 ⋆ frPass = pC ⋆ pR1c ⋆ (pR1 ⋆ frPass); ac_rfl)
      rfl rfl
  have hNr1Eq : feVal nr1W % p25519 = feNeg r1 := hNr1Mod.trans (feNeg_congr hR1Val)
  -- 14. `ct_assign(s532, s88, bPar)` → `r2W`
  let pNr1 := (CryptoRegionV2.word (spF + 88#32) 10 nr1W).asSep
  obtain ⟨s15, calW15, hAt15⟩ :=
    dc_ct_assign frPass tr_dec_p3_15 chk_p3_15 0x600115b8#32 (spF + 532#32) (spF + 88#32)
      ((if bPar then 1#32 else 0#32) &&& 255#32) c5' ⟨hSpAl, by omega⟩
      hS532.1 ⟨hS88.1.1, hS88.1.2⟩ (by cases bPar <;> simp) (by decide) hAt14 rfl
      (by let pC := (CryptoRegionV2.word spBase 428 calW14).asSep
          change pC ⋆ pNr1 ⋆ (pR1 ⋆ frPass) = pC ⋆ pR1 ⋆ pNr1 ⋆ frPass; ac_rfl)
      rfl rfl (choice_and255 bPar) rfl
  let r2W : Nat → BitVec 32 := if (if bPar then 1#32 else 0#32) = 1#32 then nr1W else r1W
  have hR2Eq : feVal r2W % p25519 = r2 := by
    dsimp only [r2W, r2, bPar]; by_cases h : r1 % 2 = 1
    · simp only [h, decide_true, ↓reduceIte]; exact hNr1Eq
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte,
        show (0#32 : BitVec 32) ≠ 1#32 by decide]; exact hR1Val
  have hR2T : Fe2625TightBound (fun i => r2W i.val) := by
    dsimp only [r2W]; cases bPar
    · simp only [Bool.false_eq_true, ↓reduceIte, show (0#32 : BitVec 32) ≠ 1#32 by decide]
      exact hR1T
    · simp only [↓reduceIte]; exact hNr1T
  -- 15. `subtle_bb((s4 ||| s3) &&& 255)` → `valid = b3 || b4`
  let pR2 := (CryptoRegionV2.word (spF + 532#32) 10 r2W).asSep
  let fr16 := pR2 ⋆ pNr1 ⋆ frPass
  obtain ⟨s16, calW16, hAt16, hA0_16⟩ :=
    dc_subtle_bb fr16 tr_dec_p3_16 chk_p3_16 0x600115c8#32
      ((cMid.s4 ||| cMid.s3) &&& 255#32) c5' ⟨hSpAl, by omega⟩ (by decide) hAt15
      (by let pC := (CryptoRegionV2.word spBase 428 calW15).asSep
          change pC ⋆ pR2 ⋆ pNr1 ⋆ frPass = pC ⋆ fr16; dsimp only [fr16]; ac_rfl)
      (by rw [hS3, hS4, choice_or_and255 b4 b3, Bool.or_comm]) rfl
  have hValA0 : s16.mach.data.regs.get .a0 = if (b3 || b4) then 1#32 else 0#32 :=
    hA0_16.trans (choice_and255 (b3 || b4))
  -- 16. Unaligned 40-byte `memcpy` round-trip (`sp+532 → sp+331 → sp+88`)!
  let frUn := p8i ⋆ p48i ⋆ p128i ⋆ pY ⋆ fr
  obtain ⟨s18, calW18, s328', s368', hAt18r⟩ :=
    dc_unaligned_rt frUn hSpAl hSpWrap hAt16 hValA0
      (by let pC := (CryptoRegionV2.word spBase 428 calW16).asSep
          change pC ⋆ fr16 = pC ⋆ pNr1 ⋆ p328i ⋆ p368i ⋆ pR2 ⋆ frUn
          dsimp only [fr16, frPass, frUn]; ac_rfl)
  let c6 : CurveCal12 :=
    { c5' with s0 := spF + 331#32, s1 := if (b3 || b4) then 1#32 else 0#32 }
  have hAt18 := hAt18r.updCal (c2 := c6) (by dsimp only [c6]; rw [choice_and255 (b3 || b4)])
  -- 17. `s0 := sp+128`; `memcpy(s128, s248, 40)` (`Y → s128`)
  let pR2_88 := (CryptoRegionV2.word (spF + 88#32) 10 r2W).asSep
  let p328' := (CryptoRegionV2.word (spF + 328#32) 10 s328').asSep
  let p368' := (CryptoRegionV2.word (spF + 368#32) 1 s368').asSep
  obtain ⟨s19, calW19, hAt19⟩ :=
    dc_memcpy (pR2_88 ⋆ p328' ⋆ p368' ⋆ pR2 ⋆ p8i ⋆ p48i ⋆ fr) tr_dec_p3_19 chk_p3_19
      0x60011602#32 (0#32 + (spF + 128#32)) (spF + 248#32) cEnd
      hSpAl (by omega) hS128.2.1 hS128.2.2 hS248.2.1 hS248.2.2 (by decide) hAt18 rfl
      (by let pC := (CryptoRegionV2.word spBase 428 calW18).asSep
          change pC ⋆ pR2_88 ⋆ p328' ⋆ p368' ⋆ pR2 ⋆ frUn =
            pC ⋆ p128i ⋆ pY ⋆ (pR2_88 ⋆ p328' ⋆ p368' ⋆ pR2 ⋆ p8i ⋆ p48i ⋆ fr)
          dsimp only [frUn]; ac_rfl)
      (BitVec.zero_add _) rfl rfl
  -- 18. `memcpy(s8, s88, 40)` (`r2W → s8`)
  let pY128 := (CryptoRegionV2.word (spF + 128#32) 10 yW).asSep
  obtain ⟨s20, calW20, hAt20⟩ :=
    dc_memcpy (pY128 ⋆ pY ⋆ p328' ⋆ p368' ⋆ pR2 ⋆ p48i ⋆ fr) tr_dec_p3_20 chk_p3_20
      0x60011612#32 (spF + 8#32) (spF + 88#32) cEnd
      hSpAl (by omega) hS8.2.1 hS8.2.2 hS88.2.1 hS88.2.2 (by decide) hAt19 rfl
      (by let pC := (CryptoRegionV2.word spBase 428 calW19).asSep
          change pC ⋆ pY128 ⋆ pY ⋆ (pR2_88 ⋆ p328' ⋆ p368' ⋆ pR2 ⋆ p8i ⋆ p48i ⋆ fr) =
            pC ⋆ p8i ⋆ pR2_88 ⋆ (pY128 ⋆ pY ⋆ p328' ⋆ p368' ⋆ pR2 ⋆ p48i ⋆ fr); ac_rfl)
      rfl rfl rfl
  -- 19. `memcpy(s48, s128, 40)` (`Y → s48`)
  let pR2_8 := (CryptoRegionV2.word (spF + 8#32) 10 r2W).asSep
  obtain ⟨s21, calW21, hAt21⟩ :=
    dc_memcpy (pR2_8 ⋆ pR2_88 ⋆ pY ⋆ p328' ⋆ p368' ⋆ pR2 ⋆ fr) tr_dec_p3_21 chk_p3_21
      0x60011622#32 (spF + 48#32) (0#32 + (spF + 128#32)) cEnd
      hSpAl (by omega) hS48.2.1 hS48.2.2 hS128.2.1 hS128.2.2 (by decide) hAt20 rfl
      (by let pC := (CryptoRegionV2.word spBase 428 calW20).asSep
          change pC ⋆ pR2_8 ⋆ pR2_88 ⋆ (pY128 ⋆ pY ⋆ p328' ⋆ p368' ⋆ pR2 ⋆ p48i ⋆ fr) =
            pC ⋆ p48i ⋆ pY128 ⋆ (pR2_8 ⋆ pR2_88 ⋆ pY ⋆ p328' ⋆ p368' ⋆ pR2 ⋆ fr); ac_rfl)
      rfl (BitVec.zero_add _) rfl
  let pY48 := (CryptoRegionV2.word (spF + 48#32) 10 yW).asSep
  refine ⟨s21, calW21, r2W, s328', s368', hAt21.reframe ?_, hR2Eq, hR2T⟩
  let pC := (CryptoRegionV2.word spBase 428 calW21).asSep
  change pC ⋆ pY48 ⋆ pY128 ⋆ (pR2_8 ⋆ pR2_88 ⋆ pY ⋆ p328' ⋆ p368' ⋆ pR2 ⋆ fr) =
    pC ⋆ pR2_8 ⋆ pY48 ⋆ pR2_88 ⋆ pY128 ⋆ pY ⋆ p328' ⋆ p368' ⋆ pR2 ⋆ fr
  ac_rfl


/-! ## 6. Valid Path (`0x6001_1624..0x6001_16b8`), Epilogue, & Master Theorem -/

private theorem decompress_phase4_valid {env : MmioEnv 32} {st0 s : MmioState 32}
    {spBase outPtr : BitVec 32} {r2 y : Nat} {pk31 : UInt8} {cCur : CurveCal12}
    {calW r2W yW s88 s128 s168 s208 xInit yInit zInit tInit : Nat → BitVec 32}
    (fr : Mem 32 → Prop)
    (hSpAl : spBase.toNat % 4 = 0) (hSpWrap : spBase.toNat + 2448 < 2 ^ 32)
    (hOutAl : outPtr.toNat % 4 = 0) (hOutWrap : outPtr.toNat + 164 < 2 ^ 32)
    (hS2 : cCur.s2 = outPtr) (hS5 : cCur.s5 = pk31.toBitVec.zeroExtend 32)
    (hR2Val : feVal r2W % p25519 = r2) (hR2T : Fe2625TightBound (fun i => r2W i.val))
    (hYVal : feVal yW % p25519 = y) (hYT : Fe2625TightBound (fun i => yW i.val))
    (hAt : CurveAt env st0 s 0x60011624#32 (spBase + 1712#32) cCur
      ((CryptoRegionV2.word spBase 428 calW).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 8#32) 10 r2W).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 48#32) 10 yW).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 88#32) 10 s88).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 128#32) 10 s128).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 168#32) 10 s168).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 208#32) 10 s208).asSep ⋆
       (CryptoRegionV2.word 0x6001_6830#32 10 roOneW).asSep ⋆
       ExtPointRegion (outPtr + 4#32) xInit yInit zInit tInit ⋆ fr)) :
    let spF := spBase + 1712#32
    let sign := pk31.toNat / 128
    let xOut := if sign = 1 then feNeg r2 else r2
    let cOut : CurveCal12 := { cCur with s0 := if decide (sign = 1) then 1#32 else 0#32 }
    ∃ (s' : MmioState 32) (calW' xW tW : Nat → BitVec 32),
      CurveAt env st0 s' 0x600116b8#32 spF cOut
        ((CryptoRegionV2.word spBase 428 calW').asSep ⋆
         (CryptoRegionV2.word (spF + 8#32) 10 xW).asSep ⋆
         (CryptoRegionV2.word (spF + 48#32) 10 yW).asSep ⋆
         (CryptoRegionV2.word (spF + 88#32) 10 xW).asSep ⋆
         (CryptoRegionV2.word (spF + 128#32) 10 yW).asSep ⋆
         (CryptoRegionV2.word (spF + 168#32) 10 roOneW).asSep ⋆
         (CryptoRegionV2.word (spF + 208#32) 10 tW).asSep ⋆
         (CryptoRegionV2.word 0x6001_6830#32 10 roOneW).asSep ⋆
         ExtPointRegion (outPtr + 4#32) xW yW roOneW tW ⋆ fr) ∧
      s'.mach.data.regs.get .a0 = 1#32 ∧
      feVal xW % p25519 = xOut ∧ Fe2625TightBound (fun i => xW i.val) ∧
      feVal tW % p25519 = feMul xOut y ∧ Fe2625TightBound (fun i => tW i.val) := by
  intro spF sign xOut cOut
  let bSign : Bool := decide (sign = 1)
  have hS8 := slot_valid hSpAl hSpWrap 8 10 r2W (by decide) (by decide)
  have hS48 := slot_valid hSpAl hSpWrap 48 10 yW (by decide) (by decide)
  have hS88 := slot_valid hSpAl hSpWrap 88 10 s88 (by decide) (by decide)
  have hS88_40 := slot_valid hSpAl hSpWrap 88 40 r2W (by decide) (by decide)
  have hS128 := slot_valid hSpAl hSpWrap 128 10 s128 (by decide) (by decide)
  have hS168 := slot_valid hSpAl hSpWrap 168 10 s168 (by decide) (by decide)
  have hS208 := slot_valid hSpAl hSpWrap 208 10 s208 (by decide) (by decide)
  let pR2_8 := (CryptoRegionV2.word (spF + 8#32) 10 r2W).asSep
  let pY48 := (CryptoRegionV2.word (spF + 48#32) 10 yW).asSep
  let p88i := (CryptoRegionV2.word (spF + 88#32) 10 s88).asSep
  let p128i := (CryptoRegionV2.word (spF + 128#32) 10 s128).asSep
  let p168i := (CryptoRegionV2.word (spF + 168#32) 10 s168).asSep
  let p208i := (CryptoRegionV2.word (spF + 208#32) 10 s208).asSep
  let pOne := (CryptoRegionV2.word 0x6001_6830#32 10 roOneW).asSep
  let pExt0 := ExtPointRegion (outPtr + 4#32) xInit yInit zInit tInit
  -- 1. `sign = pk31 >>> 7` via `subtle_bb`
  let fr1 := pR2_8 ⋆ pY48 ⋆ p88i ⋆ p128i ⋆ p168i ⋆ p208i ⋆ pOne ⋆ pExt0 ⋆ fr
  obtain ⟨s1, calW1, hAt1, hSignA0⟩ :=
    dc_subtle_bb (x := if bSign then 1#32 else 0#32) fr1 tr_dec_p4_1 chk_p4_1 0x60011630#32
      (cCur.s5.ushiftRight 7) cCur ⟨hSpAl, by omega⟩ (by decide) hAt
      (by let pC := (CryptoRegionV2.word spBase 428 calW).asSep
          change pC ⋆ pR2_8 ⋆ pY48 ⋆ p88i ⋆ p128i ⋆ p168i ⋆ p208i ⋆ pOne ⋆ pExt0 ⋆ fr = pC ⋆ fr1
          dsimp only [fr1]; ac_rfl)
      (by rw [hS5, u8_srli7_eq]; dsimp only [bSign, sign]
          by_cases h : pk31.toNat / 128 = 1 <;> simp [h]) rfl
  have hSignEq : s1.mach.data.regs.get .a0 = if bSign then 1#32 else 0#32 :=
    hSignA0.trans (choice_and255 bSign)
  -- 2. `s0 := sign`; `memcpy(s88, s8, 40)`
  let c2 : CurveCal12 := { cCur with s0 := 0#32 + (if bSign then 1#32 else 0#32) }
  let fr2 := pY48 ⋆ p128i ⋆ p168i ⋆ p208i ⋆ pOne ⋆ pExt0 ⋆ fr
  obtain ⟨s2, calW2, hAt2r⟩ :=
    dc_memcpy fr2 tr_dec_p4_2 chk_p4_2 0x60011642#32 (spF + 88#32) (spF + 8#32) c2
      hSpAl (by omega) hS88.2.1 hS88.2.2 hS8.2.1 hS8.2.2 (by decide) hAt1 hSignEq
      (by let pC := (CryptoRegionV2.word spBase 428 calW1).asSep
          change pC ⋆ fr1 = pC ⋆ p88i ⋆ pR2_8 ⋆ fr2; dsimp only [fr1, fr2]; ac_rfl)
      rfl rfl rfl
  have hAt2 := hAt2r.updCal (c2 := cOut) (by dsimp only [c2, cOut, bSign]; rw [BitVec.zero_add])
  -- 3. `neg(s88)` → `-r2`
  let pR2_88 := (CryptoRegionV2.word (spF + 88#32) 10 r2W).asSep
  obtain ⟨s3, calW3, nr2W, hAt3, hNr2Mod, hNr2T⟩ :=
    dc_neg (pR2_8 ⋆ fr2) tr_dec_p4_3 chk_p4_3 0x6001164c#32 (spF + 88#32) cOut
      hSpAl (by omega) ⟨hS88.1.1, hS88.1.2⟩ hS88.2.2 (by decide) (fe2625TightBound_lt27 hR2T)
      hAt2 rfl
      (by let pC := (CryptoRegionV2.word spBase 428 calW2).asSep
          change pC ⋆ pR2_88 ⋆ pR2_8 ⋆ fr2 = pC ⋆ pR2_88 ⋆ (pR2_8 ⋆ fr2); ac_rfl)
      rfl rfl
  -- 4. `ct_assign(s8, s88, sign)` → `xW`
  let pNr2 := (CryptoRegionV2.word (spF + 88#32) 10 nr2W).asSep
  obtain ⟨s4, calW4, hAt4⟩ :=
    dc_ct_assign fr2 tr_dec_p4_4 chk_p4_4 0x6001165c#32 (spF + 8#32) (spF + 88#32)
      ((if bSign then 1#32 else 0#32) &&& 255#32) cOut ⟨hSpAl, by omega⟩ hS8.1
      ⟨hS88.1.1, hS88.1.2⟩ (by cases bSign <;> simp) (by decide) hAt3 rfl
      (by let pC := (CryptoRegionV2.word spBase 428 calW3).asSep
          change pC ⋆ pNr2 ⋆ (pR2_8 ⋆ fr2) = pC ⋆ pR2_8 ⋆ pNr2 ⋆ fr2; ac_rfl)
      rfl rfl (choice_and255 bSign) rfl
  let xW : Nat → BitVec 32 := if (if bSign then 1#32 else 0#32) = 1#32 then nr2W else r2W
  have hXEq : feVal xW % p25519 = xOut := by
    dsimp only [xW, xOut, bSign]; by_cases h : sign = 1
    · simp only [h, decide_true, ↓reduceIte]; exact hNr2Mod.trans (feNeg_congr hR2Val)
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte,
        show (0#32 : BitVec 32) ≠ 1#32 by decide]; exact hR2Val
  have hXT : Fe2625TightBound (fun i => xW i.val) := by
    dsimp only [xW]; cases bSign
    · simp only [Bool.false_eq_true, ↓reduceIte, show (0#32 : BitVec 32) ≠ 1#32 by decide]
      exact hR2T
    · simp only [↓reduceIte]; exact hNr2T
  -- 5. `memcpy(s88, s8, 40)` (`xW → s88`)
  let pX8 := (CryptoRegionV2.word (spF + 8#32) 10 xW).asSep
  obtain ⟨s5, calW5, hAt5⟩ :=
    dc_memcpy fr2 tr_dec_p4_5 chk_p4_5 0x6001166c#32 (spF + 88#32) (spF + 8#32) cOut
      hSpAl (by omega) hS88.2.1 hS88.2.2 hS8.2.1 hS8.2.2 (by decide) hAt4 rfl
      (by let pC := (CryptoRegionV2.word spBase 428 calW4).asSep
          change pC ⋆ pX8 ⋆ pNr2 ⋆ fr2 = pC ⋆ pNr2 ⋆ pX8 ⋆ fr2; ac_rfl)
      rfl rfl rfl
  -- 6. `T = X * Y` at `s208`
  let pX88 := (CryptoRegionV2.word (spF + 88#32) 10 xW).asSep
  let fr6 := pX88 ⋆ p128i ⋆ p168i ⋆ pOne ⋆ pExt0 ⋆ fr
  obtain ⟨s6, calW6, tW, hAt6, hTMod, hTT⟩ :=
    dc_mul fr6 tr_dec_p4_6 chk_p4_6 0x6001167a#32 (spF + 208#32) (spF + 8#32) (spF + 48#32) cOut
      ⟨hSpAl, by omega⟩ hS208.1 ⟨hS8.1.1, hS8.1.2⟩ hS48.1 (by decide)
      (fe2625TightBound_lt27 hXT) (fe2625TightBound_lt27 hYT) hAt5 rfl
      (by let pC := (CryptoRegionV2.word spBase 428 calW5).asSep
          change pC ⋆ pX88 ⋆ pX8 ⋆ fr2 = pC ⋆ p208i ⋆ pX8 ⋆ pY48 ⋆ fr6
          dsimp only [fr2, fr6]; ac_rfl)
      rfl rfl rfl rfl
  have hTEq : feVal tW % p25519 = feMul xOut y := hTMod.trans (feMul_congr hXEq hYVal)
  -- 7. `memcpy(s128, s48, 40)` (`yW → s128`)
  let pT208 := (CryptoRegionV2.word (spF + 208#32) 10 tW).asSep
  let fr7 := pT208 ⋆ pX8 ⋆ pX88 ⋆ p168i ⋆ pOne ⋆ pExt0 ⋆ fr
  obtain ⟨s7, calW7, hAt7⟩ :=
    dc_memcpy fr7 tr_dec_p4_7 chk_p4_7 0x6001168a#32 (spF + 128#32) (spF + 48#32) cOut
      hSpAl (by omega) hS128.2.1 hS128.2.2 hS48.2.1 hS48.2.2 (by decide) hAt6 rfl
      (by let pC := (CryptoRegionV2.word spBase 428 calW6).asSep
          change pC ⋆ pT208 ⋆ pX8 ⋆ pY48 ⋆ fr6 = pC ⋆ p128i ⋆ pY48 ⋆ fr7
          dsimp only [fr6, fr7]; ac_rfl)
      rfl rfl rfl
  -- 8. `memcpy(s168, RODATA_ONE, 40)` (`roOneW → s168`)
  let pY128 := (CryptoRegionV2.word (spF + 128#32) 10 yW).asSep
  let fr8 := pY128 ⋆ pY48 ⋆ pT208 ⋆ pX8 ⋆ pX88 ⋆ pExt0 ⋆ fr
  obtain ⟨s8, calW8, hAt8⟩ :=
    dc_memcpy fr8 tr_dec_p4_8 chk_p4_8 0x600116a0#32 (spF + 168#32) 0x6001_6830#32 cOut
      hSpAl (by omega) hS168.2.1 hS168.2.2 (by decide) (by decide) (by decide) hAt7 rfl
      (by let pC := (CryptoRegionV2.word spBase 428 calW7).asSep
          change pC ⋆ pY128 ⋆ pY48 ⋆ fr7 = pC ⋆ p168i ⋆ pOne ⋆ fr8
          dsimp only [fr7, fr8]; ac_rfl)
      rfl rfl rfl
  -- 9. `memcpy(outPtr + 4, spF + 88, 160)` (`ExtPointRegion` 40-word copy!)
  let pZ168 := (CryptoRegionV2.word (spF + 168#32) 10 roOneW).asSep
  obtain ⟨extInW, hGExt0, _⟩ := ext40_glue (outPtr + 4#32) xInit yInit zInit tInit
  obtain ⟨extOutW, hGExtS, hExtLimbs⟩ := ext40_glue (spF + 88#32) xW yW roOneW tW
  have hOut4Al : (outPtr + 4#32).toNat % 4 = 0 := by
    rw [BitVec.toNat_add, show (4#32 : BitVec 32).toNat = 4 from rfl,
        Nat.mod_eq_of_lt (by omega : outPtr.toNat + 4 < 2 ^ 32)]; omega
  have hOut4Wrap : (outPtr + 4#32).toNat + 160 < 2 ^ 32 := by
    rw [BitVec.toNat_add, show (4#32 : BitVec 32).toNat = 4 from rfl,
        Nat.mod_eq_of_lt (by omega : outPtr.toNat + 4 < 2 ^ 32)]; omega
  let fr9 := pOne ⋆ pY48 ⋆ pX8 ⋆ fr
  have hExtSUnf : (CryptoRegionV2.word (spF + 88#32) 40 extOutW).asSep =
      pX88 ⋆ pY128 ⋆ pZ168 ⋆ pT208 := by
    rw [← hGExtS]; unfold ExtPointRegion
    rw [show spF + 88#32 + 40#32 = spF + 128#32 by rw [BitVec.add_assoc]; rfl,
        show spF + 88#32 + 80#32 = spF + 168#32 by rw [BitVec.add_assoc]; rfl,
        show spF + 88#32 + 120#32 = spF + 208#32 by rw [BitVec.add_assoc]; rfl]
  obtain ⟨s9, calW9, hAt9⟩ :=
    dc_memcpy40 fr9 tr_dec_p4_9 chk_p4_9 0x600116b2#32 (cOut.s2 + 4#32) (spF + 88#32) cOut
      hSpAl (by omega) hOut4Al hOut4Wrap hS88_40.2.1 hS88_40.2.2 (by decide) hAt8
      (by let pC := (CryptoRegionV2.word spBase 428 calW8).asSep
          rw [hExtSUnf, ← hGExt0]
          change pC ⋆ pZ168 ⋆ pOne ⋆ fr8 = pC ⋆ pExt0 ⋆ (pX88 ⋆ pY128 ⋆ pZ168 ⋆ pT208) ⋆ fr9
          dsimp only [fr8, fr9]; ac_rfl)
      (by dsimp only [cOut]; rw [hS2]) rfl rfl
  -- 10. `tr_dec_epi_t` (`a0 = 1#32`, `pc = 0x600116b8`)
  obtain ⟨s10, _, hAt10, hR10, hO10⟩ :=
    aluStep_curveAt tr_dec_epi_t chk_epi_t (fun r => (r.get .a0).eval)
      0x600116b8#32 spF cOut 1#32 hAt9 rfl
  have hExtOutSep : (CryptoRegionV2.word (outPtr + 4#32) 40 extOutW).asSep =
      ExtPointRegion (outPtr + 4#32) xW yW roOneW tW := by
    rw [word40_eq_extPointRegion (outPtr + 4#32) extOutW]; unfold ExtPointRegion
    rw [wordRegionV2_congr _ 10 extOutW xW (fun i hi => (hExtLimbs i hi).1),
        wordRegionV2_congr _ 10 (fun i => extOutW (10 + i)) yW (fun i hi => (hExtLimbs i hi).2.1),
        wordRegionV2_congr _ 10 (fun i => extOutW (20 + i)) roOneW
          (fun i hi => (hExtLimbs i hi).2.2.1),
        wordRegionV2_congr _ 10 (fun i => extOutW (30 + i)) tW
          (fun i hi => (hExtLimbs i hi).2.2.2)]
  let pC9 := (CryptoRegionV2.word spBase 428 calW9).asSep
  let pExtOut := ExtPointRegion (outPtr + 4#32) xW yW roOneW tW
  refine ⟨s10, calW9, xW, tW, hAt10.reframe (by
    rw [hExtOutSep, hExtSUnf]
    change pC9 ⋆ pExtOut ⋆ (pX88 ⋆ pY128 ⋆ pZ168 ⋆ pT208) ⋆ fr9 =
      pC9 ⋆ pX8 ⋆ pY48 ⋆ pX88 ⋆ pY128 ⋆ pZ168 ⋆ pT208 ⋆ pOne ⋆ pExtOut ⋆ fr
    dsimp only [fr9]; ac_rfl), (hR10 .a0).trans hO10, hXEq, hXT, hTEq, hTT⟩

private theorem decompress_epilogue {env : MmioEnv 32} {st0 s : MmioState 32}
    {spBase outPtr ra tag : BitVec 32} {cCur cInit : CurveCal12}
    {tagInit : Nat → BitVec 32} (fr : Mem 32 → Prop)
    (hSpAl : spBase.toNat % 4 = 0) (hSpWrap : spBase.toNat + 2448 < 2 ^ 32)
    (hOutAl : outPtr.toNat % 4 = 0) (hOutWrap : outPtr.toNat + 4 ≤ 2 ^ 32)
    (hRaAl : ra.toNat % 2 = 0) (hS2 : cCur.s2 = outPtr)
    (hS10 : cCur.s10 = cInit.s10) (hS11 : cCur.s11 = cInit.s11)
    (hA0 : s.mach.data.regs.get .a0 = tag)
    (hAt : CurveAt env st0 s 0x600116b8#32 (spBase + 1712#32) cCur
      ((CryptoRegionV2.word outPtr 1 tagInit).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 692#32) 11 (saved11Of ra cInit)).asSep ⋆ fr)) :
    ∃ (k : Nat) (st' : MmioState 32),
      Boot0Steps env k st0 st' ∧ st'.mmioLog = st0.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 2448#32 ∧
      cal12OfRf st'.mach.data.regs = cInit ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word outPtr 1 (fun _ => tag)).asSep ⋆
        (CryptoRegionV2.word (spBase + 1712#32 + 692#32) 11 (saved11Of ra cInit)).asSep ⋆ fr) := by
  let spF := spBase + 1712#32
  have hVTag : (CryptoRegionV2.word outPtr 1 tagInit).Valid := ⟨hOutAl, hOutWrap⟩
  have hV692 := (slot_valid hSpAl hSpWrap 692 11 (saved11Of ra cInit) (by decide) (by decide)).1
  rcases hAt with ⟨⟨k0, hB0⟩, hL0, hPc, hSp, hCal, hMem⟩
  let m0 : CryptoMemV2 :=
    ⟨.word outPtr 1 tagInit, .word (spF + 692#32) 11 (saved11Of ra cInit),
     .empty, .empty, .empty, .empty⟩
  let m1 : CryptoMemV2 :=
    ⟨.word outPtr 1 (fun j => if j == 0 then tag else tagInit j),
     .word (spF + 692#32) 11 (saved11Of ra cInit), .empty, .empty, .empty, .empty⟩
  let r0 : CryptoRegsV2 := mkCryptoRegsV2 s.mach.data.regs
    [(.sp, .ptr 1 (spF + 692#32) (-692#32)), (.s2, .ptr 0 outPtr 0#32), (.a0, .val tag),
     (.s10, .val cInit.s10), (.s11, .val cInit.s11)]
  have hAg0 : r0.agrees m0 s.mach.data.regs := by
    apply mkCryptoRegsV2_agrees; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp, hSp.trans (by dsimp only [RVal.eval, spF]; rw [BitVec.add_assoc]; simp), rfl⟩
    · exact ⟨by simp, (congrArg CurveCal12.s2 hCal).trans
        (hS2.trans (BitVec.add_zero outPtr).symm), rfl⟩
    · exact ⟨by simp, hA0, trivial⟩
    · exact ⟨by simp, (congrArg CurveCal12.s10 hCal).trans hS10, trivial⟩
    · exact ⟨by simp, (congrArg CurveCal12.s11 hCal).trans hS11, trivial⟩
  obtain ⟨cs1, s1, hT1, hB1, hL1, hPc1, hR1, hM1⟩ :=
    run_mc_exact env tr_dec_epi chk_epi hPc hAg0 (cryptoMemV2_mk2_matches hVTag hV692 hMem)
      0x600116ec#32 m1 rfl
  have hEq1 := Option.some.inj hT1
  have hRa1 : s1.mach.data.regs.get .ra = ra := evAg hR1 .ra (by rw [← hEq1]; try rfl)
  obtain ⟨st', hRet, hL2, hPc2, hR2, hD2⟩ := boot0Step_ret env hPc1 hRa1 hRaAl dec_ret_16ec
  refine ⟨_, st', (hB0.trans hB1).trans (boot0Steps_one hRet), hL2.trans (hL1.trans hL0), hPc2,
    by rw [hR2]; exact (evAg hR1 .sp (v := (spF + 692#32) + (-692#32 + 736#32))
         (by rw [← hEq1]; try rfl)).trans (by
         dsimp only [spF]; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl),
    by rw [hR2]; exact c12Ag hR1 (by rw [← hEq1]; try rfl), ?_⟩
  rw [hD2]
  have hSep := (cryptoMemV2_mk2_unmatch hM1).2.2
  rw [wordRegionV2_congr outPtr 1 _ (fun _ => tag)
        (fun j hj => by have : j = 0 := (by omega); subst this; rfl)] at hSep
  exact hSep

private theorem decompress_phases0_to_2 (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase outPtr pkPtr ra : BitVec 32)
    (stackW tagInit xInit yInit zInit tInit : Nat → BitVec 32) (pk : Nat → UInt8)
    (hPc : st.mach.pc = pc64 PC_VERIFYING_KEY_NEW)
    (hSp : st.mach.data.regs.get .sp = spBase + 2448#32)
    (hA0 : st.mach.data.regs.get .a0 = outPtr) (hA1 : st.mach.data.regs.get .a1 = pkPtr)
    (hRa : st.mach.data.regs.get .ra = ra)
    (hSpAl : spBase.toNat % 4 = 0) (hSpWrap : spBase.toNat + 2448 < 2 ^ 32)
    (hPkWrap : pkPtr.toNat + 32 ≤ 2 ^ 32)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 612 stackW).asSep ⋆
      (CryptoRegionV2.word outPtr 1 tagInit).asSep ⋆
      ExtPointRegion (outPtr + 4#32) xInit yInit zInit tInit ⋆
      (CryptoRegionV2.byte pkPtr 32 pk).asSep ⋆
      (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
      (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
      (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ frame) :
    let spF := spBase + 1712#32
    let cInit := cal12OfRf st.mach.data.regs
    let y := (leBytesToNat ((List.range 32).map pk) % 2 ^ 255) % p25519
    let u := feSub (feSqr y) 1
    let v := feAdd (feMul edD (feSqr y)) 1
    let cand := dalekDecompressCand y
    let check := feMul v (feSqr cand)
    ∃ (sP2 : MmioState 32) (c1 : CurveCal12)
      (calW2 p2 s8 s48 s88_2 s128_2 s168 s208 yW y2W s328_2 s368 uW vW s452_2 s492_2
        candW chkW s612_2 s652_2 : Nat → BitVec 32),
      CurveAt env st sP2 0x600114e0#32 spF c1
        ((CryptoRegionV2.word spBase 428 calW2).asSep ⋆
         (CryptoRegionV2.word (spF + 88#32) 10 s88_2).asSep ⋆
         (CryptoRegionV2.word (spF + 128#32) 10 s128_2).asSep ⋆
         (CryptoRegionV2.word (spF + 328#32) 10 s328_2).asSep ⋆
         (CryptoRegionV2.word (spF + 372#32) 10 uW).asSep ⋆
         (CryptoRegionV2.word (spF + 412#32) 10 vW).asSep ⋆
         (CryptoRegionV2.word (spF + 452#32) 10 s452_2).asSep ⋆
         (CryptoRegionV2.word (spF + 492#32) 10 s492_2).asSep ⋆
         (CryptoRegionV2.word (spF + 532#32) 10 candW).asSep ⋆
         (CryptoRegionV2.word (spF + 572#32) 10 chkW).asSep ⋆
         (CryptoRegionV2.word (spF + 612#32) 10 s612_2).asSep ⋆
         (CryptoRegionV2.word (spF + 652#32) 10 s652_2).asSep ⋆
         ((CryptoRegionV2.word (spF + 248#32) 10 yW).asSep ⋆
          (CryptoRegionV2.word (spF + 288#32) 10 y2W).asSep ⋆
          (CryptoRegionV2.word 0x6001_6830#32 10 roOneW).asSep ⋆
          (CryptoRegionV2.word 0x6001_6920#32 10 roDW).asSep ⋆
          (((CryptoRegionV2.word spF 2 p2).asSep ⋆
            (CryptoRegionV2.word (spF + 168#32) 10 s168).asSep ⋆
            (CryptoRegionV2.word (spF + 208#32) 10 s208).asSep) ⋆
           ((CryptoRegionV2.word (spF + 8#32) 10 s8).asSep ⋆
            (CryptoRegionV2.word (spF + 48#32) 10 s48).asSep)) ⋆
          (CryptoRegionV2.word (spF + 368#32) 1 s368).asSep ⋆
          ((CryptoRegionV2.word 0x6001_6948#32 10 roIW).asSep ⋆
           ((CryptoRegionV2.word (spF + 692#32) 11 (saved11Of ra cInit)).asSep ⋆
            (CryptoRegionV2.byte pkPtr 32 pk).asSep ⋆
            (CryptoRegionV2.word outPtr 1 tagInit).asSep ⋆
            ExtPointRegion (outPtr + 4#32) xInit yInit zInit tInit ⋆ frame)))) ∧
      c1.s2 = outPtr ∧ c1.s5 = (pk 31).toBitVec.zeroExtend 32 ∧
      c1.s10 = cInit.s10 ∧ c1.s11 = cInit.s11 ∧
      feVal yW % p25519 = y ∧ Fe2625TightBound (fun i => yW i.val) ∧
      feVal uW % p25519 = u ∧ Fe2625TightBound (fun i => uW i.val) ∧
      feVal candW % p25519 = cand ∧ Fe2625TightBound (fun i => candW i.val) ∧
      feVal chkW % p25519 = check := by
  intro spF cInit y u v cand check
  have hStackSp : (CryptoRegionV2.word spBase 612 stackW).asSep =
      (CryptoRegionV2.word spBase 428 stackW).asSep ⋆
      (CryptoRegionV2.word spF 184 (fun i => stackW (428 + i))).asSep :=
    wordRegionV2_split_at spBase 428 184 stackW (by decide)
  obtain ⟨p2, s8, s48, s88, s128, s168, s208, s248, s288, s328, s368, s372, s412, s452, s492,
    s532, s572, s612, s652, s692, hF184⟩ := frame184_split spF (fun i => stackW (428 + i))
  rw [hStackSp, hF184, rodata_one_eq_word, rodata_d_eq_word, rodata_sqrt_m1_eq_word] at hMem
  let pCal0 := (CryptoRegionV2.word spBase 428 stackW).asSep
  let pP2 := (CryptoRegionV2.word spF 2 p2).asSep
  let p8 := (CryptoRegionV2.word (spF + 8#32) 10 s8).asSep
  let p48 := (CryptoRegionV2.word (spF + 48#32) 10 s48).asSep
  let p88 := (CryptoRegionV2.word (spF + 88#32) 10 s88).asSep
  let p128 := (CryptoRegionV2.word (spF + 128#32) 10 s128).asSep
  let p168 := (CryptoRegionV2.word (spF + 168#32) 10 s168).asSep
  let p208 := (CryptoRegionV2.word (spF + 208#32) 10 s208).asSep
  let p248 := (CryptoRegionV2.word (spF + 248#32) 10 s248).asSep
  let p288 := (CryptoRegionV2.word (spF + 288#32) 10 s288).asSep
  let p328 := (CryptoRegionV2.word (spF + 328#32) 10 s328).asSep
  let p368 := (CryptoRegionV2.word (spF + 368#32) 1 s368).asSep
  let p372 := (CryptoRegionV2.word (spF + 372#32) 10 s372).asSep
  let p412 := (CryptoRegionV2.word (spF + 412#32) 10 s412).asSep
  let p452 := (CryptoRegionV2.word (spF + 452#32) 10 s452).asSep
  let p492 := (CryptoRegionV2.word (spF + 492#32) 10 s492).asSep
  let p532 := (CryptoRegionV2.word (spF + 532#32) 10 s532).asSep
  let p572 := (CryptoRegionV2.word (spF + 572#32) 10 s572).asSep
  let p612 := (CryptoRegionV2.word (spF + 612#32) 10 s612).asSep
  let p652 := (CryptoRegionV2.word (spF + 652#32) 10 s652).asSep
  let p692 := (CryptoRegionV2.word (spF + 692#32) 11 s692).asSep
  let pTag0 := (CryptoRegionV2.word outPtr 1 tagInit).asSep
  let pExt0 := ExtPointRegion (outPtr + 4#32) xInit yInit zInit tInit
  let pPk := (CryptoRegionV2.byte pkPtr 32 pk).asSep
  let pOne := (CryptoRegionV2.word 0x6001_6830#32 10 roOneW).asSep
  let pD := (CryptoRegionV2.word 0x6001_6920#32 10 roDW).asSep
  let pI := (CryptoRegionV2.word 0x6001_6948#32 10 roIW).asSep
  let bLowA := pP2 ⋆ p168 ⋆ p208
  let bLowB := p8 ⋆ p48
  let bLow := bLowA ⋆ bLowB
  let bMid := p288 ⋆ p372 ⋆ p412
  let bHi1 := p328 ⋆ p368
  let bHi2 := p452 ⋆ p492 ⋆ p532 ⋆ p572 ⋆ p612 ⋆ p652
  let pRestMid := bLow ⋆ bMid ⋆ bHi1 ⋆ bHi2
  let bTail0 := pTag0 ⋆ pExt0 ⋆ frame
  let frRest0 := pRestMid ⋆ (pOne ⋆ pD ⋆ pI ⋆ bTail0)
  obtain ⟨s0, calW0, s88_0, s128_0, yW, c1, hAt0, hC1S2, hC1S5, hC1S10, hC1S11, hYVal, hYT⟩ :=
    dc_from_bytes_reduce env st frRest0 spBase outPtr pkPtr ra stackW s88 s128 s248 s692 pk
      hPc hSp hA0 hA1 hRa hSpAl hSpWrap hPkWrap
      (by have h1 : pP2 ⋆ p8 ⋆ p48 ⋆ p88 ⋆ p128 ⋆ p168 ⋆ p208 ⋆ p248 =
              (p88 ⋆ p128 ⋆ p248) ⋆ bLow := by dsimp only [bLow, bLowA, bLowB]; ac_rfl
          let b0 := (p88 ⋆ p128 ⋆ p248) ⋆ bLow
          have h2 : b0 ⋆ p288 ⋆ p328 ⋆ p368 ⋆ p372 ⋆ p412 = b0 ⋆ bMid ⋆ bHi1 := by
            dsimp only [bMid, bHi1]; ac_rfl
          let b1 := b0 ⋆ bMid ⋆ bHi1
          have h3 : b1 ⋆ p452 ⋆ p492 ⋆ p532 ⋆ p572 ⋆ p612 ⋆ p652 ⋆ p692 =
              (p88 ⋆ p128 ⋆ p248 ⋆ p692) ⋆ pRestMid := by
            have ha : b1 ⋆ p452 ⋆ p492 ⋆ p532 ⋆ p572 ⋆ p612 ⋆ p652 = b1 ⋆ bHi2 := by
              dsimp only [bHi2]; ac_rfl
            rw [ha]; dsimp only [b1, b0, pRestMid]; ac_rfl
          change st.mach.data.dmem =⋆
            (pCal0 ⋆ (pP2 ⋆ p8 ⋆ p48 ⋆ p88 ⋆ p128 ⋆ p168 ⋆ p208 ⋆ p248 ⋆ p288 ⋆ p328 ⋆ p368 ⋆
              p372 ⋆ p412 ⋆ p452 ⋆ p492 ⋆ p532 ⋆ p572 ⋆ p612 ⋆ p652 ⋆ p692)) ⋆
            pTag0 ⋆ pExt0 ⋆ pPk ⋆ pOne ⋆ pD ⋆ pI ⋆ frame at hMem
          rw [h1, h2, h3] at hMem
          change st.mach.data.dmem =⋆ pCal0 ⋆ p88 ⋆ p128 ⋆ p248 ⋆ p692 ⋆ pPk ⋆ frRest0
          exact sep_ac (by dsimp only [frRest0, bTail0]; ac_rfl) hMem)
  let p692' := (CryptoRegionV2.word (spF + 692#32) 11 (saved11Of ra cInit)).asSep
  let pY := (CryptoRegionV2.word (spF + 248#32) 10 yW).asSep
  let bOut := pI ⋆ (p692' ⋆ pPk ⋆ pTag0 ⋆ pExt0 ⋆ frame)
  let frP1 := bLow ⋆ bHi1 ⋆ bHi2 ⋆ bOut
  obtain ⟨sP1, calW1, s88_1, s128_1, y2W, uW, vW, hAtP1, hUVal, hUT, hVVal, hVBnd⟩ :=
    decompress_phase1 frP1 hSpAl hSpWrap hYT hYVal (hAt0.reframe (by
      let pC := (CryptoRegionV2.word spBase 428 calW0).asSep
      let p88_0 := (CryptoRegionV2.word (spF + 88#32) 10 s88_0).asSep
      let p128_0 := (CryptoRegionV2.word (spF + 128#32) 10 s128_0).asSep
      have hO : p692' ⋆ pPk ⋆ (pI ⋆ bTail0) = bOut := by dsimp only [bOut, bTail0]; ac_rfl
      change pC ⋆ p88_0 ⋆ p128_0 ⋆ pY ⋆ p692' ⋆ pPk ⋆ frRest0 =
        pC ⋆ p88_0 ⋆ p128_0 ⋆ pY ⋆ p288 ⋆ p372 ⋆ p412 ⋆ pOne ⋆ pD ⋆ frP1
      dsimp only [frRest0, frP1, pRestMid, bMid]; rw [← hO]; ac_rfl))
  let pY2 := (CryptoRegionV2.word (spF + 288#32) 10 y2W).asSep
  let pU := (CryptoRegionV2.word (spF + 372#32) 10 uW).asSep
  let pV := (CryptoRegionV2.word (spF + 412#32) 10 vW).asSep
  let bKeep2 := pY ⋆ pY2 ⋆ pOne ⋆ pD ⋆ bLow ⋆ p368 ⋆ bOut
  obtain ⟨sP2, calW2, s88_2, s128_2, s328_2, s452_2, s492_2, candW, chkW, s612_2, s652_2,
    hAtP2, hCandVal, hCandT, hChkVal, _⟩ :=
    decompress_phase2 bKeep2 hSpAl hSpWrap hUVal hUT hVVal hVBnd (hAtP1.reframe (by
      let pC := (CryptoRegionV2.word spBase 428 calW1).asSep
      let p88_1 := (CryptoRegionV2.word (spF + 88#32) 10 s88_1).asSep
      let p128_1 := (CryptoRegionV2.word (spF + 128#32) 10 s128_1).asSep
      let bPre := pC ⋆ p88_1 ⋆ p128_1
      have h1 : bPre ⋆ pY ⋆ pY2 ⋆ pU ⋆ pV ⋆ pOne ⋆ pD ⋆ frP1 =
          bPre ⋆ p328 ⋆ pU ⋆ pV ⋆ bHi2 ⋆ bKeep2 := by
        dsimp only [frP1, bHi1, bKeep2]; ac_rfl
      have h2 : bPre ⋆ p328 ⋆ pU ⋆ pV ⋆ bHi2 ⋆ bKeep2 =
          pC ⋆ p88_1 ⋆ p128_1 ⋆ p328 ⋆ pU ⋆ pV ⋆ p452 ⋆ p492 ⋆ p532 ⋆ p572 ⋆ p612 ⋆ p652 ⋆
          bKeep2 := by
        have hb : bPre ⋆ p328 ⋆ pU ⋆ pV ⋆ bHi2 =
            bPre ⋆ p328 ⋆ pU ⋆ pV ⋆ p452 ⋆ p492 ⋆ p532 ⋆ p572 ⋆ p612 ⋆ p652 := by
          dsimp only [bHi2]; ac_rfl
        rw [hb]
      exact h1.trans h2))
  exact ⟨sP2, _, calW2, p2, s8, s48, s88_2, s128_2, s168, s208, yW, y2W, s328_2, s368, uW, vW,
    s452_2, s492_2, candW, chkW, s612_2, s652_2, hAtP2, hC1S2, hC1S5, hC1S10, hC1S11, hYVal, hYT,
    hUVal, hUT, hCandVal, hCandT, hChkVal⟩

private theorem dalekDecompressSelect_fst (y sign u v cand : Nat) :
    (dalekDecompressSelect y sign u v cand).1 =
      (decide (feMul v (feSqr cand) = u) || decide (feMul v (feSqr cand) = feNeg u)) := rfl

private theorem dalekDecompressSelect_snd_X (y sign u v cand : Nat) :
    let check := feMul v (feSqr cand)
    let r1 := if decide (check = feNeg u) || decide (check = feMul (feNeg u) edSqrtM1)
      then feMul cand edSqrtM1 else cand
    let r2 := if r1 % 2 = 1 then feNeg r1 else r1
    (dalekDecompressSelect y sign u v cand).2.X =
      (if sign = 1 then feNeg r2 else r2) := rfl

private theorem dalekDecompressSelect_snd_Y (y sign u v cand : Nat) :
    (dalekDecompressSelect y sign u v cand).2.Y = y := rfl

private theorem dalekDecompressSelect_snd_T (y sign u v cand : Nat) :
    (dalekDecompressSelect y sign u v cand).2.T =
      feMul (dalekDecompressSelect y sign u v cand).2.X y := rfl

private theorem dalekDecompressSpec_eq (pk : Nat → UInt8) :
    let y := (leBytesToNat ((List.range 32).map pk) % 2 ^ 255) % p25519
    dalekDecompressSpec pk =
      dalekDecompressSelect y ((pk 31).toNat / 128) (feSub (feSqr y) 1)
        (feAdd (feMul edD (feSqr y)) 1) (dalekDecompressCand y) := rfl

private theorem dalekDecompressSpec_fst_eq (pk : Nat → UInt8) :
    let y := (leBytesToNat ((List.range 32).map pk) % 2 ^ 255) % p25519
    let u := feSub (feSqr y) 1
    let v := feAdd (feMul edD (feSqr y)) 1
    let cand := dalekDecompressCand y
    let check := feMul v (feSqr cand)
    (decide (check = u) || decide (check = feNeg u)) = (dalekDecompressSpec pk).1 :=
  ((congrArg Prod.fst (dalekDecompressSpec_eq pk)).trans
    (dalekDecompressSelect_fst _ _ _ _ _)).symm

private theorem dalekDecompressSpec_snd_X_eq (pk : Nat → UInt8) :
    let y := (leBytesToNat ((List.range 32).map pk) % 2 ^ 255) % p25519
    let sign := (pk 31).toNat / 128
    let u := feSub (feSqr y) 1
    let v := feAdd (feMul edD (feSqr y)) 1
    let cand := dalekDecompressCand y
    let check := feMul v (feSqr cand)
    let r1 := if decide (check = feNeg u) || decide (check = feMul (feNeg u) edSqrtM1)
      then feMul cand edSqrtM1 else cand
    let r2 := if r1 % 2 = 1 then feNeg r1 else r1
    (if sign = 1 then feNeg r2 else r2) = (dalekDecompressSpec pk).2.X :=
  ((congrArg (fun p => p.2.X) (dalekDecompressSpec_eq pk)).trans
    (dalekDecompressSelect_snd_X _ _ _ _ _)).symm

private theorem dalekDecompressSpec_snd_Y_eq (pk : Nat → UInt8) :
    (leBytesToNat ((List.range 32).map pk) % 2 ^ 255) % p25519 = (dalekDecompressSpec pk).2.Y :=
  ((congrArg (fun p => p.2.Y) (dalekDecompressSpec_eq pk)).trans
    (dalekDecompressSelect_snd_Y _ _ _ _ _)).symm

private theorem dalekDecompressSpec_snd_T_eq (pk : Nat → UInt8) :
    let y := (leBytesToNat ((List.range 32).map pk) % 2 ^ 255) % p25519
    let sign := (pk 31).toNat / 128
    let u := feSub (feSqr y) 1
    let v := feAdd (feMul edD (feSqr y)) 1
    let cand := dalekDecompressCand y
    let check := feMul v (feSqr cand)
    let r1 := if decide (check = feNeg u) || decide (check = feMul (feNeg u) edSqrtM1)
      then feMul cand edSqrtM1 else cand
    let r2 := if r1 % 2 = 1 then feNeg r1 else r1
    feMul (if sign = 1 then feNeg r2 else r2) y = (dalekDecompressSpec pk).2.T :=
  ((congrArg (fun p => p.2.T) (dalekDecompressSpec_eq pk)).trans
    ((dalekDecompressSelect_snd_T _ _ _ _ _).trans
      (congrArg (fun x => feMul x _) (dalekDecompressSelect_snd_X _ _ _ _ _)))).symm

private theorem decompress_phase3_comb {env : MmioEnv 32} {st0 sP2 : MmioState 32}
    {spBase : BitVec 32} {y : Nat} {c1 : CurveCal12}
    {calW2 p2 s8 s48 s88_2 s128_2 s168 s208 yW y2W s328_2 s368 uW vW s452_2 s492_2
      candW chkW s612_2 s652_2 : Nat → BitVec 32}
    (p692' pTag0 pExt0 pPk pOne pD frame : Mem 32 → Prop)
    (hSpAl : spBase.toNat % 4 = 0) (hSpWrap : spBase.toNat + 2448 < 2 ^ 32)
    (hUVal : feVal uW % p25519 = feSub (feSqr y) 1) (hUT : Fe2625TightBound (fun i => uW i.val))
    (hCandVal : feVal candW % p25519 = dalekDecompressCand y)
    (hCandT : Fe2625TightBound (fun i => candW i.val))
    (hChkVal : feVal chkW % p25519 =
      feMul (feAdd (feMul edD (feSqr y)) 1) (feSqr (dalekDecompressCand y)))
    (hAtP2 : CurveAt env st0 sP2 0x600114e0#32 (spBase + 1712#32) c1
      ((CryptoRegionV2.word spBase 428 calW2).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 88#32) 10 s88_2).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 128#32) 10 s128_2).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 328#32) 10 s328_2).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 372#32) 10 uW).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 412#32) 10 vW).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 452#32) 10 s452_2).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 492#32) 10 s492_2).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 532#32) 10 candW).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 572#32) 10 chkW).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 612#32) 10 s612_2).asSep ⋆
       (CryptoRegionV2.word (spBase + 1712#32 + 652#32) 10 s652_2).asSep ⋆
       ((CryptoRegionV2.word (spBase + 1712#32 + 248#32) 10 yW).asSep ⋆
        (CryptoRegionV2.word (spBase + 1712#32 + 288#32) 10 y2W).asSep ⋆
        pOne ⋆ pD ⋆
        (((CryptoRegionV2.word (spBase + 1712#32) 2 p2).asSep ⋆
          (CryptoRegionV2.word (spBase + 1712#32 + 168#32) 10 s168).asSep ⋆
          (CryptoRegionV2.word (spBase + 1712#32 + 208#32) 10 s208).asSep) ⋆
         ((CryptoRegionV2.word (spBase + 1712#32 + 8#32) 10 s8).asSep ⋆
          (CryptoRegionV2.word (spBase + 1712#32 + 48#32) 10 s48).asSep)) ⋆
        (CryptoRegionV2.word (spBase + 1712#32 + 368#32) 1 s368).asSep ⋆
        ((CryptoRegionV2.word 0x6001_6948#32 10 roIW).asSep ⋆
         (p692' ⋆ pPk ⋆ pTag0 ⋆ pExt0 ⋆ frame))))) :
    let spF := spBase + 1712#32
    let u := feSub (feSqr y) 1
    let v := feAdd (feMul edD (feSqr y)) 1
    let cand := dalekDecompressCand y
    let check := feMul v (feSqr cand)
    let b3 := decide (check = u)
    let b4 := decide (check = feNeg u)
    let b0 := decide (check = feMul (feNeg u) edSqrtM1)
    let r1 := if b4 || b0 then feMul cand edSqrtM1 else cand
    let r2 := if r1 % 2 = 1 then feNeg r1 else r1
    ∃ (sP3 : MmioState 32) (c3 : CurveCal12)
      (calW3 r2W s328_3 s368_3 uW3 s612_3 s652_3 : Nat → BitVec 32),
      CurveAt env st0 sP3 0x60011622#32 spF c3
        ((CryptoRegionV2.word spBase 428 calW3).asSep ⋆
         ((CryptoRegionV2.word (spF + 8#32) 10 r2W).asSep ⋆
          (CryptoRegionV2.word (spF + 48#32) 10 yW).asSep ⋆
          (CryptoRegionV2.word (spF + 88#32) 10 r2W).asSep ⋆
          (CryptoRegionV2.word (spF + 128#32) 10 yW).asSep) ⋆
         (CryptoRegionV2.word (spF + 168#32) 10 s168).asSep ⋆
         (CryptoRegionV2.word (spF + 208#32) 10 s208).asSep ⋆
         ((CryptoRegionV2.word (spF + 248#32) 10 yW).asSep ⋆
          (CryptoRegionV2.word (spF + 288#32) 10 y2W).asSep ⋆
          (CryptoRegionV2.word (spF + 328#32) 10 s328_3).asSep ⋆
          (CryptoRegionV2.word (spF + 368#32) 1 s368_3).asSep ⋆
          (CryptoRegionV2.word (spF + 532#32) 10 r2W).asSep ⋆
          ((CryptoRegionV2.word (spF + 372#32) 10 uW3).asSep ⋆
           (CryptoRegionV2.word (spF + 412#32) 10 vW).asSep ⋆
           (CryptoRegionV2.word (spF + 452#32) 10 s452_2).asSep ⋆
           (CryptoRegionV2.word (spF + 492#32) 10 s492_2).asSep ⋆
           (CryptoRegionV2.word (spF + 572#32) 10 chkW).asSep ⋆
           (CryptoRegionV2.word (spF + 612#32) 10 s612_3).asSep ⋆
           (CryptoRegionV2.word (spF + 652#32) 10 s652_3).asSep)) ⋆
         (CryptoRegionV2.word spF 2 p2).asSep ⋆ p692' ⋆ pTag0 ⋆ pExt0 ⋆
         (pPk ⋆ pOne ⋆ pD ⋆ (CryptoRegionV2.word 0x6001_6948#32 10 roIW).asSep ⋆ frame)) ∧
      c3.s1 = (if b3 || b4 then 1#32 else 0#32) ∧ c3.s2 = c1.s2 ∧ c3.s5 = c1.s5 ∧
      c3.s10 = c1.s10 ∧ c3.s11 = c1.s11 ∧
      feVal r2W % p25519 = r2 ∧ Fe2625TightBound (fun i => r2W i.val) := by
  intro spF u v cand check b3 b4 b0 r1 r2
  let pP2 := (CryptoRegionV2.word spF 2 p2).asSep
  let p8 := (CryptoRegionV2.word (spF + 8#32) 10 s8).asSep
  let p48 := (CryptoRegionV2.word (spF + 48#32) 10 s48).asSep
  let p88_2 := (CryptoRegionV2.word (spF + 88#32) 10 s88_2).asSep
  let p128_2 := (CryptoRegionV2.word (spF + 128#32) 10 s128_2).asSep
  let p168 := (CryptoRegionV2.word (spF + 168#32) 10 s168).asSep
  let p208 := (CryptoRegionV2.word (spF + 208#32) 10 s208).asSep
  let pY := (CryptoRegionV2.word (spF + 248#32) 10 yW).asSep
  let pY2 := (CryptoRegionV2.word (spF + 288#32) 10 y2W).asSep
  let p328_2 := (CryptoRegionV2.word (spF + 328#32) 10 s328_2).asSep
  let p368 := (CryptoRegionV2.word (spF + 368#32) 1 s368).asSep
  let pU := (CryptoRegionV2.word (spF + 372#32) 10 uW).asSep
  let pV := (CryptoRegionV2.word (spF + 412#32) 10 vW).asSep
  let p452_2 := (CryptoRegionV2.word (spF + 452#32) 10 s452_2).asSep
  let p492_2 := (CryptoRegionV2.word (spF + 492#32) 10 s492_2).asSep
  let pCand := (CryptoRegionV2.word (spF + 532#32) 10 candW).asSep
  let pChk := (CryptoRegionV2.word (spF + 572#32) 10 chkW).asSep
  let p612_2 := (CryptoRegionV2.word (spF + 612#32) 10 s612_2).asSep
  let p652_2 := (CryptoRegionV2.word (spF + 652#32) 10 s652_2).asSep
  let pI := (CryptoRegionV2.word 0x6001_6948#32 10 roIW).asSep
  let bLowA := pP2 ⋆ p168 ⋆ p208
  let bLowB := p8 ⋆ p48
  let bOutNoI := p692' ⋆ pPk ⋆ pTag0 ⋆ pExt0 ⋆ frame
  let bV4549 := pV ⋆ p452_2 ⋆ p492_2
  let bKeep3a := bV4549 ⋆ pY2 ⋆ pOne ⋆ pD ⋆ bLowA ⋆ bOutNoI
  let frP3a := bLowB ⋆ p128_2 ⋆ pY ⋆ p328_2 ⋆ p368 ⋆ bKeep3a
  obtain ⟨sP3a, calW3a, s88_3a, uW3, r1W, s612_3, s652_3, hAtP3a, hR1Val, hR1T⟩ :=
    decompress_phase3a frP3a hSpAl hSpWrap hUVal hUT hCandVal hCandT hChkVal (hAtP2.reframe (by
      let pC := (CryptoRegionV2.word spBase 428 calW2).asSep
      let bKeep2 := pY ⋆ pY2 ⋆ pOne ⋆ pD ⋆ (bLowA ⋆ bLowB) ⋆ p368 ⋆ (pI ⋆ bOutNoI)
      have h1 : bKeep2 = bLowB ⋆ pY ⋆ p368 ⋆ pI ⋆ (pY2 ⋆ pOne ⋆ pD ⋆ bLowA ⋆ bOutNoI) := by
        dsimp only [bKeep2]; ac_rfl
      have h2 : pC ⋆ p88_2 ⋆ p128_2 ⋆ p328_2 ⋆ pU ⋆ pV ⋆ p452_2 ⋆ p492_2 ⋆ pCand ⋆ pChk ⋆
          p612_2 ⋆ p652_2 =
          (pC ⋆ p88_2 ⋆ pU ⋆ pCand ⋆ pChk ⋆ p612_2 ⋆ p652_2) ⋆ p128_2 ⋆ p328_2 ⋆ bV4549 := by
        have ha : pC ⋆ p88_2 ⋆ p128_2 ⋆ p328_2 ⋆ pU ⋆ pV ⋆ p452_2 ⋆ p492_2 =
            (pC ⋆ p88_2 ⋆ pU) ⋆ p128_2 ⋆ p328_2 ⋆ bV4549 := by dsimp only [bV4549]; ac_rfl
        rw [ha]; ac_rfl
      change (pC ⋆ p88_2 ⋆ p128_2 ⋆ p328_2 ⋆ pU ⋆ pV ⋆ p452_2 ⋆ p492_2 ⋆ pCand ⋆ pChk ⋆ p612_2 ⋆
        p652_2) ⋆ bKeep2 = (pC ⋆ p88_2 ⋆ pU ⋆ pCand ⋆ pChk ⋆ p612_2 ⋆ p652_2) ⋆ pI ⋆ frP3a
      rw [h1, h2]; dsimp only [frP3a, bKeep3a]; ac_rfl))
  let pU3 := (CryptoRegionV2.word (spF + 372#32) 10 uW3).asSep
  let p612_3 := (CryptoRegionV2.word (spF + 612#32) 10 s612_3).asSep
  let p652_3 := (CryptoRegionV2.word (spF + 652#32) 10 s652_3).asSep
  let bHi3 := pU3 ⋆ pV ⋆ p452_2 ⋆ p492_2 ⋆ pChk ⋆ p612_3 ⋆ p652_3
  let bRoOut := pPk ⋆ pOne ⋆ pD ⋆ pI ⋆ frame
  let frP3b := bHi3 ⋆ pY2 ⋆ bLowA ⋆ (p692' ⋆ pTag0 ⋆ pExt0 ⋆ bRoOut)
  obtain ⟨sP3, calW3, r2W, s328_3, s368_3, hAtP3, hR2Val, hR2T⟩ :=
    decompress_phase3b (b3 := b3) (b4 := b4) frP3b hSpAl hSpWrap rfl rfl hR1Val hR1T
      (hAtP3a.reframe (by
        let pC := (CryptoRegionV2.word spBase 428 calW3a).asSep
        let p88_3a := (CryptoRegionV2.word (spF + 88#32) 10 s88_3a).asSep
        let pR1 := (CryptoRegionV2.word (spF + 532#32) 10 r1W).asSep
        have hH : pU3 ⋆ bV4549 ⋆ pChk ⋆ p612_3 ⋆ p652_3 = bHi3 := by
          dsimp only [bHi3, bV4549]; ac_rfl
        have hO : pOne ⋆ pD ⋆ pI ⋆ bOutNoI = p692' ⋆ pTag0 ⋆ pExt0 ⋆ bRoOut := by
          dsimp only [bOutNoI, bRoOut]; ac_rfl
        have hB : pU3 ⋆ pChk ⋆ p612_3 ⋆ p652_3 ⋆ pI ⋆ bKeep3a = frP3b := by
          dsimp only [bKeep3a, frP3b]; rw [← hH, ← hO]; ac_rfl
        change pC ⋆ p88_3a ⋆ pU3 ⋆ pR1 ⋆ pChk ⋆ p612_3 ⋆ p652_3 ⋆ pI ⋆ frP3a =
          pC ⋆ p8 ⋆ p48 ⋆ p88_3a ⋆ p128_2 ⋆ pY ⋆ p328_2 ⋆ p368 ⋆ pR1 ⋆ frP3b
        have hL : pC ⋆ p88_3a ⋆ pU3 ⋆ pR1 ⋆ pChk ⋆ p612_3 ⋆ p652_3 ⋆ pI ⋆ frP3a =
            (pC ⋆ p88_3a ⋆ pR1) ⋆ (bLowB ⋆ p128_2 ⋆ pY ⋆ p328_2 ⋆ p368) ⋆
            (pU3 ⋆ pChk ⋆ p612_3 ⋆ p652_3 ⋆ pI ⋆ bKeep3a) := by
          dsimp only [frP3a]; ac_rfl
        rw [hL, hB]; dsimp only [bLowB]; ac_rfl))
  let pC3 := (CryptoRegionV2.word spBase 428 calW3).asSep
  let pR2_8 := (CryptoRegionV2.word (spF + 8#32) 10 r2W).asSep
  let pY48 := (CryptoRegionV2.word (spF + 48#32) 10 yW).asSep
  let pR2_88 := (CryptoRegionV2.word (spF + 88#32) 10 r2W).asSep
  let pY128 := (CryptoRegionV2.word (spF + 128#32) 10 yW).asSep
  let p328_3 := (CryptoRegionV2.word (spF + 328#32) 10 s328_3).asSep
  let p368_3 := (CryptoRegionV2.word (spF + 368#32) 1 s368_3).asSep
  let pR2_532 := (CryptoRegionV2.word (spF + 532#32) 10 r2W).asSep
  let bXY := pR2_8 ⋆ pY48 ⋆ pR2_88 ⋆ pY128
  let bMid3 := pY ⋆ pY2 ⋆ p328_3 ⋆ p368_3 ⋆ pR2_532 ⋆ bHi3
  refine ⟨sP3, _, calW3, r2W, s328_3, s368_3, uW3, s612_3, s652_3, hAtP3.reframe ?_,
    rfl, rfl, rfl, rfl, rfl, hR2Val, hR2T⟩
  have h1 : pC3 ⋆ pR2_8 ⋆ pY48 ⋆ pR2_88 ⋆ pY128 = pC3 ⋆ bXY := by dsimp only [bXY]; ac_rfl
  have h2 : (pC3 ⋆ bXY) ⋆ pY ⋆ p328_3 ⋆ p368_3 ⋆ pR2_532 ⋆ frP3b =
      pC3 ⋆ bXY ⋆ p168 ⋆ p208 ⋆ bMid3 ⋆ pP2 ⋆ p692' ⋆ pTag0 ⋆ pExt0 ⋆ bRoOut := by
    have ha : pY ⋆ p328_3 ⋆ p368_3 ⋆ pR2_532 ⋆ bHi3 ⋆ pY2 = bMid3 := by
      dsimp only [bMid3]; ac_rfl
    dsimp only [frP3b, bLowA]; rw [← ha]; ac_rfl
  change pC3 ⋆ pR2_8 ⋆ pY48 ⋆ pR2_88 ⋆ pY128 ⋆ pY ⋆ p328_3 ⋆ p368_3 ⋆ pR2_532 ⋆ frP3b =
    pC3 ⋆ bXY ⋆ p168 ⋆ p208 ⋆ bMid3 ⋆ pP2 ⋆ p692' ⋆ pTag0 ⋆ pExt0 ⋆ bRoOut
  rw [h1]; exact h2

private theorem decompress_phases0_to_3 (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase outPtr pkPtr ra : BitVec 32)
    (stackW tagInit xInit yInit zInit tInit : Nat → BitVec 32) (pk : Nat → UInt8)
    (hPc : st.mach.pc = pc64 PC_VERIFYING_KEY_NEW)
    (hSp : st.mach.data.regs.get .sp = spBase + 2448#32)
    (hA0 : st.mach.data.regs.get .a0 = outPtr) (hA1 : st.mach.data.regs.get .a1 = pkPtr)
    (hRa : st.mach.data.regs.get .ra = ra)
    (hSpAl : spBase.toNat % 4 = 0) (hSpWrap : spBase.toNat + 2448 < 2 ^ 32)
    (hPkWrap : pkPtr.toNat + 32 ≤ 2 ^ 32)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 612 stackW).asSep ⋆
      (CryptoRegionV2.word outPtr 1 tagInit).asSep ⋆
      ExtPointRegion (outPtr + 4#32) xInit yInit zInit tInit ⋆
      (CryptoRegionV2.byte pkPtr 32 pk).asSep ⋆
      (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
      (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
      (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ frame) :
    let spF := spBase + 1712#32
    let cInit := cal12OfRf st.mach.data.regs
    let y := (leBytesToNat ((List.range 32).map pk) % 2 ^ 255) % p25519
    let res := dalekDecompressSpec pk
    let u := feSub (feSqr y) 1
    let v := feAdd (feMul edD (feSqr y)) 1
    let cand := dalekDecompressCand y
    let check := feMul v (feSqr cand)
    let r1 := if decide (check = feNeg u) || decide (check = feMul (feNeg u) edSqrtM1)
      then feMul cand edSqrtM1 else cand
    let r2 := if r1 % 2 = 1 then feNeg r1 else r1
    ∃ (sP3 : MmioState 32) (c3 : CurveCal12)
      (calW3 p2 r2W yW s168 s208 y2W s328_3 s368_3 uW3 vW s452_2 s492_2 chkW s612_3
        s652_3 : Nat → BitVec 32),
      CurveAt env st sP3 0x60011622#32 spF c3
        ((CryptoRegionV2.word spBase 428 calW3).asSep ⋆
         ((CryptoRegionV2.word (spF + 8#32) 10 r2W).asSep ⋆
          (CryptoRegionV2.word (spF + 48#32) 10 yW).asSep ⋆
          (CryptoRegionV2.word (spF + 88#32) 10 r2W).asSep ⋆
          (CryptoRegionV2.word (spF + 128#32) 10 yW).asSep) ⋆
         (CryptoRegionV2.word (spF + 168#32) 10 s168).asSep ⋆
         (CryptoRegionV2.word (spF + 208#32) 10 s208).asSep ⋆
         ((CryptoRegionV2.word (spF + 248#32) 10 yW).asSep ⋆
          (CryptoRegionV2.word (spF + 288#32) 10 y2W).asSep ⋆
          (CryptoRegionV2.word (spF + 328#32) 10 s328_3).asSep ⋆
          (CryptoRegionV2.word (spF + 368#32) 1 s368_3).asSep ⋆
          (CryptoRegionV2.word (spF + 532#32) 10 r2W).asSep ⋆
          ((CryptoRegionV2.word (spF + 372#32) 10 uW3).asSep ⋆
           (CryptoRegionV2.word (spF + 412#32) 10 vW).asSep ⋆
           (CryptoRegionV2.word (spF + 452#32) 10 s452_2).asSep ⋆
           (CryptoRegionV2.word (spF + 492#32) 10 s492_2).asSep ⋆
           (CryptoRegionV2.word (spF + 572#32) 10 chkW).asSep ⋆
           (CryptoRegionV2.word (spF + 612#32) 10 s612_3).asSep ⋆
           (CryptoRegionV2.word (spF + 652#32) 10 s652_3).asSep)) ⋆
         (CryptoRegionV2.word spF 2 p2).asSep ⋆
         (CryptoRegionV2.word (spF + 692#32) 11 (saved11Of ra cInit)).asSep ⋆
         (CryptoRegionV2.word outPtr 1 tagInit).asSep ⋆
         ExtPointRegion (outPtr + 4#32) xInit yInit zInit tInit ⋆
         ((CryptoRegionV2.byte pkPtr 32 pk).asSep ⋆
          (CryptoRegionV2.word 0x6001_6830#32 10 roOneW).asSep ⋆
          (CryptoRegionV2.word 0x6001_6920#32 10 roDW).asSep ⋆
          (CryptoRegionV2.word 0x6001_6948#32 10 roIW).asSep ⋆ frame)) ∧
      c3.s1 = (if res.1 then 1#32 else 0#32) ∧ c3.s2 = outPtr ∧
      c3.s5 = (pk 31).toBitVec.zeroExtend 32 ∧ c3.s10 = cInit.s10 ∧ c3.s11 = cInit.s11 ∧
      feVal yW % p25519 = y ∧ Fe2625TightBound (fun i => yW i.val) ∧
      feVal r2W % p25519 = r2 ∧ Fe2625TightBound (fun i => r2W i.val) := by
  intro spF cInit y res u v cand check r1 r2
  obtain ⟨sP2, c1, calW2, p2, s8, s48, s88_2, s128_2, s168, s208, yW, y2W, s328_2, s368, uW, vW,
    s452_2, s492_2, candW, chkW, s612_2, s652_2, hAtP2, hC1S2, hC1S5, hC1S10, hC1S11, hYVal, hYT,
    hUVal, hUT, hCandVal, hCandT, hChkVal⟩ :=
    decompress_phases0_to_2 env st frame spBase outPtr pkPtr ra stackW tagInit xInit yInit zInit
      tInit pk hPc hSp hA0 hA1 hRa hSpAl hSpWrap hPkWrap hMem
  obtain ⟨sP3, c3, calW3, r2W, s328_3, s368_3, uW3, s612_3, s652_3, hAtP3, hC3S1, hS2, hS5,
    hS10, hS11, hR2Val, hR2T⟩ :=
    decompress_phase3_comb
      (CryptoRegionV2.word (spF + 692#32) 11 (saved11Of ra cInit)).asSep
      (CryptoRegionV2.word outPtr 1 tagInit).asSep
      (ExtPointRegion (outPtr + 4#32) xInit yInit zInit tInit)
      (CryptoRegionV2.byte pkPtr 32 pk).asSep
      (CryptoRegionV2.word 0x6001_6830#32 10 roOneW).asSep
      (CryptoRegionV2.word 0x6001_6920#32 10 roDW).asSep
      frame hSpAl hSpWrap hUVal hUT hCandVal hCandT hChkVal hAtP2
  exact ⟨sP3, c3, calW3, p2, r2W, yW, s168, s208, y2W, s328_3, s368_3, uW3, vW, s452_2, s492_2,
    chkW, s612_3, s652_3, hAtP3,
    hC3S1.trans (congrArg (fun b => if b then (1#32 : BitVec 32) else 0#32)
      (dalekDecompressSpec_fst_eq pk)),
    hS2.trans hC1S2, hS5.trans hC1S5, hS10.trans hC1S10, hS11.trans hC1S11,
    hYVal, hYT, hR2Val, hR2T⟩

/-- **End-to-End Zero-Assumption Machine-Code Verification of `CompressedEdwardsY::decompress`
(`0x6001_1232` = `PC_VERIFYING_KEY_NEW`, 391 RV32IMAC insns) on `bao1x-boot0.img`:**
Executes `Boot0Steps` from `PC_VERIFYING_KEY_NEW` to exact return PC `ra` with zero MMIO events,
preserves `sp`, ALL 12 `rvCalleeSaved`, `pk`, `.rodata`, and arbitrary `frame`, writes
`tag = if (dalekDecompressSpec pk).1 then 1#32 else 0#32` to `outPtr`, and whenever accepted
(`tag = 1#32`), writes tight-bounded extended coordinates `(X, Y, Z, T)` at `outPtr + 4`
satisfying `ExtPoint.Valid`, `ExtPoint.OnCurve`, `Z = 1`, `T = feMul X Y`, `Y = yRaw % p25519`,
`X ≠ 0 → X % 2 = (pk 31).toNat / 128`. Faithfully captures `curve25519-dalek`'s non-canonical
`yRaw ≥ p25519` modular reduction (`fe2625_reduce`) and negative-zero `(X = 0, sign = 1)`
acceptance, proving exact equivalence to RFC 8032 `Ed25519.Spec.edPointDecode` on canonical inputs
(`yRaw < p25519 ∧ ¬(X = 0 ∧ sign = 1)` / `¬edIsSmallOrder`) — sound for both the 4 canonical
burned-in root keys and `verify_prehashed`/`verify_strict` (`memcmp` vs canonical `edPointEncode`
via `edPointDecode_edPointEncode`). -/
public theorem bao1xBoot0_decompress_correct (env : MmioEnv 32)
    (st : MmioState 32) (frame : Mem 32 → Prop)
    (spBase outPtr pkPtr ra : BitVec 32)
    (stackW tagInit xInit yInit zInit tInit : Nat → BitVec 32) (pk : Nat → UInt8)
    (hPc : st.mach.pc = pc64 PC_VERIFYING_KEY_NEW)
    (hSp : st.mach.data.regs.get .sp = spBase + 2448#32)
    (hA0 : st.mach.data.regs.get .a0 = outPtr) (hA1 : st.mach.data.regs.get .a1 = pkPtr)
    (hRa : st.mach.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSpAl : spBase.toNat % 4 = 0) (hSpWrap : spBase.toNat + 2448 < 2 ^ 32)
    (hOutAl : outPtr.toNat % 4 = 0) (hOutWrap : outPtr.toNat + 164 < 2 ^ 32)
    (hPkWrap : pkPtr.toNat + 32 ≤ 2 ^ 32)
    (hMem : st.mach.data.dmem =⋆
      (CryptoRegionV2.word spBase 612 stackW).asSep ⋆
      (CryptoRegionV2.word outPtr 1 tagInit).asSep ⋆
      ExtPointRegion (outPtr + 4#32) xInit yInit zInit tInit ⋆
      (CryptoRegionV2.byte pkPtr 32 pk).asSep ⋆
      (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
      (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
      (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ frame) :
    let res := dalekDecompressSpec pk
    let tag : BitVec 32 := if res.1 then 1#32 else 0#32
    let yRaw := leBytesToNat ((List.range 32).map pk) % 2 ^ 255
    let sign := (pk 31).toNat / 128
    ∃ (k : Nat) (st' : MmioState 32) (stackW' xW yW zW tW : Nat → BitVec 32),
      Boot0Steps env k st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs.get .sp = spBase + 2448#32 ∧
      (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
      (st'.mach.data.dmem =⋆
        (CryptoRegionV2.word spBase 612 stackW').asSep ⋆
        (CryptoRegionV2.word outPtr 1 (fun _ => tag)).asSep ⋆
        ExtPointRegion (outPtr + 4#32) xW yW zW tW ⋆
        (CryptoRegionV2.byte pkPtr 32 pk).asSep ⋆
        (CryptoRegionV2.rodata RODATA_FE2625_ONE_OFF 40).asSep ⋆
        (CryptoRegionV2.rodata RODATA_EDWARDS_D_OFF 40).asSep ⋆
        (CryptoRegionV2.rodata RODATA_SQRT_M1_OFF 40).asSep ⋆ frame) ∧
      (res.1 = true →
        Fe2625TightBound (fun i => xW i.val) ∧ Fe2625TightBound (fun i => yW i.val) ∧
        Fe2625TightBound (fun i => zW i.val) ∧ Fe2625TightBound (fun i => tW i.val) ∧
        feVal xW % p25519 = res.2.X ∧ feVal yW % p25519 = res.2.Y ∧
        feVal zW % p25519 = 1 ∧ feVal tW % p25519 = res.2.T ∧
        res.2.Valid ∧ res.2.Z = 1 ∧ res.2.T = feMul res.2.X res.2.Y ∧
        res.2.Y = yRaw % p25519 ∧ (res.2.X ≠ 0 → res.2.X % 2 = sign)) ∧
      (∀ Q, edPointDecode ((List.range 32).map pk) = some Q → tag = 1#32 ∧ res.2 = Q) ∧
      (tag = 1#32 → yRaw < p25519 → ¬(res.2.X = 0 ∧ sign = 1) →
        edPointDecode ((List.range 32).map pk) = some res.2) ∧
      (tag = 1#32 → yRaw < p25519 → ¬edIsSmallOrder res.2 →
        edPointDecode ((List.range 32).map pk) = some res.2) := by
  intro res tag yRaw sign
  let spF := spBase + 1712#32
  let cInit := cal12OfRf st.mach.data.regs
  obtain ⟨sP3, c3, calW3, p2, r2W, yW, s168, s208, y2W, s328_3, s368_3, uW3, vW, s452_2, s492_2,
    chkW, s612_3, s652_3, hAtP3, hC3S1, hC1S2, hC1S5, hC1S10, hC1S11, hYVal, hYT, hR2Val, hR2T⟩ :=
    decompress_phases0_to_3 env st frame spBase outPtr pkPtr ra stackW tagInit xInit yInit zInit
      tInit pk hPc hSp hA0 hA1 hRa hSpAl hSpWrap hPkWrap hMem
  obtain ⟨sBr, hSBr, hLBr, hPcBr, hRBr, hDBr⟩ :=
    boot0Step_beq env hAtP3.2.2.1 dec_beq_1622 (by decide)
  have hS1Br : sP3.mach.data.regs.get .s1 = if res.1 then 1#32 else 0#32 :=
    (congrArg CurveCal12.s1 hAtP3.2.2.2.2.1).trans hC3S1
  have hX0Br : sP3.mach.data.regs.get .x0 = 0#32 := rfl
  have hMath := dalekDecompress_sound pk
  let pC3 := (CryptoRegionV2.word spBase 428 calW3).asSep
  let pP2 := (CryptoRegionV2.word spF 2 p2).asSep
  let pR2_8 := (CryptoRegionV2.word (spF + 8#32) 10 r2W).asSep
  let pY48 := (CryptoRegionV2.word (spF + 48#32) 10 yW).asSep
  let pR2_88 := (CryptoRegionV2.word (spF + 88#32) 10 r2W).asSep
  let pY128 := (CryptoRegionV2.word (spF + 128#32) 10 yW).asSep
  let p168 := (CryptoRegionV2.word (spF + 168#32) 10 s168).asSep
  let p208 := (CryptoRegionV2.word (spF + 208#32) 10 s208).asSep
  let pY := (CryptoRegionV2.word (spF + 248#32) 10 yW).asSep
  let pY2 := (CryptoRegionV2.word (spF + 288#32) 10 y2W).asSep
  let p328_3 := (CryptoRegionV2.word (spF + 328#32) 10 s328_3).asSep
  let p368_3 := (CryptoRegionV2.word (spF + 368#32) 1 s368_3).asSep
  let pU3 := (CryptoRegionV2.word (spF + 372#32) 10 uW3).asSep
  let pV := (CryptoRegionV2.word (spF + 412#32) 10 vW).asSep
  let p452_2 := (CryptoRegionV2.word (spF + 452#32) 10 s452_2).asSep
  let p492_2 := (CryptoRegionV2.word (spF + 492#32) 10 s492_2).asSep
  let pR2_532 := (CryptoRegionV2.word (spF + 532#32) 10 r2W).asSep
  let pChk := (CryptoRegionV2.word (spF + 572#32) 10 chkW).asSep
  let p612_3 := (CryptoRegionV2.word (spF + 612#32) 10 s612_3).asSep
  let p652_3 := (CryptoRegionV2.word (spF + 652#32) 10 s652_3).asSep
  let p692' := (CryptoRegionV2.word (spF + 692#32) 11 (saved11Of ra cInit)).asSep
  let pTag0 := (CryptoRegionV2.word outPtr 1 tagInit).asSep
  let pExt0 := ExtPointRegion (outPtr + 4#32) xInit yInit zInit tInit
  let pPk := (CryptoRegionV2.byte pkPtr 32 pk).asSep
  let pOne := (CryptoRegionV2.word 0x6001_6830#32 10 roOneW).asSep
  let pD := (CryptoRegionV2.word 0x6001_6920#32 10 roDW).asSep
  let pI := (CryptoRegionV2.word 0x6001_6948#32 10 roIW).asSep
  let bHi3 := pU3 ⋆ pV ⋆ p452_2 ⋆ p492_2 ⋆ pChk ⋆ p612_3 ⋆ p652_3
  let bRoOut := pPk ⋆ pOne ⋆ pD ⋆ pI ⋆ frame
  let bXY0 := pR2_8 ⋆ pY48 ⋆ pR2_88 ⋆ pY128
  let bMid3 := pY ⋆ pY2 ⋆ p328_3 ⋆ p368_3 ⋆ pR2_532 ⋆ bHi3
  let mP3 := pC3 ⋆ bXY0 ⋆ p168 ⋆ p208 ⋆ bMid3 ⋆ pP2 ⋆ p692' ⋆ pTag0 ⋆ pExt0 ⋆ bRoOut
  cases hBV : res.1
  · -- INVALID PATH (`res.1 = false`, `tag = 0#32`)
    have hBrT : (sP3.mach.data.regs.get .s1 == sP3.mach.data.regs.get .x0) = true := by
      rw [hS1Br, hX0Br, hBV]; rfl
    simp only [hBrT, ↓reduceIte] at hPcBr
    have hAtBr : CurveAt env st sBr 0x600116b6#32 spF c3 mP3 :=
      ⟨⟨_, hAtP3.1.choose_spec.trans (boot0Steps_one hSBr)⟩, hLBr.trans hAtP3.2.1, hPcBr,
        by rw [hRBr]; exact hAtP3.2.2.2.1, by rw [hRBr]; exact hAtP3.2.2.2.2.1,
        by rw [hDBr]; exact hAtP3.2.2.2.2.2⟩
    obtain ⟨sE0, _, hAtE0, hRE0, hOE0⟩ :=
      aluStep_curveAt tr_dec_epi_f chk_epi_f (fun r => (r.get .a0).eval)
        0x600116b8#32 spF c3 0#32 hAtBr rfl
    let bFrm0 := pP2 ⋆ bXY0 ⋆ p168 ⋆ p208 ⋆ bMid3
    let frEpi := pC3 ⋆ bFrm0 ⋆ pExt0 ⋆ bRoOut
    obtain ⟨kF, st', hBF, hLF, hPcF, hSpF, hCalF, hMemF⟩ :=
      decompress_epilogue frEpi hSpAl hSpWrap hOutAl (by omega) hRaAl
        hC1S2 hC1S10 hC1S11 ((hRE0 .a0).trans hOE0) (hAtE0.reframe (by
          change mP3 = pTag0 ⋆ p692' ⋆ frEpi
          dsimp only [mP3, frEpi, bFrm0]; ac_rfl))
    obtain ⟨fW', hGF184⟩ := frame184_glue spF p2 r2W yW r2W yW s168 s208 yW y2W s328_3 s368_3
      uW3 vW s452_2 s492_2 r2W chkW s612_3 s652_3 (saved11Of ra cInit)
    obtain ⟨stackW', hG612⟩ := glue2 (b := spBase) (n1 := 428) (n2 := 184) calW3 fW' (by decide)
    have hTag0 : tag = 0#32 := by dsimp only [tag]; rw [hBV]; rfl
    refine ⟨kF, st', stackW', xInit, yInit, zInit, tInit, hBF, hLF, hPcF, hSpF,
      curveCalleeRegs_of_cal12_eq hCalF, ?_,
      fun h => absurd h (by decide),
      fun Q hQ => absurd (hMath.2.1 Q hQ).1 (by rw [hBV]; decide),
      fun h => absurd (hTag0.symm.trans h) (by decide),
      fun h => absurd (hTag0.symm.trans h) (by decide)⟩
    rw [rodata_one_eq_word, rodata_d_eq_word, rodata_sqrt_m1_eq_word, ← hG612,
        show BitVec.ofNat 32 (4 * 428) = 1712#32 from rfl, ← hGF184, hTag0]
    have hFrmEq : (pP2 ⋆ pR2_8 ⋆ pY48 ⋆ pR2_88 ⋆ pY128 ⋆ p168 ⋆ p208 ⋆ pY ⋆ pY2 ⋆ p328_3 ⋆
        p368_3 ⋆ pU3 ⋆ pV ⋆ p452_2 ⋆ p492_2 ⋆ pR2_532 ⋆ pChk ⋆ p612_3 ⋆ p652_3 ⋆ p692') =
        bFrm0 ⋆ p692' := by
      have hA : pP2 ⋆ pR2_8 ⋆ pY48 ⋆ pR2_88 ⋆ pY128 ⋆ p168 ⋆ p208 = pP2 ⋆ bXY0 ⋆ p168 ⋆ p208 := by
        dsimp only [bXY0]; ac_rfl
      have hB : (pP2 ⋆ bXY0 ⋆ p168 ⋆ p208) ⋆ pY ⋆ pY2 ⋆ p328_3 ⋆ p368_3 ⋆ pU3 ⋆ pV ⋆ p452_2 ⋆
          p492_2 ⋆ pR2_532 ⋆ pChk ⋆ p612_3 ⋆ p652_3 = bFrm0 := by
        have h1 : pU3 ⋆ pV ⋆ p452_2 ⋆ p492_2 ⋆ pR2_532 ⋆ pChk ⋆ p612_3 ⋆ p652_3 =
            pR2_532 ⋆ bHi3 := by dsimp only [bHi3]; ac_rfl
        have h2 : (pP2 ⋆ bXY0 ⋆ p168 ⋆ p208) ⋆ pY ⋆ pY2 ⋆ p328_3 ⋆ p368_3 ⋆
            (pR2_532 ⋆ bHi3) = bFrm0 := by dsimp only [bFrm0, bMid3]; ac_rfl
        rw [← h2, ← h1]; ac_rfl
      rw [hA, hB]
    let pTagF := (CryptoRegionV2.word outPtr 1 (fun _ => 0#32)).asSep
    change st'.mach.data.dmem =⋆ pTagF ⋆ p692' ⋆ frEpi at hMemF
    change st'.mach.data.dmem =⋆ (pC3 ⋆ (pP2 ⋆ pR2_8 ⋆ pY48 ⋆ pR2_88 ⋆ pY128 ⋆ p168 ⋆ p208 ⋆ pY ⋆
      pY2 ⋆ p328_3 ⋆ p368_3 ⋆ pU3 ⋆ pV ⋆ p452_2 ⋆ p492_2 ⋆ pR2_532 ⋆ pChk ⋆ p612_3 ⋆ p652_3 ⋆
      p692')) ⋆ pTagF ⋆ pExt0 ⋆ pPk ⋆ pOne ⋆ pD ⋆ pI ⋆ frame
    rw [hFrmEq]; exact sep_ac (by dsimp only [frEpi, bRoOut]; ac_rfl) hMemF
  · -- VALID PATH (`res.1 = true`, `tag = 1#32`)
    have hBrF : (sP3.mach.data.regs.get .s1 == sP3.mach.data.regs.get .x0) = false := by
      rw [hS1Br, hX0Br, hBV]; rfl
    simp only [hBrF, Bool.false_eq_true, ↓reduceIte] at hPcBr
    have hAtBr : CurveAt env st sBr 0x60011624#32 spF c3 mP3 :=
      ⟨⟨_, hAtP3.1.choose_spec.trans (boot0Steps_one hSBr)⟩, hLBr.trans hAtP3.2.1, hPcBr,
        by rw [hRBr]; exact hAtP3.2.2.2.1, by rw [hRBr]; exact hAtP3.2.2.2.2.1,
        by rw [hDBr]; exact hAtP3.2.2.2.2.2⟩
    let bRoNoOne := pPk ⋆ pD ⋆ pI ⋆ frame
    let frP4 := bMid3 ⋆ pP2 ⋆ p692' ⋆ pTag0 ⋆ bRoNoOne
    have hR : bRoOut = pOne ⋆ bRoNoOne := by dsimp only [bRoOut, bRoNoOne]; ac_rfl
    obtain ⟨sE0, calW49, xW, tW, hAtE0, hA0E0, hXEq, hXT, hTEq, hTT⟩ :=
      decompress_phase4_valid frP4 hSpAl hSpWrap hOutAl hOutWrap hC1S2 hC1S5 hR2Val hR2T hYVal hYT
        (hAtBr.reframe (by
          change mP3 =
            pC3 ⋆ pR2_8 ⋆ pY48 ⋆ pR2_88 ⋆ pY128 ⋆ p168 ⋆ p208 ⋆ pOne ⋆ pExt0 ⋆ frP4
          have h1 : pC3 ⋆ pR2_8 ⋆ pY48 ⋆ pR2_88 ⋆ pY128 = pC3 ⋆ bXY0 := by
            dsimp only [bXY0]; ac_rfl
          rw [h1]; dsimp only [mP3]; rw [hR]; dsimp only [frP4]; ac_rfl))
    let pC49 := (CryptoRegionV2.word spBase 428 calW49).asSep
    let pX8 := (CryptoRegionV2.word (spF + 8#32) 10 xW).asSep
    let pX88 := (CryptoRegionV2.word (spF + 88#32) 10 xW).asSep
    let pZ168 := (CryptoRegionV2.word (spF + 168#32) 10 roOneW).asSep
    let pT208 := (CryptoRegionV2.word (spF + 208#32) 10 tW).asSep
    let pExtOut := ExtPointRegion (outPtr + 4#32) xW yW roOneW tW
    let bXY1 := pX8 ⋆ pY48 ⋆ pX88 ⋆ pY128
    let bFrm1 := pP2 ⋆ bXY1 ⋆ pZ168 ⋆ pT208 ⋆ bMid3
    let frEpi := pC49 ⋆ bFrm1 ⋆ pExtOut ⋆ bRoOut
    let cOut : CurveCal12 := { c3 with s0 := if decide (sign = 1) then 1#32 else 0#32 }
    obtain ⟨kF, st', hBF, hLF, hPcF, hSpF, hCalF, hMemF⟩ :=
      decompress_epilogue (cCur := cOut) frEpi hSpAl hSpWrap hOutAl (by omega) hRaAl
        hC1S2 hC1S10 hC1S11 hA0E0 (hAtE0.reframe (by
          change pC49 ⋆ pX8 ⋆ pY48 ⋆ pX88 ⋆ pY128 ⋆ pZ168 ⋆ pT208 ⋆ pOne ⋆ pExtOut ⋆ frP4 =
            pTag0 ⋆ p692' ⋆ frEpi
          have h1 : pC49 ⋆ pX8 ⋆ pY48 ⋆ pX88 ⋆ pY128 = pC49 ⋆ bXY1 := by
            dsimp only [bXY1]; ac_rfl
          rw [h1]; dsimp only [frEpi]; rw [hR]; dsimp only [frP4, bFrm1]; ac_rfl))
    obtain ⟨fW', hGF184⟩ := frame184_glue spF p2 xW yW xW yW roOneW tW yW y2W s328_3 s368_3
      uW3 vW s452_2 s492_2 r2W chkW s612_3 s652_3 (saved11Of ra cInit)
    obtain ⟨stackW', hG612⟩ := glue2 (b := spBase) (n1 := 428) (n2 := 184) calW49 fW' (by decide)
    have hTag1 : tag = 1#32 := by dsimp only [tag]; rw [hBV]; rfl
    obtain ⟨hVld, hZ1, hTxy, hYEq, hPar⟩ := hMath.1 hBV
    refine ⟨kF, st', stackW', xW, yW, roOneW, tW, hBF, hLF, hPcF, hSpF,
      curveCalleeRegs_of_cal12_eq hCalF, ?_,
      fun _ => ⟨hXT, hYT, rodata_one_tight, hTT,
        hXEq.trans (dalekDecompressSpec_snd_X_eq pk),
        hYVal.trans (dalekDecompressSpec_snd_Y_eq pk),
        roOneW_val,
        hTEq.trans (dalekDecompressSpec_snd_T_eq pk),
        hVld, hZ1, hTxy, hYEq, hPar⟩,
      fun Q hQ => ⟨hTag1, (hMath.2.1 Q hQ).2⟩,
      fun _ hyLt hNotZ => hMath.2.2.1 hBV hyLt hNotZ,
      fun _ hyLt hNotSm => hMath.2.2.2 hBV hyLt hNotSm⟩
    rw [rodata_one_eq_word, rodata_d_eq_word, rodata_sqrt_m1_eq_word, ← hG612,
        show BitVec.ofNat 32 (4 * 428) = 1712#32 from rfl, ← hGF184, hTag1]
    have hFrmEq : (pP2 ⋆ pX8 ⋆ pY48 ⋆ pX88 ⋆ pY128 ⋆ pZ168 ⋆ pT208 ⋆ pY ⋆ pY2 ⋆ p328_3 ⋆
        p368_3 ⋆ pU3 ⋆ pV ⋆ p452_2 ⋆ p492_2 ⋆ pR2_532 ⋆ pChk ⋆ p612_3 ⋆ p652_3 ⋆ p692') =
        bFrm1 ⋆ p692' := by
      have hA : pP2 ⋆ pX8 ⋆ pY48 ⋆ pX88 ⋆ pY128 ⋆ pZ168 ⋆ pT208 =
          pP2 ⋆ bXY1 ⋆ pZ168 ⋆ pT208 := by dsimp only [bXY1]; ac_rfl
      have hB : (pP2 ⋆ bXY1 ⋆ pZ168 ⋆ pT208) ⋆ pY ⋆ pY2 ⋆ p328_3 ⋆ p368_3 ⋆ pU3 ⋆ pV ⋆ p452_2 ⋆
          p492_2 ⋆ pR2_532 ⋆ pChk ⋆ p612_3 ⋆ p652_3 = bFrm1 := by
        have h1 : pU3 ⋆ pV ⋆ p452_2 ⋆ p492_2 ⋆ pR2_532 ⋆ pChk ⋆ p612_3 ⋆ p652_3 =
            pR2_532 ⋆ bHi3 := by dsimp only [bHi3]; ac_rfl
        have h2 : (pP2 ⋆ bXY1 ⋆ pZ168 ⋆ pT208) ⋆ pY ⋆ pY2 ⋆ p328_3 ⋆ p368_3 ⋆
            (pR2_532 ⋆ bHi3) = bFrm1 := by dsimp only [bFrm1, bMid3]; ac_rfl
        rw [← h2, ← h1]; ac_rfl
      rw [hA, hB]
    let pTagF := (CryptoRegionV2.word outPtr 1 (fun _ => 1#32)).asSep
    change st'.mach.data.dmem =⋆ pTagF ⋆ p692' ⋆ frEpi at hMemF
    change st'.mach.data.dmem =⋆ (pC49 ⋆ (pP2 ⋆ pX8 ⋆ pY48 ⋆ pX88 ⋆ pY128 ⋆ pZ168 ⋆ pT208 ⋆ pY ⋆
      pY2 ⋆ p328_3 ⋆ p368_3 ⋆ pU3 ⋆ pV ⋆ p452_2 ⋆ p492_2 ⋆ pR2_532 ⋆ pChk ⋆ p612_3 ⋆ p652_3 ⋆
      p692')) ⋆ pTagF ⋆ pExtOut ⋆ pPk ⋆ pOne ⋆ pD ⋆ pI ⋆ frame
    rw [hFrmEq]; exact sep_ac (by dsimp only [frEpi, bRoOut]; ac_rfl) hMemF

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.bao1xBoot0_decompress_correct'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bao1xBoot0_decompress_correct

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
