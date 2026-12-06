/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.NvCdcl.UTbl
public import LeanQbe.T.Examples.Bitblast.NvCdcl.Shard03
public import LeanQbe.T.Examples.Bitblast.NvCdcl.Shard08
public import LeanQbe.T.Examples.Bitblast.NvCdcl.Shard11
import LeanQbe.T.FlatLemmas

/-!
# `bv2XorTwice` CDCL Checkpointed Shard12: 5300 IR steps

Kernel-checked `USlabRun` shard(s): `kissat_solve_bytes_seeded` (5300)
(`<= std3`, `0` `Proof*`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples

public section

@[expose] def shard21Args : List Nat :=
  [12337, 135, 4280, 8057, 1024, 0]

@[expose] def shard21Rets : List Nat := [20]

@[expose] def shard21In : WSlab :=
({ base := 4096, depth := 4, len := 8376, tree := (.node (.node (.node (.node (.leaf 5122315842)
  (.leaf 30064771073) (.leaf 25769803777) .zero (.leaf 8589934592) (.leaf 1) (.leaf 2) .zero) (.node
  (.leaf 8589934593) .zero (.leaf 81604378624) (.leaf 2) (.leaf 1) (.leaf 8589934597) (.leaf
  8589934592) (.leaf 21474836480)) (.node (.leaf 12884901890) (.leaf 2) (.leaf 4294967318) (.leaf 4)
  (.leaf 111669149696) (.leaf 21474836481) .zero .zero) (.node (.leaf 12472) (.leaf 4096) (.leaf
  4448) (.leaf 6448) (.leaf 4408) (.leaf 4416) (.leaf 8496) (.leaf 4544)) (.node (.leaf 12337)
  (.leaf 30064771073) (.leaf 25769803777) (.leaf 51539607554) (.leaf 2194728288506) (.leaf
  4269197492234) (.leaf 579820584960) (.leaf 1)) (.node (.leaf 8589934592) (.leaf 25769803780)
  (.leaf 98784247816) (.leaf 22) .zero .zero .zero (.leaf 17179869186)) (.node (.leaf 21474836483)
  (.leaf 38654705671) (.leaf 42949672962) (.leaf 47244640259) (.leaf 64424509453) (.leaf
  68719476740) (.leaf 73014444037) (.leaf 90194313235)) (.node (.leaf 1099511693568) (.leaf
  16777217) .zero .zero .zero .zero .zero .zero)) .zero .zero .zero .zero (.node (.node .zero .zero
  .zero .zero .zero .zero (.leaf 7) .zero) (.node .zero .zero .zero (.leaf 12884901888) .zero .zero
  .zero .zero) .zero .zero .zero .zero .zero .zero) (.node .zero (.node .zero .zero .zero .zero
  .zero .zero (.leaf 6) .zero) .zero .zero .zero .zero .zero .zero) (.node .zero .zero (.node .zero
  .zero .zero .zero .zero .zero (.leaf 42949672960) .zero) (.node .zero (.leaf 17179869184) .zero
  .zero .zero .zero .zero .zero) .zero (.node .zero .zero (.leaf 9) .zero .zero .zero .zero .zero)
  (.node .zero (.leaf 11) .zero .zero .zero .zero .zero .zero) (.node .zero .zero .zero .zero .zero
  .zero .zero (.leaf 34359738368)))) (.node (.node .zero .zero .zero (.node .zero (.leaf
  21474836480) .zero .zero .zero .zero .zero .zero) (.node .zero .zero .zero .zero .zero .zero
  (.leaf 17179869186) (.leaf 1)) (.node (.leaf 8589934592) (.leaf 42949672962) (.leaf 68719476738)
  .zero .zero .zero .zero .zero) .zero .zero) .zero .zero .zero .zero .zero .zero .zero) (.node
  (.node (.node .zero .zero .zero .zero .zero .zero (.leaf 3539941931408715776) (.leaf
  2319966279881007154)) (.node (.leaf 3615557277663502387) (.leaf 3467831280516934944) (.leaf
  2321078062128574986) (.leaf 3903811855955659312) (.leaf 2321078057832165408) (.leaf
  3251654099987341369) (.leaf 3605747366619848758) (.leaf 734122168987036960)) (.node (.leaf
  3467834579052011570) (.leaf 3616707405480668426) (.leaf 4119984638284935200) (.leaf
  3677804960540601632) (.leaf 3467826899650686240) (.leaf 3616721592175833866) (.leaf
  734122139204595744) .zero) .zero .zero .zero .zero .zero) .zero .zero .zero .zero .zero .zero
  .zero) .zero .zero .zero .zero .zero) } : WSlab)

@[expose] def shard21Out : WSlab :=
({ base := 4096, depth := 4, len := 8376, tree := (.node (.node (.node (.node (.leaf 5122315842)
  (.leaf 30064771073) (.leaf 25769803777) .zero (.leaf 8589934592) (.leaf 1) (.leaf 2) .zero) (.node
  (.leaf 8589934593) .zero (.leaf 81604378624) (.leaf 2) (.leaf 1) (.leaf 8589934597) (.leaf
  8589934592) (.leaf 21474836480)) (.node (.leaf 12884901890) (.leaf 2) (.leaf 4294967318) (.leaf 4)
  (.leaf 111669149696) (.leaf 21474836481) .zero (.leaf 5563713847938078769)) (.node (.leaf
  9223372036854775811) (.leaf 3) .zero (.leaf 4539475544231527786) .zero (.leaf 4607182148586741918)
  (.leaf 4607182418800017408) (.leaf 2)) (.node (.leaf 2) (.leaf 6) (.leaf 6) .zero (.leaf 2) .zero
  .zero .zero) (.node (.leaf 1) (.leaf 1) .zero .zero (.leaf 1) (.leaf 1) .zero .zero) (.node (.leaf
  1125917086711809) .zero .zero .zero (.leaf 239) .zero .zero .zero) .zero) .zero .zero .zero (.node
  .zero .zero .zero .zero .zero .zero (.node .zero .zero .zero .zero .zero .zero .zero (.leaf 12))
  (.node (.leaf 13) (.leaf 12472) .zero (.leaf 310) (.leaf 156) (.leaf 48) (.leaf 70) (.leaf 7736)))
  (.node (.node (.leaf 7808) (.leaf 7944) (.leaf 8000) (.leaf 8056) (.leaf 8728) (.leaf 10168)
  (.leaf 11408) (.leaf 12032)) (.node (.leaf 8168) (.leaf 2) (.leaf 1) .zero (.leaf 956) (.leaf 6)
  .zero (.leaf 1)) (.node (.leaf 8224) (.leaf 8280) (.leaf 9496) (.leaf 7824) (.leaf 9688) (.leaf
  8336) .zero (.leaf 4607182418800017408)) (.node (.leaf 13) .zero .zero (.leaf 1024) (.leaf
  1048576) (.leaf 1024) (.leaf 1) (.leaf 1)) (.node .zero (.leaf 4) (.leaf 4) (.leaf 1) (.leaf 8112)
  (.leaf 8448) (.leaf 8504) (.leaf 8560)) (.node (.leaf 7840) (.leaf 7856) (.leaf 9016) (.leaf 8392)
  (.leaf 12128) (.leaf 9792) (.leaf 52) (.leaf 8)) (.node .zero (.leaf 31) .zero (.leaf 4294967295)
  (.leaf 8) .zero (.leaf 3) (.leaf 2)) (.node .zero (.leaf 2) .zero .zero .zero .zero .zero (.leaf
  1000))) (.node (.node .zero (.leaf 1) (.leaf 39) (.leaf 4294967295) (.leaf 4294967295) (.leaf
  4294967295) .zero (.leaf 12)) (.node .zero .zero (.leaf 1000) .zero (.leaf 1000) .zero (.leaf 2)
  (.leaf 6)) (.node .zero (.leaf 1) (.leaf 4583870146949769981) (.leaf 4606388145086622462) (.leaf
  4532020465552363761) (.leaf 4607182148586741918) .zero (.leaf 12)) (.node (.leaf 12) .zero .zero
  (.leaf 7888) (.leaf 7784) (.leaf 8920) (.leaf 9592) (.leaf 8616)) (.node (.leaf 8672) (.leaf 9112)
  (.leaf 9208) (.leaf 9304) (.leaf 9400) (.leaf 7760) (.leaf 7872) (.leaf 12336)) (.node .zero .zero
  (.leaf 12336) .zero (.leaf 10048) .zero (.leaf 100) .zero) (.node .zero (.leaf 8657) (.leaf 1)
  (.leaf 43285) .zero .zero .zero (.leaf 1)) (.node (.leaf 1) .zero .zero .zero .zero .zero .zero
  .zero)) (.node (.node .zero .zero .zero .zero .zero (.leaf 3) (.leaf 5) (.leaf 280384038305792))
  (.node (.leaf 4278255616) (.leaf 18374967954648334847) .zero .zero .zero .zero .zero .zero) (.node
  .zero .zero (.leaf 1099511693568) (.leaf 16777471) .zero .zero .zero .zero) (.node (.leaf
  72340172838076673) (.leaf 17196712193) (.leaf 4913442586624) (.leaf 1144) (.leaf 4913442586624)
  .zero (.leaf 1144) (.leaf 4913442586624)) .zero (.node (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) .zero (.leaf 8589934602)) (.node (.leaf
  12884901899) (.leaf 11) .zero .zero .zero .zero (.leaf 4294967296) (.leaf 1)) (.node .zero .zero
  .zero .zero .zero (.leaf 73014444042) (.leaf 4294967295) (.leaf 34359738368)))) (.node (.node
  .zero (.node .zero .zero .zero (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf
  18446744073709551615) .zero (.leaf 8589934597) (.leaf 8) .zero .zero .zero .zero) (.node .zero
  (.leaf 34359738370) .zero .zero .zero .zero .zero .zero) (.node (.leaf 18446744073709551615)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 17179869186) (.leaf
  18446744073709551615)) (.node (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) .zero (.leaf
  51539607552) (.leaf 7)) (.node (.leaf 47244640256) .zero (.leaf 9) (.leaf 21474836480) .zero .zero
  (.leaf 2) .zero) (.node .zero .zero .zero .zero (.leaf 51539607551) (.leaf 18446744069414584330)
  (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.node (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 4294967295) .zero .zero (.leaf
  34359738413) (.leaf 34359738425) (.leaf 4294967335)) (.node (.leaf 4294967361) .zero .zero .zero
  .zero (.leaf 25769803779) (.leaf 30064771083) .zero) (.node .zero .zero .zero (.leaf 4294967298)
  (.leaf 25769803798) .zero .zero .zero) (.node .zero .zero .zero (.leaf 25769803777) (.leaf
  34359738373) (.leaf 12884901893) (.leaf 17179869192) (.leaf 38654705672)) (.node (.leaf
  47244640266) (.leaf 55834574860) (.leaf 64424509454) (.leaf 73014444048) (.leaf 81604378642)
  (.leaf 90194313236) (.leaf 98784247830) (.leaf 68719476741)) (.node (.leaf 47244640266) (.leaf
  73014444036) (.leaf 8589934595) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 21474836484)) (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  21474836481) (.leaf 34359738373) (.leaf 47244640264) (.leaf 73014444048) (.leaf
  18446744069414584323)) (.node (.leaf 21474836479) .zero .zero .zero .zero .zero .zero (.leaf
  8589934603))) (.node (.node (.leaf 34359738373) (.leaf 11) .zero .zero .zero .zero .zero .zero)
  .zero (.node .zero .zero .zero .zero .zero .zero .zero (.leaf 4294967296)) (.node (.leaf
  12884901890) (.leaf 21474836484) (.leaf 30064771078) (.leaf 38654705672) (.leaf 47244640266) .zero
  .zero .zero) (.node .zero .zero .zero .zero .zero (.leaf 4602678819172646912) .zero .zero) (.node
  (.leaf 4604180019048437078) .zero .zero (.leaf 4604930618986332160) .zero .zero (.leaf
  4605380978949069210) .zero) .zero .zero) (.node .zero .zero (.node .zero .zero .zero .zero (.leaf
  10) .zero .zero (.leaf 21474836480)) (.node .zero .zero (.leaf 5564007421553296200) (.leaf 1)
  .zero (.leaf 4607182418800017408) .zero (.leaf 4607182418800017408)) (.node .zero (.leaf
  4607182418800017408) .zero (.leaf 4607182418800017408) .zero (.leaf 500) .zero .zero) (.node
  (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615)) (.node .zero .zero .zero .zero .zero .zero
  .zero (.leaf 8589934592)) (.node (.leaf 42949672963) (.leaf 17179869187) (.leaf 8589934592) (.leaf
  12884901891) (.leaf 21474836491) (.leaf 8589934592) (.leaf 8589934595) (.leaf 21474836490)))
  (.node (.node (.leaf 8589934592) (.leaf 8589934595) (.leaf 17179869195) (.leaf 8589934592) (.leaf
  42949672963) (.leaf 68719476739) (.leaf 8589934592) (.leaf 12884901891)) (.node (.leaf
  47244640273) (.leaf 8589934592) (.leaf 47244640259) (.leaf 68719476738) (.leaf 8589934592) (.leaf
  8589934595) (.leaf 42949672977) (.leaf 8589934592)) (.node (.leaf 17179869187) (.leaf 21474836496)
  (.leaf 8589934592) (.leaf 21474836483) (.leaf 98784247825) (.leaf 8589934592) (.leaf 73014444035)
  (.leaf 17179869206)) (.node (.leaf 8589934592) (.leaf 17179869187) (.leaf 98784247824) .zero .zero
  .zero .zero .zero) .zero .zero .zero .zero) .zero (.node .zero .zero (.node .zero .zero (.leaf
  18446744069414584320) (.leaf 19327352836) (.leaf 68719476736) (.leaf 8589934616) (.leaf
  18446744069414584332) (.leaf 73014444031)) (.node (.leaf 8589934628) (.leaf 9223372109869219858)
  (.leaf 25769803779) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  9223372086246899717) (.leaf 180388626434) (.leaf 128849018883)) (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 9223372109869219839) (.leaf
  18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf 47244640255) (.leaf 47244640268)
  (.leaf 47244640274) (.leaf 42949672996) (.leaf 18446744069414584362) (.leaf 18446744073709551615)
  (.leaf 47244640255) (.leaf 47244640280)) (.node (.leaf 47244640262) (.leaf 42949672990) (.leaf
  9223372109869219840) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.node (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 3) (.leaf 51539607554) (.leaf
  180388626434))) (.node (.node (.leaf 103079215120) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 25769803779)) (.node (.leaf 77309411330)
  (.leaf 128849018883) (.leaf 154618822672) (.leaf 18446744073709551615) (.leaf
  18446744073709551615) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf
  45097156624)) (.node (.leaf 18446744069414584320) (.leaf 9223372062624579583) (.leaf 180388626442)
  (.leaf 128849018891) (.leaf 18446744073709551615) (.leaf 18446744073709551615) (.leaf 47244640255)
  (.leaf 42949672984)) (.node (.leaf 47244640268) (.leaf 47244640274) (.leaf 18446744069414584356)
  (.leaf 4294967295) .zero .zero .zero .zero) (.node (.leaf 12884901905) (.leaf 42949672990) (.leaf
  51539607554) (.leaf 68719476746) (.leaf 73014444056) (.leaf 128849018891) .zero .zero) .zero .zero
  .zero)) (.node (.node (.node .zero .zero .zero .zero .zero .zero (.leaf 3539941931408715776)
  (.leaf 2319966279881007154)) (.node (.leaf 3615557277663502387) (.leaf 3467831280516934944) (.leaf
  2321078062128574986) (.leaf 3903811855955659312) (.leaf 2321078057832165408) (.leaf
  3251654099987341369) (.leaf 3605747366619848758) (.leaf 734122168987036960)) (.node (.leaf
  3467834579052011570) (.leaf 3616707405480668426) (.leaf 4119984638284935200) (.leaf
  3677804960540601632) (.leaf 3467826899650686240) (.leaf 3616721592175833866) (.leaf
  734122139204595744) .zero) .zero .zero .zero .zero .zero) .zero .zero .zero .zero .zero .zero
  .zero) .zero .zero .zero .zero .zero) } : WSlab)

@[expose] def shard21Memo : UCallMemo :=
  { fnId := 452, args := shard21Args, memIn := shard21In,
    rets := shard21Rets, memOut := shard21Out }

private theorem shard21_eval :
    interpUMemo 4 bvCdclUTbl [shard6Memo, shard16Memo, shard20Memo] 293 []
      (pushListRev shard21Args []) Kissat.NvCdcl.uf_452 shard21In =
      some (shard21Rets, shard21Out) := by
  t_kernel_rfl

/-- Certified `USlabRun` witness for `kissat_solve_bytes_seeded` (shard 21, `5300` IR steps). -/
theorem shard21_run :
    USlabRun kbRawMod "kissat_solve_bytes_seeded" [i64, i64, i64, i64, i64, i64] [i64]
      shard21Args shard21In shard21Rets shard21Out := by
  refine USlabRun.of_interpUMemo bvCdclUTbl_compiles
    (cache := [shard6Memo, shard16Memo, shard20Memo])
    (fnId := 452) ?_ rfl rfl shard21_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · cases hsig; exact shard6_run
  · cases hsig; exact shard16_run
  · cases hsig; exact shard20_run

end

end LeanQbe.T.Examples.Bitblast.NvCdcl
