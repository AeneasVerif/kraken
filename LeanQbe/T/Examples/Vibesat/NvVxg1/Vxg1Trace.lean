/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.NvKit.Shard
public import LeanQbe.T.Examples.Vibesat.NvVxg1.UTbl0
public import LeanQbe.T.Examples.Vibesat.NvVxg1.UTbl1
import LeanQbe.T.FlatLemmas

/-!
# Vibesat `3v8c` + `212 B` `VXG1` Concrete `USlabRun` Execution Trace

Kernel-checked `interpUMemo` executions (`USlabRun`) for all four stages on concrete
`WSlab` checkpoints (`d = 5`, `w = 6144`, `vmem = 32 KiB`, `212 B` `VXG1`):
1. `kissat_init_workspace` -> `hdr = 6528#64`
2. `kissat_parse_dimacs_body` (`3v8c`) -> `1#64`
3. `vibesat_verify_vxg1` (`212 B` VXG1) -> `res = 2#32` (ACCEPT),
   `stepOff = 16620#64`, `nSteps = 1#32`
4. `vibesat_commit_vxg1` (`proven_unsat = 1#32`) -> `20#64` (UNSAT) & `h->inconsistent = 1#64`.
-/

set_option autoImplicit false
namespace LeanQbe.T.Examples.Vibesat.NvVxg1
open LeanQbe.T LeanQbe.T.NvKit LeanQbe.T.Examples.Vibesat.Src.Full

public section

@[expose] def vxg3v8cBytes : List UInt8 :=
  [112, 32, 99, 110, 102, 32, 51, 32, 56, 10, 45, 49, 32, 45,
   50, 32, 45, 51, 32, 48, 10, 49, 32, 45, 50, 32, 45, 51,
   32, 48, 10, 45, 49, 32, 50, 32, 45, 51, 32, 48, 10, 49,
   32, 50, 32, 45, 51, 32, 48, 10, 45, 49, 32, 45, 50, 32,
   51, 32, 48, 10, 49, 32, 45, 50, 32, 51, 32, 48, 10, 45,
   49, 32, 50, 32, 51, 32, 48, 10, 49, 32, 50, 32, 51, 32,
   48, 10]

@[expose] def vxg212Bytes : List UInt8 :=
  [86, 88, 71, 49, 1, 0, 1, 0, 2, 0, 0, 0, 8, 0,
   0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 212, 0, 0, 0,
   0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 1, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
   2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 6, 0, 0, 0,
   1, 0, 0, 0, 6, 0, 0, 0, 12, 0, 0, 0, 1, 0,
   0, 0, 5, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0,
   4, 0, 0, 0, 24, 0, 0, 0, 1, 0, 0, 0, 3, 0,
   0, 0, 30, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0,
   36, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 42, 0,
   0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0,
   2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
   0, 0]

@[expose] def vxgCnfPtr : BitVec 64 := 4096#64
@[expose] def vxgCnfEnd : BitVec 64 := 4182#64
@[expose] def vxgWorkPtr : BitVec 64 := 4224#64
@[expose] def vxgWorkLen : BitVec 64 := 6144#64
@[expose] def vxgHdrAddr : BitVec 64 := 6528#64
@[expose] def vxgWasmBase : BitVec 64 := 16384#64
@[expose] def vxgWasmBytes : BitVec 64 := 32768#64
@[expose] def vxgOutOff : BitVec 64 := 0#64
@[expose] def vxgOutLen : BitVec 32 := 212#32
@[expose] def vxgStepOffAddr : BitVec 64 := 16620#64
@[expose] def vxgNSteps : BitVec 32 := 1#32

@[expose] def vxgInitArgs : Tup Val [i64, i64, i64, i64, i64] :=
  (vxgCnfPtr, vxgCnfEnd, vxgWorkPtr, vxgWorkLen, 16#64, ())
@[expose] def vxgParseArgs : Tup Val [i64, i64] := (vxgHdrAddr, vxgCnfEnd, ())
@[expose] def vxgVerifyArgs : Tup Val [i64, i64, i64, i64, i32] :=
  (vxgHdrAddr, vxgWasmBase, vxgWasmBytes, vxgOutOff, vxgOutLen, ())
@[expose] def vxgCommitArgs : Tup Val [i64, i64, i64, i32, i32] :=
  (vxgHdrAddr, vxgWasmBase, vxgStepOffAddr, vxgNSteps, 1#32, ())

@[expose] def vxgInitArgsNat : List Nat := [4096, 4182, 4224, 6144, 16]
@[expose] def vxgParseArgsNat : List Nat := [6528, 4182]
@[expose] def vxgVerifyArgsNat : List Nat := [6528, 16384, 32768, 0, 212]
@[expose] def vxgCommitArgsNat : List Nat := [6528, 16384, 16620, 1, 1]

@[expose] def vxgInitWrites : List (Nat × Nat) :=
  [(4096, 2320233857336680560), (4104, 2319966374336465464), (4112, 3251652850788348717),
   (4120, 3245459396329545778), (4128, 3467827981981982769), (4136, 2320247849329111306),
   (4144, 2319966374336465456), (4152, 3615581470844788787), (4160, 2319684804852855584),
   (4168, 2319646484887445554), (4176, 11201814929458), (16384, 281480098437206),
   (16392, 34359738370), (16400, 4294967296), (16408, 212),
   (16416, 771), (16432, 8589934593), (16448, 66307),
   (16464, 8589934593), (16488, 25769803783), (16496, 25769803777),
   (16504, 4294967308), (16512, 77309411333), (16520, 17179869184),
   (16528, 4294967320), (16536, 128849018883), (16544, 8589934592),
   (16552, 36), (16560, 180388626433), (16568, 1),
   (16576, 72057602627862530), (16592, 1)]

@[expose] def vxgVerifyInitWrites : List (Nat × Nat) :=
  [(4096, 2320233857336680560), (4104, 2319966374336465464), (4112, 3251652850788348717),
   (4120, 3245459396329545778), (4128, 3467827981981982769), (4136, 2320247849329111306),
   (4144, 2319966374336465456), (4152, 3615581470844788787), (4160, 2319684804852855584),
   (4168, 2319646484887445554), (4176, 11201814929458), (4224, 5563713847938078769),
   (4232, 9223372036854775808), (4272, 4607182418800017408), (4280, 4607182418800017408),
   (4288, 2), (4296, 2), (4304, 6),
   (4312, 6), (4328, 2), (6528, 3),
   (6536, 8), (6544, 4182), (6560, 252),
   (6568, 126), (6576, 48), (6584, 33),
   (6592, 7680), (6600, 7704), (6608, 7760),
   (6616, 7776), (6624, 7792), (6632, 7984),
   (6640, 8592), (6648, 9600), (6656, 10104),
   (6664, 7824), (6696, 16), (6704, 4294967295),
   (6728, 7840), (6736, 7856), (6744, 8176),
   (6752, 7712), (6760, 8224), (6768, 7872),
   (6784, 4607182418800017408), (6792, 4), (6816, 1024),
   (6824, 1048576), (6832, 1024), (6840, 1),
   (6848, 1), (6888, 7808), (6896, 7904),
   (6904, 7920), (6912, 7936), (6920, 7720),
   (6928, 7728), (6936, 8056), (6944, 7888),
   (6952, 10200), (6960, 8256), (6968, 42),
   (6976, 8), (7008, 4294967295), (7016, 8),
   (7104, 1000), (7144, 2), (7152, 2),
   (7160, 3), (7168, 3), (7192, 1000),
   (7208, 1000), (7224, 2), (7232, 6),
   (7248, 1), (7264, 4607182418800017408), (7280, 4607182418800017408),
   (7296, 3), (7304, 3), (7320, 3),
   (7328, 7744), (7336, 7696), (7344, 8032),
   (7352, 8200), (7360, 7952), (7368, 7968),
   (7376, 8080), (7384, 8104), (7392, 8128),
   (7400, 8152), (7408, 7688), (7416, 7736),
   (7424, 10368), (7448, 10368), (7464, 8512),
   (7472, 11400714819323198481), (7480, 100), (7504, 2000),
   (7520, 5000), (7736, 65793), (7744, 4917737555065),
   (7752, 1145), (7776, 18446744073709551615), (7784, 4294967295),
   (7824, 8589934592), (7832, 4), (7856, 18446744073709551615),
   (7864, 4294967295), (7904, 4294967295), (7912, 1),
   (7920, 8589934593), (7928, 4294967295), (7936, 8589934593),
   (7944, 3), (7968, 18446744073709551615), (7976, 18446744073709551615),
   (7984, 34359738377), (7992, 34359738385), (8000, 34359738393),
   (8008, 34359738369), (8032, 4294967296), (8040, 12884901890),
   (8048, 21474836484), (8056, 3), (8064, 8589934593),
   (8184, 4602678819172646912), (8192, 4604180019048437078), (8352, 6),
   (8376, 12884901888), (8512, 18446744073709551615), (8520, 18446744073709551615),
   (8528, 18446744073709551615), (8536, 18446744073709551615), (8544, 18446744073709551615),
   (8552, 18446744073709551615), (8560, 18446744073709551615), (8568, 18446744073709551615),
   (8592, 8589934592), (8600, 4294967299), (8608, 21474836483),
   (8616, 8589934592), (8624, 3), (8632, 21474836483),
   (8640, 8589934592), (8648, 4294967299), (8656, 21474836482),
   (8664, 8589934592), (8672, 3), (8680, 21474836482),
   (8688, 8589934592), (8696, 4294967299), (8704, 17179869187),
   (8712, 8589934592), (8720, 3), (8728, 17179869187),
   (8736, 8589934592), (8744, 4294967299), (8752, 17179869186),
   (8760, 8589934592), (8768, 3), (8776, 17179869186),
   (9600, 4294967296), (9616, 4294967302), (9624, 24),
   (9632, 12884901918), (9640, 8589934598), (9648, 12884901906),
   (9656, 8589934622), (9664, 12884901930), (9672, 8589934592),
   (9680, 12884901900), (9688, 8589934616), (9696, 4294967332),
   (9704, 12), (9712, 4294967314), (9720, 36),
   (9728, 12884901930), (9736, 8589934616), (9744, 18446744069414584356),
   (9752, 18446744073709551615), (9760, 8589934591), (9768, 12),
   (9776, 4294967314), (9784, 36), (9792, 42),
   (16384, 281480098437206), (16392, 34359738370), (16400, 4294967296),
   (16408, 212), (16416, 771), (16432, 8589934593),
   (16448, 66307), (16464, 8589934593), (16488, 25769803783),
   (16496, 25769803777), (16504, 4294967308), (16512, 77309411333),
   (16520, 17179869184), (16528, 4294967320), (16536, 128849018883),
   (16544, 8589934592), (16552, 36), (16560, 180388626433),
   (16568, 1), (16576, 72057602627862530), (16592, 1)]

@[expose] def vxgCommitInitWrites : List (Nat × Nat) :=
  [(4096, 2320233857336680560), (4104, 2319966374336465464), (4112, 3251652850788348717),
   (4120, 3245459396329545778), (4128, 3467827981981982769), (4136, 2320247849329111306),
   (4144, 2319966374336465456), (4152, 3615581470844788787), (4160, 2319684804852855584),
   (4168, 2319646484887445554), (4176, 11201814929458), (4224, 5563713847938078769),
   (4232, 9223372036854775808), (4272, 4607182418800017408), (4280, 4607182418800017408),
   (4288, 2), (4296, 2), (4304, 6),
   (4312, 6), (4328, 2), (6528, 3),
   (6536, 8), (6544, 4182), (6560, 252),
   (6568, 126), (6576, 48), (6584, 33),
   (6592, 7680), (6600, 7704), (6608, 7760),
   (6616, 7776), (6624, 7792), (6632, 7984),
   (6640, 8592), (6648, 9600), (6656, 10104),
   (6664, 7824), (6696, 16), (6704, 4294967295),
   (6728, 7840), (6736, 7856), (6744, 8176),
   (6752, 7712), (6760, 8224), (6768, 7872),
   (6784, 4607182418800017408), (6792, 4), (6816, 1024),
   (6824, 1048576), (6832, 1024), (6840, 1),
   (6848, 1), (6888, 7808), (6896, 7904),
   (6904, 7920), (6912, 7936), (6920, 7720),
   (6928, 7728), (6936, 8056), (6944, 7888),
   (6952, 10200), (6960, 8256), (6968, 42),
   (6976, 8), (7008, 4294967295), (7016, 8),
   (7104, 1000), (7144, 2), (7152, 2),
   (7160, 3), (7168, 3), (7192, 1000),
   (7208, 1000), (7224, 2), (7232, 6),
   (7248, 1), (7264, 4607182418800017408), (7280, 4607182418800017408),
   (7296, 3), (7304, 3), (7320, 3),
   (7328, 7744), (7336, 7696), (7344, 8032),
   (7352, 8200), (7360, 7952), (7368, 7968),
   (7376, 8080), (7384, 8104), (7392, 8128),
   (7400, 8152), (7408, 7688), (7416, 7736),
   (7424, 10368), (7448, 10368), (7464, 8512),
   (7472, 11400714819323198481), (7480, 100), (7504, 2000),
   (7520, 5000), (7736, 65793), (7744, 4917737555065),
   (7752, 1145), (7776, 18446744073709551615), (7784, 4294967295),
   (7824, 8589934592), (7832, 4), (7856, 18446744073709551615),
   (7864, 4294967295), (7904, 4294967295), (7912, 1),
   (7920, 8589934593), (7928, 4294967295), (7936, 8589934593),
   (7944, 3), (7968, 18446744073709551615), (7976, 18446744073709551615),
   (7984, 34359738377), (7992, 34359738385), (8000, 34359738393),
   (8008, 34359738369), (8032, 4294967296), (8040, 12884901890),
   (8048, 21474836484), (8056, 3), (8064, 8589934593),
   (8184, 4602678819172646912), (8192, 4604180019048437078), (8352, 6),
   (8376, 12884901888), (8512, 18446744073709551615), (8520, 18446744073709551615),
   (8528, 18446744073709551615), (8536, 18446744073709551615), (8544, 18446744073709551615),
   (8552, 18446744073709551615), (8560, 18446744073709551615), (8568, 18446744073709551615),
   (8592, 8589934592), (8600, 4294967299), (8608, 21474836483),
   (8616, 8589934592), (8624, 3), (8632, 21474836483),
   (8640, 8589934592), (8648, 4294967299), (8656, 21474836482),
   (8664, 8589934592), (8672, 3), (8680, 21474836482),
   (8688, 8589934592), (8696, 4294967299), (8704, 17179869187),
   (8712, 8589934592), (8720, 3), (8728, 17179869187),
   (8736, 8589934592), (8744, 4294967299), (8752, 17179869186),
   (8760, 8589934592), (8768, 3), (8776, 17179869186),
   (9600, 4294967296), (9616, 4294967302), (9624, 24),
   (9632, 12884901918), (9640, 8589934598), (9648, 12884901906),
   (9656, 8589934622), (9664, 12884901930), (9672, 8589934592),
   (9680, 12884901900), (9688, 8589934616), (9696, 4294967332),
   (9704, 12), (9712, 4294967314), (9720, 36),
   (9728, 12884901930), (9736, 8589934616), (9744, 18446744069414584356),
   (9752, 18446744073709551615), (9760, 8589934591), (9768, 12),
   (9776, 4294967314), (9784, 36), (9792, 42),
   (16384, 281480098437206), (16392, 34359738370), (16400, 4294967296),
   (16408, 212), (16416, 771), (16432, 8589934593),
   (16448, 66307), (16464, 8589934593), (16488, 25769803783),
   (16496, 25769803777), (16504, 4294967308), (16512, 77309411333),
   (16520, 17179869184), (16528, 4294967320), (16536, 128849018883),
   (16544, 8589934592), (16552, 36), (16560, 180388626433),
   (16568, 1), (16576, 72057602627862530), (16592, 1),
   (16608, 450971566230), (16616, 824633786625), (16624, 4294967296),
   (16632, 2), (16640, 8589934593)]

@[expose] def vxgEmptySlab : WSlab := WSlab.ofBytes 4096#64 5 45056 []
@[expose] def vxgSlab0 : WSlab :=
  ({ base := 4096, depth := 5, len := 45056, tree := (.node (.node (.node (.node (.node (.leaf
  2320233857336680560) (.leaf 2319966374336465464) (.leaf 3251652850788348717) (.leaf
  3245459396329545778) (.leaf 3467827981981982769) (.leaf 2320247849329111306) (.leaf
  2319966374336465456) (.leaf 3615581470844788787)) (.node (.leaf 2319684804852855584) (.leaf
  2319646484887445554) (.leaf 11201814929458) .zero .zero .zero .zero .zero) .zero .zero .zero
  .zero .zero .zero) .zero .zero .zero .zero .zero .zero .zero) .zero .zero (.node (.node (.node
  (.leaf 281480098437206) (.leaf 34359738370) (.leaf 4294967296) (.leaf 212) (.leaf 771) .zero
  (.leaf 8589934593) .zero) (.node (.leaf 66307) .zero (.leaf 8589934593) .zero .zero (.leaf
  25769803783) (.leaf 25769803777) (.leaf 4294967308)) (.node (.leaf 77309411333) (.leaf
  17179869184) (.leaf 4294967320) (.leaf 128849018883) (.leaf 8589934592) (.leaf 36) (.leaf
  180388626433) (.leaf 1)) (.node (.leaf 72057602627862530) .zero (.leaf 1) .zero .zero .zero
  .zero .zero) .zero .zero .zero .zero) .zero .zero .zero .zero .zero .zero .zero) .zero .zero
  .zero .zero) .zero .zero .zero .zero .zero .zero .zero) } : WSlab)
@[expose] def vxgInitOutSlab : WSlab :=
  vxgSlab0.patchWords [
    (16, 5563713847938078769), (17, 9223372036854775808), (22, 4607182418800017408),
    (23, 4607182418800017408), (24, 2), (25, 2),
    (26, 6), (27, 6), (29, 2),
    (304, 3), (305, 8), (306, 4105),
    (307, 8), (308, 252), (309, 126),
    (311, 1), (312, 7680), (313, 7704),
    (314, 7760), (315, 7776), (316, 7792),
    (317, 7984), (318, 8592), (319, 9600),
    (320, 10104), (321, 7824), (325, 16),
    (326, 4294967295), (329, 7840), (330, 7856),
    (331, 8176), (332, 7712), (333, 8224),
    (334, 7872), (336, 4607182418800017408), (337, 4),
    (340, 1024), (341, 1048576), (342, 1024),
    (343, 1), (344, 1), (349, 7808),
    (350, 7904), (351, 7920), (352, 7936),
    (353, 7720), (354, 7728), (355, 8056),
    (356, 7888), (357, 10200), (358, 8256),
    (359, 42), (360, 8), (364, 4294967295),
    (376, 1000), (380, 4294967295), (381, 4294967295),
    (382, 4294967295), (387, 1000), (389, 1000),
    (391, 2), (392, 6), (394, 1),
    (396, 4607182418800017408), (398, 4607182418800017408), (400, 3),
    (401, 3), (404, 7744), (405, 7696),
    (406, 8032), (407, 8200), (408, 7952),
    (409, 7968), (410, 8080), (411, 8104),
    (412, 8128), (413, 8152), (414, 7688),
    (415, 7736), (416, 10368), (419, 10368),
    (421, 8512), (422, 11400714819323198481), (423, 100),
    (426, 2000), (428, 5000), (455, 65793),
    (460, 18446744073709551615), (461, 4294967295), (470, 18446744073709551615),
    (471, 4294967295), (476, 18446744073709551615), (477, 4294967295),
    (478, 18446744073709551615), (479, 4294967295), (484, 18446744073709551615),
    (485, 18446744073709551615), (492, 4294967296), (493, 12884901890),
    (494, 21474836484), (552, 18446744073709551615), (553, 18446744073709551615),
    (554, 18446744073709551615), (555, 18446744073709551615), (556, 18446744073709551615),
    (557, 18446744073709551615), (558, 18446744073709551615), (559, 18446744073709551615)]
@[expose] def vxgParseOutSlab : WSlab :=
  vxgInitOutSlab.patchWords [
    (306, 4182), (307, 0), (310, 48),
    (311, 33), (365, 8), (380, 0),
    (381, 2), (382, 2), (383, 3),
    (384, 3), (403, 3), (456, 4917737555065),
    (457, 1145), (466, 8589934592), (467, 4),
    (476, 4294967295), (477, 1), (478, 8589934593),
    (480, 8589934593), (481, 3), (486, 34359738377),
    (487, 34359738385), (488, 34359738393), (489, 34359738369),
    (495, 3), (496, 8589934593), (511, 4602678819172646912),
    (512, 4604180019048437078), (532, 6), (535, 12884901888),
    (562, 8589934592), (563, 4294967299), (564, 21474836483),
    (565, 8589934592), (566, 3), (567, 21474836483),
    (568, 8589934592), (569, 4294967299), (570, 21474836482),
    (571, 8589934592), (572, 3), (573, 21474836482),
    (574, 8589934592), (575, 4294967299), (576, 17179869187),
    (577, 8589934592), (578, 3), (579, 17179869187),
    (580, 8589934592), (581, 4294967299), (582, 17179869186),
    (583, 8589934592), (584, 3), (585, 17179869186),
    (688, 4294967296), (690, 4294967302), (691, 24),
    (692, 12884901918), (693, 8589934598), (694, 12884901906),
    (695, 8589934622), (696, 12884901930), (697, 8589934592),
    (698, 12884901900), (699, 8589934616), (700, 4294967332),
    (701, 12), (702, 4294967314), (703, 36),
    (704, 12884901930), (705, 8589934616), (706, 18446744069414584356),
    (707, 18446744073709551615), (708, 8589934591), (709, 12),
    (710, 4294967314), (711, 36), (712, 42)]
@[expose] def vxgVerifyOutSlab : WSlab :=
  vxgParseOutSlab.patchWords [
    (1564, 450971566230), (1565, 824633786625), (1566, 4294967296),
    (1567, 2), (1568, 8589934593)]
@[expose] def vxgCommitOutSlab : WSlab :=
  vxgVerifyOutSlab.patchWords [
    (432, 1)]

@[expose] def applyStores : List (Nat × Nat) → WSlab → Option WSlab
  | [], s => some s
  | p :: ps, s =>
    match s.store 8 p.1 p.2 with
    | none => none
    | some s1 => applyStores ps s1

def applyMemStores : List (Nat × Nat) → Mem 64 → Mem 64
  | [], m => m
  | p :: ps, m => applyMemStores ps (storeMem m i64 (BitVec.ofNat 64 p.1) (BitVec.ofNat 64 p.2))

private theorem applyStores_rel :
    ∀ (ws : List (Nat × Nat)),
      ws.all (fun p => decide (p.1 < 2 ^ 64 ∧ p.2 < 2 ^ 64)) = true →
      ∀ {s s' : WSlab} {m : Mem 64}, s.Rel m → applyStores ws s = some s' →
      s'.Rel (applyMemStores ws m)
  | [], _, _, _, _, hrel, hst => by cases hst; exact hrel
  | (a, v) :: ps, hw, s, s', m, hrel, hst => by
    dsimp only [applyStores] at hst
    cases h1 : s.store 8 a v with
    | none => rw [h1] at hst; cases hst
    | some s1 =>
      rw [h1] at hst
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hw
      obtain ⟨⟨ha, hv⟩, hps⟩ := hw
      have har : ValRep i64 (BitVec.ofNat 64 a) a := by
        dsimp only [ValRep]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
      have hvr : ValRep i64 (BitVec.ofNat 64 v) v := by
        dsimp only [ValRep]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
      have hs1 := (WSlab.store_sound hrel (t := i64) rfl har hvr h1).2
      exact applyStores_rel ps hps hs1 hst

def vxgEmptyMem : Mem 64 :=
  (([] : List UInt8) ++ List.replicate (45056 - ([] : List UInt8).length) (0 : UInt8)).At
    4096#64
def vxgInitMem : Mem 64 := applyMemStores vxgInitWrites vxgEmptyMem
def vxgVerifyInitMem : Mem 64 := applyMemStores vxgVerifyInitWrites vxgEmptyMem
def vxgCommitInitMem : Mem 64 := applyMemStores vxgCommitInitWrites vxgEmptyMem

private theorem empty_rel : vxgEmptySlab.Rel vxgEmptyMem :=
  WSlab.ofBytes_rel 4096#64 5 45056 [] (by decide) (by decide) (by decide)

private theorem s0_apply : applyStores vxgInitWrites vxgEmptySlab = some vxgSlab0 := by
  t_kernel_rfl

private theorem verInit_apply :
    applyStores vxgVerifyInitWrites vxgEmptySlab = some vxgParseOutSlab := by
  t_kernel_rfl

private theorem cmtInit_apply :
    applyStores vxgCommitInitWrites vxgEmptySlab = some vxgVerifyOutSlab := by
  t_kernel_rfl

theorem vxgSlab0_rel : vxgSlab0.Rel vxgInitMem :=
  applyStores_rel vxgInitWrites (by decide) empty_rel s0_apply

theorem vxgVerifyInit_rel : vxgParseOutSlab.Rel vxgVerifyInitMem :=
  applyStores_rel vxgVerifyInitWrites (by decide) empty_rel verInit_apply

theorem vxgCommitInit_rel : vxgVerifyOutSlab.Rel vxgCommitInitMem :=
  applyStores_rel vxgCommitInitWrites (by decide) empty_rel cmtInit_apply

theorem vxgInitMem_cnf : vxgInitMem.loadBytes vxgCnfPtr 86 = some vxg3v8cBytes :=
  WSlab.loadBytes_eq vxgSlab0_rel (by t_kernel_rfl)

theorem vxgInitMem_vxg : vxgInitMem.loadBytes vxgWasmBase 212 = some vxg212Bytes :=
  WSlab.loadBytes_eq vxgSlab0_rel (by t_kernel_rfl)

theorem vxgVerifyInitMem_vxg : vxgVerifyInitMem.loadBytes vxgWasmBase 212 = some vxg212Bytes :=
  WSlab.loadBytes_eq vxgVerifyInit_rel (by t_kernel_rfl)

theorem vxgVerifyOutSlab_vxg :
    ∀ m', vxgVerifyOutSlab.Rel m' → m'.loadBytes vxgWasmBase 212 = some vxg212Bytes :=
  fun _ hm' => WSlab.loadBytes_eq hm' (by t_kernel_rfl)

theorem vxgCommitOutSlab_inconsistent :
    ∀ m', vxgCommitOutSlab.Rel m' → loadVal m' i64 (vxgHdrAddr + 1024#64) = some 1#64 :=
  fun _ hm' => WSlab.loadVal_of_load hm' (w := 64) (nb := 8) rfl (by t_kernel_rfl)

private theorem vxgInit_eval : interpUMemo 3 vibesatUTbl [] 291 []
    (pushListRev vxgInitArgsNat []) (UTbl.get 3 vibesatUTbl 115 |>.getD .hlt) vxgSlab0 =
    some ([6528], vxgInitOutSlab) := by t_kernel_rfl

private theorem vxgParse_eval : interpUMemo 3 vibesatUTbl [] 130 []
    (pushListRev vxgParseArgsNat []) (UTbl.get 3 vibesatUTbl 130 |>.getD .hlt)
    vxgInitOutSlab = some ([1], vxgParseOutSlab) := by t_kernel_rfl

private theorem vxgVerify_eval : interpUMemo 3 vibesatUTbl [] 152 []
    (pushListRev vxgVerifyArgsNat []) (UTbl.get 3 vibesatUTbl 463 |>.getD .hlt)
    vxgParseOutSlab = some ([2, 16620, 1], vxgVerifyOutSlab) := by t_kernel_rfl

private theorem vxgCommit_eval : interpUMemo 3 vibesatUTbl [] 1 []
    (pushListRev vxgCommitArgsNat []) (UTbl.get 3 vibesatUTbl 464 |>.getD .hlt)
    vxgVerifyOutSlab = some ([20], vxgCommitOutSlab) := by t_kernel_rfl

theorem vxgInit_run :
    USlabRun vibesatHostModule "kissat_init_workspace" [i64, i64, i64, i64, i64] [i64]
      vxgInitArgsNat vxgSlab0 [6528] vxgInitOutSlab :=
  USlabRun.of_interpUMemo vibesatUTbl_compiles (cache := []) (fnId := 115)
    (fun _ h => by cases h) rfl rfl vxgInit_eval

theorem vxgParse_run :
    USlabRun vibesatHostModule "kissat_parse_dimacs_body" [i64, i64] [i64]
      vxgParseArgsNat vxgInitOutSlab [1] vxgParseOutSlab :=
  USlabRun.of_interpUMemo vibesatUTbl_compiles (cache := []) (fnId := 130)
    (fun _ h => by cases h) rfl rfl vxgParse_eval

theorem vxgVerify_run :
    USlabRun vibesatHostModule "vibesat_verify_vxg1" [i64, i64, i64, i64, i32]
      [i32, i64, i32] vxgVerifyArgsNat vxgParseOutSlab [2, 16620, 1] vxgVerifyOutSlab :=
  USlabRun.of_interpUMemo vibesatUTbl_compiles (cache := []) (fnId := 463)
    (fun _ h => by cases h) rfl rfl vxgVerify_eval

theorem vxgCommit_run :
    USlabRun vibesatHostModule "vibesat_commit_vxg1" [i64, i64, i64, i32, i32] [i64]
      vxgCommitArgsNat vxgVerifyOutSlab [20] vxgCommitOutSlab :=
  USlabRun.of_interpUMemo vibesatUTbl_compiles (cache := []) (fnId := 464)
    (fun _ h => by cases h) rfl rfl vxgCommit_eval

end
end LeanQbe.T.Examples.Vibesat.NvVxg1
