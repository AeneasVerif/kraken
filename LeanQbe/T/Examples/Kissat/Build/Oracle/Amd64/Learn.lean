module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS19
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS20

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Learn

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rax, Reg64.rsi, Reg64.rdi, Reg64.rdx, Reg64.rbp, Reg64.rcx, Reg64.r13, Reg64.r8,
  Reg64.r9, Reg64.rbx, Reg64.r12, Reg64.r14, Reg64.r15]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rcx), (.flag CondCode.z), (.flag CondCode.nc), (.gpr Reg64.rsi),
  (.flag CondCode.c), (.gpr Reg64.rax), (.gpr Reg64.r12), (.gpr Reg64.rbx), (.gpr Reg64.rdx),
  (.gpr Reg64.r14), (.flag CondCode.nz), (.gpr Reg64.r8), (.gpr Reg64.r9), (.gpr Reg64.rbp),
  (.gpr Reg64.r13), (.gpr Reg64.r15), (.gpr Reg64.rdi), (.slot 0 .w64), (.slot 3 .w64),
  (.slot 4 .w64), (.slot 5 .w64), (.slot 6 .w64), (.slot 1 .w64), (.slot 2 .w64),
  (.slot 7 .w64), (.flag CondCode.g), (.vec RegMm.mm0)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_determine_new_level : x64Isa.Hints := _decH #[
  "7300100020324051001500101020010u1000X4000XyyN0000000"]
@[expose] def ext_kissat_determine_new_level : List (SigEntry × Nat) := []

@[expose] def hint_kissat_one_literal_on_conflict_level : x64Isa.Hints :=
  let h := _decH #[
  "ZG2617212805002439170A553B0C33030C04040B0C040D010D0005040D05040D050441244E3D053B0F0435",
  "3C0C3C040B0005041A040C33020408480515041A0515041824021301030200240310292F05370536020706",
  "03012401040D09071301030200240318080A071509351A000A0807H0015001000000000000000000000000",
  "00000264G4HP7N966EI43JKL6848064G4HN966P7EI5FD0E5645O794G4HP7N966XUJXVKEIY0L09e800164G4",
  "HY0LEIXUJXVK06400094G4HP7N966XUJXVKEIY0L1E9e8110D4G4HYJFN966P7XUJXVKYDDEIY9EY8EY0L10Dc",
  "eC110D4G4HP7Y8EYJFN966XUJXVKYDDY9EEIY0L3B05DanO376HYJF4G4HP7N966XUJXVKY0LEIYDDZAMZE3ZE",
  "NY9EZM8ZMO0HZjeH001G4G4HYJFP7N966XUJXVKY0LEIYDDZAMZENY9EZM8ZMO0GXreK00554G4HY0LEIXUJ13",
  "5410384G4Hb56b47aOFaL9aT7b2608c000254G4HbDDbF7bE9135K10H72302I2333Q6344355366583441013",
  "503675834410135036792220Y2637332131864220237D22201221202251322200222072244A2244X12220U",
  "22200YymWXmYWWuXvvsWWiWmWaYYWmpuWdWWWkkWkkkXmWWWWWXvuYyuvL0YWWWWWWWWWWmYWWWWWWmWYXWWWW",
  "WWWaWmeaWWWWWWWWW00mWYeXXYWWWWWWWoaeWWeXYWWemXemWWYWWWYaeaYWXWWWeXWY00iWWWWWWWWWuuWWWW",
  "WWWWWaWXXuWZWWWcdWccWWWWWWWWWuyYiWW00X/+t/+/vvkXzwd////+khtl//dzv//kdjkf//x///xtdpvWX/",
  "//ly/xV000869ABC4600"]
  { h with crossData := CrossOracleS19.cd_x64_kissat_one_literal_on_conflict_level }
@[expose] def ext_kissat_one_literal_on_conflict_level : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 248),
   (("kissat_defrag_vectors_impl", [i64], []), 184),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 328),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 216)]

@[expose] def hint_kissat_eagerly_subsume_last_learned : x64Isa.Hints :=
  let h := _decH #[
  "YS36101318151G1B1D0A3G2504990A090G12100E3B111A0B040G020A353C3A030405040G010504110A153C",
  "0C0G0G0405042P05040C4A05042105040E05050B050A053F041A3G2504400A05042G05041405023Q6G043G",
  "040425302G0A05J00000000CLD47B3BID876909NJKHJFH5L0C0000CLD76909N47B3BID8JKHJFH5L15C0102",
  "5LD769ND85L1B50100ALD47BID8769NJKHJFH5L2FBA0200BLD47BID8JKHJFH769N5LX4F1BB0106HX5MLD47",
  "BID8769NX4FXPBXF0XGEXKBJKX89HJFH5L1GHhW0100HX5MLD47BID8769NX4FXPBXF0XGEXKBJKX89HJFH5L3",
  "G35HhW0347ELD47BID8JKHJFH769N5LX4FXPBXF0XGE0EeW0000HX5MLD47BID8JKHJFH769N5LX4FXPBXF0XG",
  "EXKBX8915HZmW0119BLD47BID8JKHJFH769N5LX4F0B00023D85LZVB0300007ZVBLD76909ND85L15701022D",
  "85L0200012D85L1G201002D85L2G5202032D85L1G201023D85LaTQ1G301033D85L5C15301090209242361B",
  "A357342300331325X0221342317Y82210B222482215X122520XscWZWgsbmWWuWuWjmWcWWWWiW+WcWWyWWWW",
  "WkyWWXYynWj+WxWrgL0mWWnWaWWWaemXWXaWWaWXWWeWmWaWeWWXXWYWWWXYaeWaYWWeWWWW00eWWemYWWWYae",
  "WoWYWXYWWmWamfWYeamWamoXamWanYaWYXWWaWYWW00oWWXWWYWnWWeWeWamWWWXWWWWYWWWekWWWWWYkWeWWi",
  "mWaWWfWWW00/X//klv///vtd+h/v/zv/+//o/b/vlo//s+fyo//sjxt/vz//p/x//V000769ABC4600"]
  { h with crossData := CrossOracleS20.cd_x64_kissat_eagerly_subsume_last_learned }
@[expose] def ext_kissat_eagerly_subsume_last_learned : List (SigEntry × Nat) := []

@[expose] def hint_kissat_learn_clause : x64Isa.Hints :=
  let h := _decH #[
  "Z63913150E160118081D0505200004021D0D052C0C040202026G0G0B2000040504020B043A6D0208010D02",
  "08240D350505241525042A25050524110A1A3A130F411101310A1A1A1A13110604111A0A24154801050808",
  "0A1305351A030A08102301030124034A21J0015001000000000000000000000016475NBHCE79I810681017",
  "475NBHCEI879KM35G07Y83207475NBHCEI879KM2D07Y82109475NBHCEI879KME6934FDC59Y842A6475NBHC",
  "EY8M791D68102747BHCEYHDY8M795N074000747BHCEYHDY8M795N074002747BHCEYHDY8M795N074006547Y",
  "8M79BHCE165G100747BHCEZMFYHDY8M791674101847BHCEZMFYHDY8M79ZS6084001847BHCEZMFYHDY8M79Z",
  "S6158410A547aG6CEY8M79054002447aG6CEY8M1844112347CEBH133210F020922232162300I2314XG2241",
  "322016231372251XJ2200822C2120A0M2200Q2200X82251P22000YZZmcWoWXkeWXzZWmWYXWamWWdYWkeWuu",
  "cWwiiXmWYcWWWXnmWWieWuoaL0enWWWWWWWWWWWWYWWmWWWWWWWWWmmaWWWWWWYeWWW00aaWWoWWWWXWmWabae",
  "mYWfbWqeWWmonWWeYWmWWYeWWefYeWWqgWXaWWm00mWWWWWcWWWaWWWWWWWWWWWYWWYWWYWWXWXWWWWWYWWWWq",
  "mWWbWWgWW00//tt/ch//h/z+//prtc/x/jn+tl/++uy//lv+l/vvh//lavl/+ph/zt/+/V000369ABC4600"]
  { h with crossData := CrossOracleS20.cd_x64_kissat_learn_clause }
@[expose] def ext_kissat_learn_clause : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 248),
   (("kissat_defrag_vectors_impl", [i64], []), 184),
   (("kissat_reduce", [i64, .bool], [i64]), 1304),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 392),
   (("kissat_reduce_purge", [i64], [i64]), 1128),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 216),
   (("kissat_eagerly_subsume_last_learned", [i64, i64], []), 104)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_determine_new_level,
    hint_kissat_one_literal_on_conflict_level, hint_kissat_eagerly_subsume_last_learned,
    hint_kissat_learn_clause]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 248),
   (("kissat_defrag_vectors_impl", [i64], []), 184),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 328),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 216),
   (("kissat_reduce", [i64, .bool], [i64]), 1304),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 392),
   (("kissat_reduce_purge", [i64], [i64]), 1128)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Learn
