module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS20
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS21

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Learn

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rax, Reg64.rsi, Reg64.rbp, Reg64.rdi, Reg64.rdx, Reg64.rcx, Reg64.r8, Reg64.r9,
  Reg64.rbx, Reg64.r12, Reg64.r14, Reg64.r15, Reg64.r13]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rcx), (.flag CondCode.z), (.flag CondCode.nc), (.gpr Reg64.rsi),
  (.flag CondCode.c), (.gpr Reg64.rax), (.gpr Reg64.r12), (.gpr Reg64.rbx), (.gpr Reg64.r13),
  (.gpr Reg64.r14), (.flag CondCode.nz), (.gpr Reg64.r8), (.gpr Reg64.r9), (.gpr Reg64.rdx),
  (.gpr Reg64.rdi), (.gpr Reg64.r15), (.gpr Reg64.rbp), (.slot 4 .w64), (.slot 5 .w64),
  (.slot 6 .w64), (.flag CondCode.g), (.vec RegMm.mm0), (.slot 3 .w64), (.slot 0 .w64),
  (.slot 1 .w64), (.slot 2 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_determine_new_level : x64Isa.Hints := _decH #[
  "7300100020324051001500101020010u1000X4000XyyN0000000"]
@[expose] def ext_kissat_determine_new_level : List (SigEntry × Nat) := []

@[expose] def hint_kissat_one_literal_on_conflict_level : x64Isa.Hints :=
  let h := _decH #[
  "ZG2617212805002439170A553B0C33030C04040B0C040D010D0005040D05040D050441244E33053B0F0435",
  "3C0C3C040B0005041A040C3502040D4D0B1B041A0B1B041D24021301030200240310292F05370536020706",
  "0301240104080907130103020024031D0D0A071509351A000A0D07H0015001000000000000000000000000",
  "00000254GP7N966E843HIJ5448054GN966P7E85FD0E5525O784GP7N966XUHXVIE8Y0J08a400154GY0JE8XU",
  "HXVI05200084GP7N966XUHXVIE8Y0J1D8a4110C4GYJFN966P7XUHXVIYD3E8Y9EY8DY0J10CZa6110C4GP7Y8",
  "DYJFN966XUHXVIYD3Y9EE8Y0J3B05CYeS376EYJF4GP7N966XUHXVIY0JE8YD3ZACZE5Y9EZMD0Egq9001E4GY",
  "JFP7N966XUHXVIY0JE8YD3ZACZE5Y9EZMD0EgqA00544GY0JE8XUH134210374Gb56b47aOFaL9aT7b2607Z00",
  "0244GbD8bF7bE9134A10C02023XK63443553635834410135036658344101350366YIA3013273303133740A",
  "210272203231247A8301327330313020603420323104210272C2244A22440YymWXmYWWuXvvsWWiWmWaYYWm",
  "puWdWWWkkWkkkXmWWWWWXvuYyuvL0YWWWWWWWWWWmYWWWWWWmWYXWWWWWWWaWmeaWWWWWWWWW00mWYeXXYWWWW",
  "WWWoaeWWeXYWWemXemWWYWWWYaeaYWXWWWeXWY00iWWWWWWWWWuuWWWWWWWWWaWXXuWZWWWcdWccWWWWWWWWWu",
  "yYiWW00X/+t/+/vvkXzwd////+khtl//dzv//kdjkf//x///xtdpvWX///ly/xV0008689AB2C00"]
  { h with crossData := CrossOracleS20.cd_x64_kissat_one_literal_on_conflict_level }
@[expose] def ext_kissat_one_literal_on_conflict_level : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 248),
   (("kissat_defrag_vectors_impl", [i64], []), 200),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 344),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 216)]

@[expose] def hint_kissat_eagerly_subsume_last_learned : x64Isa.Hints :=
  let h := _decH #[
  "ZE351013171D1E1B1F0D020C3B5B5B5B2D02043E2D049G0A0G0E121B0036111A06040E020A3D3C3A03040D",
  "040E010D04110A1D3C0C0E0E040D042K0D040C4A0D04210D040D0D0D060D0A0D38041D020B3E5E5E5E2D02",
  "043E2D04400A05042D05041405023L6D043D040425302D0A05L00000000CLF49B3BMD775909NJIHHFO5J0C",
  "0000CLF75909N49B3BMD7JIHHFO5J1DC0103DLF75909NOC49B3BMD7JIHHFO5J1DD01036LF75909ND75J1C6",
  "0100ALF49BMD7759NJIHHFO5J28CA0200BLF49BMD7JIHHFO759N5JY181CB0106HY2PLF49BMD7759NY18YM6",
  "YCBYD0YH6JIY5GHHFO5J1EHhW0100HY2PLF49BMD7759NY18YM6YCBYD0YH6JIY5GHHFO5J3E3DHhW0347ELF4",
  "9BMD7JIHHFO759N5JY18YM6YCBYD00EeW0000HY2PLF49BMD7JIHHFO759N5JY18YM6YCBYD0YH6Y5G1DHZmW0",
  "119BLF49BMD7JIHHFO759N5JY180B00023D75JaSC0300007aSCLF75909ND75J1D701038aSCLF75909NaVBD",
  "75J1D801032D75J0200012D75J1D201002D75J2D5202032D75J1D201023D75JcNL1D301033D75J5C153010",
  "C020A33230502361023319231404356343Y92213M2327XM2211B223482215S22500cuuWiXgusWWZWZWXsWZ",
  "kxszsWWWiWWWWuXyWiWXuWWWWWzuWWYbvYWxyXsWZkxszsWWrgL0YWWYaWmWWWnYWaWamWbWWWWWWXaeWYWWmX",
  "WWeWmWWYYWaWWWYaemWeaWWmWbWWWWWWXaWW00XWWXYWeWWWenWYeWeWYmWWWWWWmaWXWWfWoWamfWWfXaYfWW",
  "fYaeWaYWWeWYmWWWWWWmWW00YeWWaWWeYaWXWXWWoWXcfoioWWWWWYWWWWaWWWmyWWWWWayWmWWvWWeWWoWXcf",
  "oioWWWW00Zyd/zv/d///cy/vl/d/ul/////+hp/z//b+h/o/b//jypvb//ixtl/px//d/ul/////+h//V00076",
  "89AB2C00"]
  { h with crossData := CrossOracleS20.cd_x64_kissat_eagerly_subsume_last_learned }
@[expose] def ext_kissat_eagerly_subsume_last_learned : List (SigEntry × Nat) := []

@[expose] def hint_kissat_learn_clause : x64Isa.Hints :=
  let h := _decH #[
  "Z63913150816011D0D1G0505200004021G0G052C0C040202026E0E0B2000040504020B043A6G020D010G02",
  "0D240G350505241525042A25050524110A1A3A130F411101310A1A1A1A13110604111A0A24154D01050D0D",
  "0A1305351A030A0D102301030124034A21J0015001000000000000000000000016475PBNC879ID10681017",
  "475PBNC8ID79KO35E07Y83207475PBNC8ID79KO2G07Y82109475PBNC8ID79KOE6934FGC59Y842A6475PBNC",
  "8Y8O791G68102747BNC8YHGY8O795P074000747BNC8YHGY8O795P074002747BNC8YHGY8O795P074006547Y",
  "8O79BNC8165G100747BNC8ZMFYHGY8O791674101847BNC8ZMFYHGY8O79ZS6084001847BNC8ZMFYHGY8O79Z",
  "S6158410A547aG6C8Y8O79054002447aG6C8Y8O1D44112347C8BN133210F020832232162300I2312XG2221",
  "322016231472251XJ2200822B212090M2200Q2200X82251P22000YZZmcWoWXkeWXzZWmWYXWamWWdYWkeWuu",
  "cWwiiXmWYcWWWXnmWWieWuoaL0enWWWWWWWWWWWWYWWmWWWWWWWWWmmaWWWWWWYeWWW00aaWWoWWWWXWmWabae",
  "mYWfbWqeWWmonWWeYWmWWYeWWefYeWWqgWXaWWm00mWWWWWcWWWaWWWWWWWWWWWYWWYWWYWWXWXWWWWWYWWWWq",
  "mWWbWWgWW00//tt/ch//h/z+//prtc/x/jn+tl/++uy//lv+l/vvh//lavl/+ph/zt/+/V0003689AB2C00"]
  { h with crossData := CrossOracleS21.cd_x64_kissat_learn_clause }
@[expose] def ext_kissat_learn_clause : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 248),
   (("kissat_defrag_vectors_impl", [i64], []), 200),
   (("kissat_reduce", [i64, .bool], [i64]), 1320),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 408),
   (("kissat_reduce_purge", [i64], [i64]), 1144),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 216),
   (("kissat_eagerly_subsume_last_learned", [i64, i64], []), 104)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_determine_new_level,
    hint_kissat_one_literal_on_conflict_level, hint_kissat_eagerly_subsume_last_learned,
    hint_kissat_learn_clause]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 248),
   (("kissat_defrag_vectors_impl", [i64], []), 200),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 344),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 216),
   (("kissat_reduce", [i64, .bool], [i64]), 1320),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 408),
   (("kissat_reduce_purge", [i64], [i64]), 1144)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Learn
