module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS01

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Backtrack

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbx, Reg64.rdi, Reg64.r12, Reg64.r14, Reg64.r15, Reg64.rbp, Reg64.rax, Reg64.rsi,
  Reg64.rdx, Reg64.rcx, Reg64.r9, Reg64.r8, Reg64.r13]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rax), (.gpr Reg64.rsi), (.flag CondCode.nc), (.gpr Reg64.rcx), (.gpr Reg64.r8),
  (.flag CondCode.nz), (.flag CondCode.z), (.gpr Reg64.rdi), (.gpr Reg64.rdx), (.gpr Reg64.r12),
  (.gpr Reg64.r9), (.flag CondCode.c), (.gpr Reg64.rbp), (.gpr Reg64.r15), (.gpr Reg64.r14),
  (.gpr Reg64.rbx), (.slot 5 .w64), (.slot 6 .w64), (.slot 4 .w64), (.slot 9 .w64),
  (.slot 3 .w64), (.slot 8 .w64), (.gpr Reg64.r13), (.slot 11 .w64), (.slot 12 .w64),
  (.slot 10 .w64), (.slot 2 .w64), (.slot 7 .w64), (.slot 0 .w64), (.slot 1 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_deactivate_variable : x64Isa.Hints :=
  let h := _decH #[
  "YA4001021314453617050707070817191A1813080B030B2626260302040402240428022313022828171319",
  "0502090B360A2C050C0B2902040D17100003020B352E0518083303023200451090000000164F809151C368",
  "06X800344F80519104400094F805191X68X07X83X29X4A09YK00484F805191X68X07X83X2908YK00274F80",
  "5191X68X07X8307YK002000000A54FZ0CZ9DZ2CZ84105211084FZ0CZ9DZ2CZ84ZB7ZOEZ691082111020010",
  "cWcuydWckWgWuWZXuWYraiYcWepWWuXpWbgmWakdr10XWWWWWWWWWWXYWaYamWWWWWWWWWYWWWWWWWXXWmW00m",
  "XXWWmmqWaWnWYXYeWWXWWmWWaXWYafWWWWmmeW80ZWYiaZeYYWWWWWXWeWWWWaWYWWXWeWWWamWWWWYWW00d//",
  "/+/zz/+++d/mwaZhyfl//z/+///mz/vtX///++/l/F000050234500"]
  { h with crossData := CrossOracleS01.cd_x64_kissat_deactivate_variable }
@[expose] def ext_kissat_deactivate_variable : List (SigEntry × Nat) :=
  [(("kissat_bubble_down", [i64, i32], []), 72)]

@[expose] def hint_kissat_assign_at_level : x64Isa.Hints := _decH #[
  "P4A012234021435181818181818086514050426250404267303400000003B4750VGX1H918ATI6J73RKPL0B",
  "j2002A4750VGX1H918ATI6J73RK0Aj200154750VGX1H9105200I02067J2398123881233812348123581236",
  "81237872287K228832283342892942229406301326317322100426227132286322851XS6jnpoeuccWe+urg",
  "pqkC0mYYWWWWWWW00YWWeXXWWWWaXWG0mWWWWWWWWYeWWWmW00/////x/llzz////tz+V000A000"]
@[expose] def ext_kissat_assign_at_level : List (SigEntry × Nat) :=
  [(("kissat_deactivate_variable", [i64, i32, i32], []), 120)]

@[expose] def hint_kissat_assign : x64Isa.Hints := _decH #["15300030000000V0000000"]
@[expose] def ext_kissat_assign : List (SigEntry × Nat) :=
  [(("kissat_assign_at_level", [i64, i32, i32, i32], []), 216)]

@[expose] def hint_kissat_update_target_and_best_phases : x64Isa.Hints :=
  let h := _decH #[
  "X2352611141A1310080F0F2B05000502023805000B100B2B05000502023805000B100B5000000025I3GAC1",
  "NF470500016I3GAC1NF47E4106010700000013I3GAC110301000XWZWWWXmaWiWWWcYrfJ0maWWWYaYWmWWWe",
  "mWWW00eYeYYnYXWfWegaeWWY40XWWWWWWWaWWWWmWW00X/dvlxwzxy/b/lhtl//xN00001000"]
  { h with crossData := CrossOracleS01.cd_x64_kissat_update_target_and_best_phases }
@[expose] def ext_kissat_update_target_and_best_phases : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backtrack_without_updating_phases : x64Isa.Hints := _decH #[
  "XI421C17101318141A101F191D1M1830000B00000B7001010B0F0B2404023D0D0F0B012085000310000B0M",
  "080F0B0F0B762B2B60000000145J4EX9NUO4M83D40400F4EUOS9IPGK5JC7CQQHX9NKLXARMGEIAC5M83DFF0",
  "501MXCMXD8XFD4EUOS9IPGK5JC7CQQHX9NKLXARMGEIACXGFXK1XE3XJ00MYmWW000745J4EZ1DX9N04000135",
  "J4EZ1D03000J02031I2346923A8723B60437626B043C43971A36035A38B33932122273I22B32226AI22643",
  "22B5422A8943183093428129006281290212D226B82279222792Y16O51ucWdWWWeksvmWsXmWiWdgrgrgJ0m",
  "XWaYWWWWWXWWmYWWWWWWWWW00XWeWmYXWWWWWWmWeXaWeWWWWWW40XWWemWYaWWaWZWWWWW00lz/l+/vypy///",
  "+l/lyt/j//////N000D602345C00"]
@[expose] def ext_kissat_backtrack_without_updating_phases : List (SigEntry × Nat) :=
  [(("kissat_push_heap", [i64, i32], []), 40)]

@[expose] def hint_kissat_backtrack : x64Isa.Hints :=
  let h := _decH #[
  "X442252614171A18100301012B05000502023305000B100B2B05000502023305000B100B1050000000124F",
  "5102000264F5SM8KAG4R106000174F5SM8KAG4R1I7107010854F5SM8KAG4105010402001M2307YI2316022",
  "610eWmXmWWWuYWcWWWZXgqvJ0eYWWWXYXWeWWWaeWWWW00aXaXXenWmamabYaWWXY40mWWWWWWYWWWWeWWW00X",
  "//pytzzkz+lo/trxt//zxN00021000"]
  { h with crossData := CrossOracleS01.cd_x64_kissat_backtrack }
@[expose] def ext_kissat_backtrack : List (SigEntry × Nat) :=
  [(("kissat_backtrack_without_updating_phases", [i64, i64], []), 200)]

@[expose] def hint_kissat_backtrack_after_conflict : x64Isa.Hints :=
  let h := _decH #[
  "Y931022625012B14171A18100301012B05000502023305000B100B2B05000502023305000B100B1614171A",
  "18100300002B05000502023305000B100B2B05000502023305000B100B0B1090000000124F5902000364F5",
  "9Q8OAK4V106000174F59Q8OAK4V1M7107010854F59Q8OAK4105010734F59F103000174F59F1YD8YBAY74YI",
  "007000184F59F1YD8YBAY74YITY97108010864F59F1YD8YBAY74106010C04027001ZC2307L227022316022",
  "7052270022703227002270XN2270A2306022600YWWYWcWWWZWeWuWWWibgoWYWcWWWZWeWuWWWibgpXnH0XXW",
  "eWWWWWaXWWWWWWWWWXWeWWWaeaXWWWWnWWWWaa00mmamabYaYWoWmqemWWaWmamabYaYWoWmqemWWaYY40YWWW",
  "WWWWeWWWXWWWWWWYWWWWWWWeWWWXWWWWW00l/++lo/trxtv+h++tk///t+lo/trxtv+h++tk///pxxN0002202",
  "00"]
  { h with crossData := CrossOracleS01.cd_x64_kissat_backtrack_after_conflict }
@[expose] def ext_kissat_backtrack_after_conflict : List (SigEntry × Nat) :=
  [(("kissat_backtrack_without_updating_phases", [i64, i64], []), 200)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_deactivate_variable,
    hint_kissat_assign_at_level, hint_kissat_assign, hint_kissat_update_target_and_best_phases,
    hint_kissat_backtrack_without_updating_phases, hint_kissat_backtrack,
    hint_kissat_backtrack_after_conflict]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_bubble_down", [i64, i32], []), 72),
   (("kissat_push_heap", [i64, i32], []), 40)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Backtrack
