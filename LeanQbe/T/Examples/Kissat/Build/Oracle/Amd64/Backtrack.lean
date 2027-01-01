module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS01

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Backtrack

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64 Kraken.X64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbx, Reg64.rdi, Reg64.r12, Reg64.r14, Reg64.r15, Reg64.rbp, Reg64.rax, Reg64.rsi,
  Reg64.rdx, Reg64.rcx, Reg64.r13, Reg64.r9, Reg64.r8]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rax), (.gpr Reg64.rsi), (.flag CondCode.nc), (.gpr Reg64.rcx), (.gpr Reg64.r8),
  (.flag CondCode.nz), (.flag CondCode.z), (.gpr Reg64.rdi), (.gpr Reg64.rdx), (.gpr Reg64.r12),
  (.gpr Reg64.r9), (.flag CondCode.c), (.gpr Reg64.rbp), (.gpr Reg64.r15), (.gpr Reg64.r14),
  (.gpr Reg64.rbx), (.slot 4 .w64), (.slot 5 .w64), (.slot 8 .w64), (.slot 9 .w64),
  (.slot 3 .w64), (.slot 7 .w64), (.gpr Reg64.r13), (.slot 6 .w64), (.slot 1 .w64),
  (.slot 0 .w64), (.slot 2 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_deactivate_variable : x64Isa.Hints :=
  let h := _decH #[
  "YA4001021314453617050707070817191A1813080B030B2626260302040402240428022313022828171319",
  "0502090B360A2C050C0B2902040D17100003020B352E0518083303023200451090000000164F809151C368",
  "06X800344F80519104400094F805191X68X07X83X29X4A09YK00484F805191X68X07X83X2908YK00274F80",
  "5191X68X07X8307YK002000000A54FZ0CZ9DZ2CZ84105211084FZ0CZ9DZ2CZ84ZB7ZOEZ691082111020010",
  "cWcuydWckWgWuWZXuWYraiYcWepWWuXpWbgmWakdr10XWWWWWWWWWWXYWaYamWWWWWWWWWYWWWWWWWXXWmW00m",
  "XXWWmmqWaWnWYXYeWWXWWmWWaXWYafWWWWmmeW80YWYeaZeYYWWWWWXWeWWWWaWYWWXWeWWWamWWWWYWW00d//",
  "/+/zz/+++d/mwaZhyfl//z/+///mz/vtX///++/l/F000050234500"]
  { h with crossData := CrossOracleS01.cd_x64_kissat_deactivate_variable }
@[expose] def ext_kissat_deactivate_variable : List (SigEntry × Nat) :=
  [(("kissat_bubble_down", [i64, i32], []), 72)]

@[expose] def hint_kissat_assign_at_level : x64Isa.Hints := _decH #[
  "P4A012234021435181818181818086514050426250404267303400000003B4750VGX1H918ATI6J73RKPL0B",
  "j2002A4750VGX1H918ATI6J73RK0Aj200154750VGX1H9105200I02067J2398123781233812388123481235",
  "81236872286K228732283342892982229806301326317322100426227132285322841XS6jnpoeuccWe+urg",
  "pqkC0mYYWWWWWWW00YWWeXXWWWWaXWG0mWWWWWWWWYeWWWmW00/////x/llzz////tz+V000A000"]
@[expose] def ext_kissat_assign_at_level : List (SigEntry × Nat) :=
  [(("kissat_deactivate_variable", [i64, i32, i32], []), 120)]

@[expose] def hint_kissat_assign : x64Isa.Hints := _decH #["15300030000000V0000000"]
@[expose] def ext_kissat_assign : List (SigEntry × Nat) :=
  [(("kissat_assign_at_level", [i64, i32, i32, i32], []), 216)]

@[expose] def hint_kissat_update_target_and_best_phases : x64Isa.Hints :=
  let h := _decH #[
  "S352611141A1310080F0F2B050005023805100B2B050005023805100B9000000025GAC1I3NF470500016E4",
  "C1GAI3NF4710601016E4C1GAI3NF470600027E4C1GAI3NF47V007000200000013GAC1I310301013GAC1I30",
  "300024GAC1I3XE00400000muWWXmYZWWWcYrfJ0maXXYaYWmaaemWWW00eYWmnYXWeYYaeWWY40eWWWWWXWWWW",
  "mWW00X/dx++zxy/lxxtl//xN00001000"]
  { h with crossData := CrossOracleS01.cd_x64_kissat_update_target_and_best_phases }
@[expose] def ext_kissat_update_target_and_best_phases : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backtrack_without_updating_phases : x64Isa.Hints :=
  let h := _decH #[
  "Y142101D39090B09251C1013181117141A1A100B7300000B2101023808002385030413030B0A004F0B1C17",
  "10141318110B5001010B2A0A023F0F30850000290B7B2B90000000135M4EJ928330201CX0NUO5MQPX6HJL4",
  "ECDX2KX4GSQOC58F4A9C0501DX0NUO5MQPX6HJL4ECDX2KX4GSQOCXDF484A0D0400KXC8X0NUO5MQ7QPX6HJL",
  "4ECDXDFXG9XFAX2KXE4X4GSQOCXJ3XK00KuWW0003EZ5NZ34Z3Q5MYV7YVOZ91Z9HJL4ECDZ7GZ1KYTC3F93E0",
  "301EZ5NZ34Z3Q5MYV7YVOZ9HJL4ECDZ7GZ1KYTCZC92F3E0200IZBFZ5NZ34Z3Q5MYV7YVOZ9HJL4ECDZC9ZH1",
  "ZD3Z7GZ1KYTCZG00IaaW000335M4EaH803000J040A7031X3235B123065C34C331367318329372222617221",
  "06227122296E22923227432273A2227IE35734836932C336311372K2266E22633228422306042C22113222",
  "74Y06K51XK6K51ZWvuWdhiybmiXmgrgWWaksvmhWuZWbgrgpXwJ0YWXWWWWWWaXWWWWWYWWWWWWWeYWWWWWWWW",
  "W00aXWWmWWWWWYWmXWWWXWWWWWWWaXWWmWWWaWW40mWaeWnWWmWWWWWXWWemXYWXWWWWWWWu00X/tz/+kl////",
  "x+/z///yvy/////tz/+////tl/N0008602345A00"]
  { h with crossData := CrossOracleS01.cd_x64_kissat_backtrack_without_updating_phases }
@[expose] def ext_kissat_backtrack_without_updating_phases : List (SigEntry × Nat) :=
  [(("kissat_push_heap", [i64, i32], []), 40)]

@[expose] def hint_kissat_backtrack : x64Isa.Hints :=
  let h := _decH #[
  "U42252614171A13100801012B050005023805100B2B050005023805100B1090000000124F510200026KAG4",
  "4F5PM3R10600017I7G4KA4F5PM3R110701017I7G4KA4F5PM3R10700028I7G4KA4F5PM3R1X300800035KAG4",
  "4F5PM310501015KAG44F5PM30500026KAG44F5PM3XI006000402001M2307Y82316022610eWeiWWWuXXmWWZ",
  "XgqvJ0eYWmnYXWeYYaeWWWW00aXWeenWmaXXYaWWXY40aWWWWWWmWWWeWWW00X//pz/lkz+ltzzxt//zxN0002",
  "1000"]
  { h with crossData := CrossOracleS01.cd_x64_kissat_backtrack }
@[expose] def ext_kissat_backtrack : List (SigEntry × Nat) :=
  [(("kissat_backtrack_without_updating_phases", [i64, i64], []), 168)]

@[expose] def hint_kissat_backtrack_after_conflict : x64Isa.Hints :=
  let h := _decH #[
  "XT31022625012B14171A13100801012B050005023805100B2B050005023805100B1614171A13100800002B",
  "050005023805100B2B050005023805100B0B10H0000000124F590200036OAK44F59Q3V10600017M7K4OA4F",
  "59Q3V110701017M7K4OA4F59Q3V10700028M7K4OA4F59Q3V1X700800035OAK44F59Q310501015OAK44F59Q",
  "30500026OAK44F59Q3XM006000234F59F10300017Y5AY144F59F1Y73YC00700018Y37Y14Y5A4F59F1Y73YC",
  "O10801018Y37Y14Y5A4F59F1Y73YCO0800029Y37Y14Y5A4F59F1Y73YCOYK00900036Y5AY144F59F1Y73106",
  "01016Y5AY144F59F1Y730600027Y5AY144F59F1Y73Z3007000A04027001Z22307L22702231602270322701",
  "2270XJ2270A2306022600YWWXXmWWZWacWWWibgoWXXmWWZWacWWWibgpXnH0XXWeYWWWaXWeWWWWWWXWeYYae",
  "aXWeenWWWWaa00mmaXXYaYWmaaemWWaWmaXXYaYWmaaemWWaYY40mWWWWWYWWWXWWWWWWmWWWWWYWWWXWWWWW0",
  "0l/++ltzzxtv+/ttk///t+ltzzxtv+/ttk///pxxN000220200"]
  { h with crossData := CrossOracleS01.cd_x64_kissat_backtrack_after_conflict }
@[expose] def ext_kissat_backtrack_after_conflict : List (SigEntry × Nat) :=
  [(("kissat_backtrack_without_updating_phases", [i64, i64], []), 168)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_deactivate_variable,
    hint_kissat_assign_at_level, hint_kissat_assign, hint_kissat_update_target_and_best_phases,
    hint_kissat_backtrack_without_updating_phases, hint_kissat_backtrack,
    hint_kissat_backtrack_after_conflict]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_bubble_down", [i64, i32], []), 72),
   (("kissat_push_heap", [i64, i32], []), 40)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Backtrack
