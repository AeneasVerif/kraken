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
  (.slot 10 .w64), (.slot 2 .w64), (.slot 7 .w64), (.slot 1 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_deactivate_variable : x64Isa.Hints :=
  let h := _decH #[
  "YA4001021314453617050707070817191A1813080B030B2626260302040402240428022313022828171319",
  "0502090B360A2C050C0B2902040D17100003020B352E0518083303023200451090000000164F809151C368",
  "06X800344F80519104400094F805191X68X07X83X29X4A09YK00484F805191X68X07X83X2908YK00274F80",
  "5191X68X07X8307YK002000000A54FZ0CZ9DZ2CZ84105211084FZ0CZ9DZ2CZ84ZB7ZOEZ691082111020010",
  "cWcuydWckWgWuWZXuWYraiYcWepWWuXpWbgmWakdr10XWWWWWWWWWWXYWaYamWWWWWWWWWYWWWWWWWXXWmW00m",
  "XXWWmmqWaWnWYXYeWWXWWmWWaXWYafWWWWmmWW80ZWYiaZeYYWWWWWXWeWWWWaWYWWXWeWWWamWWWWYWW00d//",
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

@[expose] def hint_kissat_assign : x64Isa.Hints := _decH #[
  "Q540A012233021335181818181818086513050326250303267303400000003B4750X1GX3HB1AAVI6J94TKR",
  "L0Bb2002A4750X1GX3HB1AAVI6J94TK0Ab200154750X1GX3HB105200I02067M23981238812338123481235",
  "8123681237872297K228832293342892942229406301326317322100426227132286322851XV6ZiiyocXnm",
  "YdsbgqzZp30aWmmWWWWWWW00mWYWeeWWWXWea00aWWWWWWWWWoWWWaWW00d////+/xx/ll///z/ltV000A000"]
@[expose] def ext_kissat_assign : List (SigEntry × Nat) :=
  [(("kissat_deactivate_variable", [i64, i32, i32], []), 120)]

@[expose] def hint_kissat_update_target_and_best_phases : x64Isa.Hints :=
  let h := _decH #[
  "XM352613111418100A0F0F2B0502053A054A054A054A05100A020B3A05000B100B2B050205310541054105",
  "41051001020B3105000B100BF000000025G4C3I8NF470500016I8NF47E1C3G410601006E1C3I8NF47G4106",
  "01037E1C3I8NF47G4U00700017E1C3I8NF47G4U00700017E1C3I8NF47G4U00700017E1C3I8NF47G4U00700",
  "0600000013I8G4C310301003G4C3I810301034G4C3I8YA00400014G4C3I8YA00400014G4C3I8YA00400014",
  "G4C3I8YA00400000YWcWWmymymymuWWiXWZWWekekekeiWWcYrfJ0XWeWaWaWaWaWaWWnWmaWYWYWYWYWYWWem",
  "WWW00mamYmYWYWYWYWgemeYeXeXWXWXWXWbaeWWY40YWeWeWeWeWeWWWWWXWaWaWaWaWaWWWmWW00Z+lo/ulx/",
  "x/x/x/Xk/dvlydz/z/z/z/mtl//xN00001000"]
  { h with crossData := CrossOracleS01.cd_x64_kissat_update_target_and_best_phases }
@[expose] def ext_kissat_update_target_and_best_phases : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backtrack_without_updating_phases : x64Isa.Hints := _decH #[
  "XI421C17101318141A101F191D1M1830000B00000B7001010B0F0B2404023D0D0F0B012085000310000B0M",
  "080F0B0F0B762B2B60000000145J4EX9NUO4M83D40400G4EUOS9IPG4GK5JC7CQQHX9NKLXARMGEIAC5M83DF",
  "G0501MXCMXD8XFD4EUOS9IPGK5JC7CQQHX9NKLXARMGEIACXGFXK1XE3XJ00MYmWW000745J4EZ1DX9N040001",
  "35J4EZ1D03000I0203172321A2346923A8723B60437626B0C3C436035A38B339397N22B32226AI2264322B",
  "5422A8943183093428129006281290212D226B82279222792Y16O51ucWdWWWeksvmWsXmWiWdgrgrgJ0mXWa",
  "YWWWWWXWWmYWWWWWWWWW00XWeWmYXWWWWWWmWeXaWeWWWWWW40XWWemWYaWWaWZWWWWW00lz/l+/vypy///+l/",
  "lyt/j//////N000D602345C00"]
@[expose] def ext_kissat_backtrack_without_updating_phases : List (SigEntry × Nat) :=
  [(("kissat_push_heap", [i64, i32], []), 40)]

@[expose] def hint_kissat_backtrack : x64Isa.Hints :=
  let h := _decH #[
  "XO42252613141A1810010F0F2B05020531054105410541051001020B3105000B100B2B0502053405440544",
  "0544051004020B3405000B100B1FF00000001247510200026KAG3475SM8RF0600017475SM8RFI4G3KA1070",
  "1007I4G3475SM8RFKA10701038I4G3475SM8RFKAX200800018I4G3475SM8RFKAX200800018I4G3475SM8RF",
  "KAX200800018I4G3475SM8RFKAX200800075475SM8KAG310501005KAG3475SM810501036KAG3475SM8YE00",
  "600016KAG3475SM8YE00600016KAG3475SM8YE00600016KAG3475SM8YE0060003M2317b92301022100mXWZ",
  "WWekekekeiWWcWmXmWadadadacWWZXgqvJ0maWYWYWYWYWYWWemeYWXWXWXWXWXWWaeWWWW00eYeXeXWXWXWXW",
  "baeaXaWqWmWmWmWmYoaWWXY40XWaWaWaWaWaWWWWWWmYWYWYWYWYWWWeWWW00Z//dvlydz/z/z/z/mtlpyt+Z+",
  "/+/+/+/uht//zxN00021000"]
  { h with crossData := CrossOracleS01.cd_x64_kissat_backtrack }
@[expose] def ext_kissat_backtrack : List (SigEntry × Nat) :=
  [(("kissat_backtrack_without_updating_phases", [i64, i64], []), 200)]

@[expose] def hint_kissat_backtrack_after_conflict : x64Isa.Hints :=
  let h := _decH #[
  "ZD37022625072B13141A18100107072B050231054105410541051001020B3105000B100B2B050234054405",
  "440544051004020B3405000B100B1613141A18100100002B050231054105410541051001020B3105000B10",
  "0B2B050234054405440544051004020B3405000B100B0B10T0000000124F590200036OAK34F59Q8V706000",
  "17Q84F59V7M4K3OA10701007M4K3Q84F59V7OA10701028M4K3Q84F59V7OAX500800018M4K3Q84F59V7OAX5",
  "00800018M4K3Q84F59V7OAX500800018M4K3Q84F59V7OAX5008000754F59Q8OAK310501005OAK34F59Q810",
  "501026OAK34F59Q8YG00600016OAK34F59Q8YG00600016OAK34F59Q8YG00600016OAK34F59Q8YG00600063",
  "4F59F70300017ZTAZP34F59F7ZV8a400700018ZV84F59F7a4SZR4ZP3ZTA10801008ZR4ZP3ZV84F59F7a4SZ",
  "TA10801029ZR4ZP3ZV84F59F7a4SZTAaA00900019ZR4ZP3ZV84F59F7a4SZTAaA00900019ZR4ZP3ZV84F59F",
  "7a4SZTAaA00900019ZR4ZP3ZV84F59F7a4SZTAaA009000764F59F7ZV8ZTAZP310601006ZTAZP34F59F7ZV8",
  "10601027ZTAZP34F59F7ZV8bL00700017ZTAZP34F59F7ZV8bL00700017ZTAZP34F59F7ZV8bL00700017ZTA",
  "ZP34F59F7ZV8bL007000A04027001bS2301L221022316022102221002210aF2210A2306022600YWWYWcWWm",
  "ymymymuWZWeWuWYZoZoZoZWWibgoWYWcWWmymymymuWZWeWuWYZoZoZoZWWibgpXnH0XXWeWaWaWaWaWaWWWaX",
  "WWmWmWmWmWmWWWWWWXWeWaWaWaWaWaWaeaXWWmWmWmWmWmWnWWWWaa00mmamYmYWYWYWYWoaYWoWgWeWeWeWeY",
  "emWWaWmamYmYWYWYWYWoaYWoWgWeWeWeWeYemWWaYY40YWeWeWeWeWeWWWWWeXWXWXWXWXWWXWWWWWWYWeWeWe",
  "WeWeWWWWWeXWXWXWXWXWWXWWWWW00l/++lo/ulx/x/x/x+htv+h/X/l/l/l/lvk///t+lo/ulx/x/x/x+htv+h",
  "/X/l/l/l/lvk///pxxN000220200"]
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
