module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS20
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS19

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Dense

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r8, Reg64.rdi, Reg64.r12, Reg64.rsi, Reg64.rbx, Reg64.rax, Reg64.rcx, Reg64.rdx,
  Reg64.r9, Reg64.rbp, Reg64.r13, Reg64.r14, Reg64.r15]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rcx), (.gpr Reg64.rax), (.gpr Reg64.rdi), (.flag CondCode.z), (.gpr Reg64.r8),
  (.flag CondCode.c), (.flag CondCode.nz), (.gpr Reg64.rsi), (.gpr Reg64.rdx), (.gpr Reg64.rbp),
  (.gpr Reg64.r15), (.gpr Reg64.r12), (.flag CondCode.nc), (.flag CondCode.g), (.gpr Reg64.r13),
  (.gpr Reg64.r14), (.gpr Reg64.r9), (.gpr Reg64.rbx), (.slot 3 .w64), (.slot 1 .w64),
  (.slot 4 .w64), (.slot 2 .w64), (.slot 0 .w64), (.flag CondCode.ge), (.flag CondCode.l),
  (.slot 6 .w64), (.slot 5 .w64), (.slot 7 .w64), (.flag CondCode.le)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_count_occurrences : x64Isa.Hints := _decH #[
  "L4041013202031402054600010003254607000001052001100103368M4N220130201020014Q51052C51052",
  "lWW+XXvT0eWWmWW00mWamWeeW00YXWaYWWuK0X+e/sn/dl/V00000"]
@[expose] def ext_kissat_count_occurrences : List (SigEntry × Nat) := []

@[expose] def hint_kissat_enter_dense_mode_extended : x64Isa.Hints :=
  let h := _decH #[
  "aA462626292626163105130616361313262616310513061651101101961A0A003B130C3101052D11380805",
  "01052D01050001010B010106010E0F19370701010C010406190505000805000008051905100822023G0G02",
  "06040C510109050G0C334301010C090501090503040C510209051905280701080005620200051600053618",
  "05361501010101011115M00110010024H5B02000334H5BH9113010134H5BH903000234H5BH903000524H5B",
  "02000424H5B02000224H5B02000554HY3IY8JY50Y5K11501015Y3IY8JY5K4HYJ10500028Y3IY8JY5K4HYJL",
  "YQBYLAYM008b000074HYJLYQBYLAY3IY8JY5K074000AY32Y3IY87Y8JY5K4HYJLYQBYLAYM011Aq011794HYJ",
  "LYQBZUEZVFYLAY3IY8JY5K199C11014H010001B4HYJLYQBZUEZVFYLAY3IY8JY5Ka09a570BXmC003E4HYJLY",
  "QBZUEZVFYLAY3IY8JY5Ka09a67a57aB4aA10EYmC000E4HYJLYQBZUEZVFYLAY3IY8JY5Ka09a67a57aB4aA10",
  "EYmC008I4HYJLYQBZUEZVFYLAY3IY8JY5Ka09b72aS0a67b5MaT8a57aB4aA10IXemC00B4Y3IY8JY5K4H1140",
  "1035Y3IY8JY5K4HcQ118501006Y3IY8JY5K4HcQ1cP7106010804023041ZV2335E431534662274A23256223",
  "3X92252XP23082eR6ZV51XWWXuWyWmluWWWWWZsWWWWWZuyWWZsWZpaWWWWWWWXuWWWWZWXucXuYyWl/beYebW",
  "YWZoXpWWXeWmWymixci30aWWaYWXWWWWWWaemWWnYWmWeYXXWWWmWWWemWXYaWWWWmWYWaWWWmYeWWWWWXWWWW",
  "WWWWWWYaWWWWaWXWWWW80YWWYXXWnaWYWWYWeWWenWfWaXWmmWWfWWWaYWmnWnWWWeWXaYeWeeXaWWmWWWWWWW",
  "aqeaYafXWWXbYXWnWem40YWeWaWXceWWWWWXoaWWWWWuaeWXoafnWWWWWWWWmyWWmWWWWyWWmWimWWWWWWWWWW",
  "WWWWWWWWWWWWWWWWW00/x/vxyz+zmlv//v/d//cy/b/tz+kl//a///px++y+z///l/ytvl/llzt/+////////s",
  "dltxtjz//znxz+z/k/N00056492ABC"]
  { h with crossData := CrossOracleS20.cd_x64_kissat_enter_dense_mode_extended }
@[expose] def ext_kissat_enter_dense_mode_extended : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_search_propagate", [i64], [i64]), 1000),
   (("kissat_sparse_collect_impl", [i64], [i64]), 520),
   (("kissat_flush_binary_watches_impl", [i64], []), 264),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232)]

@[expose] def hint_kissat_enter_dense_mode : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_enter_dense_mode : List (SigEntry × Nat) :=
  [(("kissat_enter_dense_mode_extended", [i64, .bool], [.bool]), 1096)]

@[expose] def hint_kissat_resume_sparse_nosort : x64Isa.Hints := _decH #[
  "5430303130330011001001490100022497H02000202091420450XYWWW50XW00bWr0000l/r+nV0000249"]
@[expose] def ext_kissat_resume_sparse_nosort : List (SigEntry × Nat) :=
  [(("kissat_sparse_collect_impl", [i64], [i64]), 520),
   (("kissat_search_propagate", [i64], [i64]), 1000)]

@[expose] def hint_kissat_resume_sparse_mode : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_resume_sparse_mode : List (SigEntry × Nat) :=
  [(("kissat_resume_sparse_nosort", [i64], [i64]), 1032)]

@[expose] def hint_kissat_dense_propagate_literal : x64Isa.Hints := _decH #[
  "ZO271404070C182N10121F3101390909D53007160C2E0A0E01151G003716050701053031010500052D0300",
  "050B0C000501010107052303050F230501011C100C0026070G0B0E0202076600060013260000A001450505",
  "053B010C2D0O0E0E1C1G0C0A260G0G0G0G0G0G016601060113260101A1014505050555B001100102000000",
  "094HAPX19D894MFMLK2KM119010094HAPX19D894MFMLK2KM1190107BXRA4HAPX19D894MLKMYA7Y1GY2J0BX",
  "W00009XSE4HXRAAPX19D894MLKM2BF90230DXRA4HAPX19D894MLKMYA7Y1GY2JXSEY673BF0DbW037GGXRA4H",
  "APX19D894MLKMZ9Fa0Ea1JZJ1a22ZVBZUGZTI0Ge0002FXRA4HAPX19D894MLKMZ9Fa0Ea1JZJ1a22ZVBZUG0F",
  "e000BJXK74HAPX19D894MFMLK2KMbCBc1Kc2QbKEc3Gc0IbVJbURXJ00JeXW0002HXK74HAPX19D894MFMLK2K",
  "MbCBc1Kc2QbKEc3Gc0IbVJ0HXW000U02041G23011232BQ2363X12316XC42B2210742B2210842B2210J2311",
  "12333Q2233G2231A42B2210342B2210342B2210342B2210742B2210042B221002210R23780231802338023",
  "4802358S22673225112253A226532264O22362bU6ZE6reWWXscxrmieWdsWXmoWuWYqWWWxZjwucaWZxWWufW",
  "ZWWWWWWWZWXuWbvacYid//Zprfq20XWWXYaeWWWWWXWemWWWWWWWWWWnYaWWWWWWmaeWWWWWXWYWeWYWeWaWWW",
  "WWWWWWWWWWWWWW00mWWnYaWWWWWWmaeWWYYabYWWWenYWWWWWWeYaWWXXYWqXgaWXaaqYeWneWeWqWeWWWWWYX",
  "00YWWWWWWWWoWWWWWWWWWWWWXWWWWWWWWfWWWWWWWWWmWWWWWWyeWvWYWaWWWfnWWW00Z+//+zxt////++/tl/",
  "/xxtnu///kzx/////llxt//zzx+tzZt/ypodvl+jl/d+t/l/////xzV00086492ABC"]
@[expose] def ext_kissat_dense_propagate_literal : List (SigEntry × Nat) := []

@[expose] def hint_kissat_dense_propagate : x64Isa.Hints := _decH #[
  "82931151313032701200110010024H69020001020410ufaT0mXWm00me00eWW00d/uxlV0000249"]
@[expose] def ext_kissat_dense_propagate : List (SigEntry × Nat) :=
  [(("kissat_dense_propagate_literal", [i64, i32], [.bool]), 120)]

@[expose] def hint_kissat_dense_propagate_unit : x64Isa.Hints := _decH #[
  "YT31011H000C2S11191B0741013F0F0F15370A160C200A00180216300631373D030105040C010502010100",
  "0105230305020101000115173O03152530003404041541160C2100011G0216371605213D0C0518313D0805",
  "0502010107010515C0011001027AHLBJ94EH8HJB007000074EHJBMX2FAHLBJ9117010074EHJBMX2FAHLBJ9",
  "1170104BXGA4EHJBMX2FAHLBJ9XQ0XJ8XK20BXe0000B4EXGAHJBMX2FAHLBJ9XQ0XJ8XK224GBXe0230BXGA4",
  "EHJBMX2FAHLBJ9XQ0XJ8XK234G1BXe037H00000005ZN4AHLBJ94E10501005ZN4AHLBJ94E10501049a50ZN4",
  "AHLBJ94EaF7a8Ga9209g00009a50ZN4AHLBJ94EaF7a8Ga92189g0116020A1M23154227162306ZN23064223",
  "00dkWWzmbvaibueyyXWWdWmWWWWWWWWWZtWkfZXcYddoqu90maWWmWWXWWYWWWWWWWWWmamWWYeWaWmWYWeWWW",
  "WWWWWWWWWWW00eYWWgeWWrWXeYWXeWmWWeYXeWXWWYqeWXaaqWXWmWgWaWWWXY00eWWXdWWamWuaaWeYieWWWX",
  "WWWmWWXWWWWWpmcXXWYWpYmWW00X/lx//fl/+r/zlx/zl+///lxyl/z//wdl/ypod/z+//h/t///zxV0002649",
  "2ABC"]
@[expose] def ext_kissat_dense_propagate_unit : List (SigEntry × Nat) :=
  [(("kissat_assign_unit", [i64, i32], [.bool]), 280)]

@[expose] def hint_kissat_dense_flush_units : x64Isa.Hints := _decH #[
  "A2B1145132709100C0113300110010024H6B112010024HB1020001020410aWZYbL0XWem00ae00XWW00Xk//",
  "tlV00003492"]
@[expose] def ext_kissat_dense_flush_units : List (SigEntry × Nat) :=
  [(("kissat_dense_propagate_unit", [i64, i32], [.bool]), 360)]

@[expose] def hint_kissat_watch_large_clauses : x64Isa.Hints :=
  let h := _decH #[
  "bV2F1H1B81050707003G0A02080005640400051600053618053615000000000010130C000G000C20330D01",
  "340401310101014138330D083808083808080815020401051602310130313O31330D013404013101010141",
  "383N330D08380808380808081502040105163001383730080201010C01040615040G0504040G05240G2404",
  "3G0G0406040C51010G0C334301010C0103010C5104270201010C0108061508040508080405240828083G0G",
  "0806080C51010G0C334301010C0103010C51084CT000000004AB8H6F4E1940101AAB8HM76FI9RG4ESAJ1NM",
  "10An0103AAB8HM76FI9RG4ESAJ1NM18An0100BAB8H6FI9J1RGNMT24EM7SA10BZ01046Y20AB8H6F4EI90600",
  "03AAB8HM7YC06FI9RG4ESAY2L14AY8102A4EY2L6FI9SAM78HRGABYC012Aq0110AAB8HM7YC06FI9RG4ESAY2",
  "L3241AY8350DAB8HM7YC06FI9RG4ESAY2LZ31Z24Z1218DbY810394EY2L6FI9SAM78HRGAB09a000184EY2L6",
  "FI9SAAB8HM71180110A4EY2L6FI9SAM78HaD0RGAB0Ae0002A4EY2L6FI9SAM78HaD0RGAB14Ae0102A4EY2L6",
  "FI9SAM78HaD0RGAB3124Ae0330E4EY2L6FI9SAM78HaD0RGABbE1bG4bF2bL80Eje0002D4EY2L6FI9SAM78Ha",
  "D0RGABbE1bG4bF218Dbe010374EY2L6FI9SAAB8H07000114E010000B4EY2L6FI9SAd50d5JAB8Hd17d1M0BX",
  "p000014E010001C4EY2L6FI9SAd50d5JAB8Hd17d1Md680CZp0002F4EY2L6FI9SAd50d5JAB8Hd17d1Md72d6",
  "8dCQdB10Fbp0000F4EY2L6FI9SAd50d5JAB8Hd17d1Md72d68dCQdB10Fbp0006K4EY2L6FI9SAd50d5JAB8Hd",
  "17d1Me44dPId72e2PdQGdQKd68dCQdB10Kanp0008AY2LAB8H6F4EI9d50d5JfA7SA0Ak0002DY2LAB8H6F4EI",
  "9fB2SAfA7d50d5JfGIfF10DXu0000DY2LAB8H6F4EI9fB2SAfA7d50d5JfGIfF10DXu0006IY2LAB8H6F4EI9g",
  "88fT4fB2g6KSAfUGfUMfA7d50d5JfGIfF10IXum000T020A1R2306XI227052326c2230332316C4261230123",
  "50F4261230623304434828302368322055220452273B2284C2273A2285522545227364261230I2337M2307",
  "523483227352260H2280N2283522503Y551eH6ZM6XamWkuWWWZuyWXxWXvoWWWWWWXWWzmWWWdnuWZsWZpaWW",
  "WWWWddXvuWWXukXukdWZmyZtXxnudWWWZmyZtWZmyZsWWeWWkWdWaZ+WkWd+L0YWWYaYWeYXWWWeWWWbWWemWW",
  "aWWaeaWmaYWWWmWWWgWWnWWWWWWYaWWWWWWWmWWWWWWWWaWWaeWWWWWWWWWWWWmfWWXWmWeWWWWWYWW00eWWWW",
  "XYXWaXWmWWamWWWmaaYaWWWWYaYWeYXWWWfWWWXWeeaeWWWWXYWWWWgWmWWWWWqWYWWWWYaWWWWqWWWWWqWeam",
  "WWmeeafWWmWXWW00cemWWWuaeWvYaumWWWWWYWWWinWWWXmemXoafnWWWWWWaZZWyuWWeucWeYZmnmiWpWfmeZ",
  "mWWnmiWpmnmiWocWWWmYWXWWfoWceWW00dl////yxz/tz+l//ol//+/ttxt////vtx/lxy///a///z/lltl///",
  "/zvd///Z+/////+d/x////xol//+d////+d/ds/+k/dltiZ+l/z//V00086492ABC"]
  { h with crossData := CrossOracleS19.cd_x64_kissat_watch_large_clauses }
@[expose] def ext_kissat_watch_large_clauses : List (SigEntry × Nat) :=
  [(("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_count_occurrences,
    hint_kissat_enter_dense_mode_extended, hint_kissat_enter_dense_mode,
    hint_kissat_resume_sparse_nosort, hint_kissat_resume_sparse_mode,
    hint_kissat_dense_propagate_literal, hint_kissat_dense_propagate,
    hint_kissat_dense_propagate_unit, hint_kissat_dense_flush_units,
    hint_kissat_watch_large_clauses]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_search_propagate", [i64], [i64]), 1000),
   (("kissat_sparse_collect_impl", [i64], [i64]), 520),
   (("kissat_flush_binary_watches_impl", [i64], []), 264),
   (("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), 232),
   (("kissat_assign_unit", [i64, i32], [.bool]), 280)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Dense
