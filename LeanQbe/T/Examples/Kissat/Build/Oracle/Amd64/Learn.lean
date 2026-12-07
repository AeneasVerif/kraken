module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS18
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS19

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Learn

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rax, Reg64.rsi, Reg64.rbp, Reg64.rdi, Reg64.rcx, Reg64.r9, Reg64.r15, Reg64.rdx,
  Reg64.rbx, Reg64.r12, Reg64.r14, Reg64.r13, Reg64.r8]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rcx), (.flag CondCode.z), (.flag CondCode.nc), (.gpr Reg64.rsi),
  (.flag CondCode.c), (.gpr Reg64.rax), (.gpr Reg64.r12), (.gpr Reg64.rbx), (.gpr Reg64.rdx),
  (.gpr Reg64.r14), (.flag CondCode.nz), (.gpr Reg64.r13), (.gpr Reg64.r8), (.gpr Reg64.rdi),
  (.gpr Reg64.r9), (.gpr Reg64.r15), (.gpr Reg64.rbp), (.slot 4 .w64), (.slot 5 .w64),
  (.slot 6 .w64), (.flag CondCode.g), (.slot 2 .w64), (.slot 7 .w64), (.slot 3 .w64),
  (.slot 1 .w64), (.slot 0 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_determine_new_level : x64Isa.Hints := _decH #[
  "7300100020324051001500101020010u1000X4000XyyN0000000"]
@[expose] def ext_kissat_determine_new_level : List (SigEntry × Nat) := []

@[expose] def hint_kissat_one_literal_on_conflict_level : x64Isa.Hints :=
  let h := _decH #[
  "b12617212005082439170A553B0333030104040C00040D010D0E05040504050441244D33053C0F04353E0E",
  "3E040C0805041A040E35020400480C1C041A0C1C0418240213010302082403180707223502150B2A1F031D",
  "16191C0E6A150A05212A0505217505692F0537053602070603012401040B09071301030200240315050A10",
  "09301A080A05170606223002100B2A130D18191F1C0E6A100A00212A0000217505Q0015001000000000000",
  "00000000000000000254GP7N966EH43IJB5448054GN966P7EH5FDE85525O784GP7N966XSIXTJEHXUB08a40",
  "0154GEHXUBXSIXTJ05400084GP7N966XSIXTJEHXUB108a4110C4GYHFN966P7XSIXTJYB3EHY7DY60XUB18CZ",
  "a6110C4GP7Y60YHFN966XSIXTJYB3Y7DEHXUB3C85CYeS376EYHF4GP7N966XSIXTJXUBYB3EHZ8EZC5Y7DZK8",
  "0Egi9001E4GYHFP7N966XSIXTJXUBYB3EHZ8EZC5Y7DZK80EgiA00544GEHXUBXSI13441020000003B4GXUBb",
  "76b99aI7aH7b5DEHaG8b33b2F0Bf2002A4GXUBb76b99aI7aH7b5DEHaG8b330Af200154GXUBb76b99aI7052",
  "00274Gd26d17cLFcI9cQ7cV607Z000244GdABdC7dB9134A10234GdABdC715321110000003B4GdABeV9f1Fe",
  "A6e96eT8e75e87eRDeQ30Bb2002A4GdABeV9f1FeA6e96eT8e75e87eRD0Ab200154GdABeV9f1FeA605200E0",
  "2023P2344Q43533654635610136048100350141364YIA3013253303133770A210252203231277A83013253",
  "30313020703420323104210252C2265A2265Y422442dO6b66jnpoeuccWe+urfceyuWtaWXmYWWuXvvsWZiiy",
  "ocXnmYdsbgfodcWZWaWXWmmaa+WXuWWZpmZppmiWWWWWXvuYyuvL0YWWWWWWWWWWWWWaWmmWWWWWWWWWWWaWmW",
  "WWWWaWWmeWWWWWWXWaaaWWWWWWWWW00YWWeXXWWWWeYXWWWWmWYeXXYWWWWWWWWWWmWYWeeWWWYWmeWWanYWWY",
  "WemWYaWgaWWWmWWWnYYYWXeWWeXWY00mWWWWWWWWYeWWXWWWWZWWWWWWWWWuuWWWaWWWWWWWWWoWWWeWWWWWWW",
  "WWXWWekWWuWWXnuXnmWWWWWWWWuyYiWW00Z//////x/llzz////lxz/r/+/vvkXzwd////////+/xx/ll///x+",
  "/l/pozx//v/kl/xnxhol/+///+zvvvWXl//ly/xV0008689A62B00"]
  { h with crossData := CrossOracleS18.cd_x64_kissat_one_literal_on_conflict_level }
@[expose] def ext_kissat_one_literal_on_conflict_level : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 248),
   (("kissat_defrag_vectors_impl", [i64], []), 152),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 296),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 120)]

@[expose] def hint_kissat_eagerly_subsume_last_learned : x64Isa.Hints :=
  let h := _decH #[
  "ZH351817101D1C1E1E0A020A335353532C0302043D2C049B0A0B0C12160339111A09040C020A3C373A0G04",
  "0C040D010C04110A173C0C0D0D0407042K07040C4A07042107040D0D0D090D0A0D3G041A020A3C5C5C5C2D",
  "0C02043C2D04480A05042D0504140502A508020435040425382D0A05L00000000BLE4FB7BHD07598JJHIFL",
  "5M0B0000BLE75984FB7BHD0JJHIFL5M1CB0100BLE75984FB7BHD0JJHIFL5M1CB01065LE7598D05M1750100",
  "ALE4FBHD07598JJHIFL5M2GDA0200BLE4FBHD0JJHIFL75985MY2G1DB0106HY3NLE4FBHD07598Y2GYN9YD6Y",
  "EOYI9JJY6BHIFL5M1DHhW0100HY3NLE4FBHD07598Y2PYN9YD6YEOYI9JJY6BHIFL5M3DGCHhW0347ELE4FBHD",
  "0JJHIFL75985MY2GYN9YD6YEO0EeW0000HY3NLE4FBHD0JJHIFL75985MY2GYN9YD6YEOYI9Y6B17HZmW0119B",
  "LE4FBHD0JJHIFL75985MY2G0B00023D05MaT70300006aT7LE7598D05M1D601006aT7LE7598D05M1D601062",
  "D05M0200012D05M1D201002D05M2D5202032D05M15201002D05M15201062D05M152010F020635234882365",
  "1635C323371YA2284M431133312302G2220122206222012220O2212B223582216b822170XscWZWWrgrmWWi",
  "WiWcuWcztjxiWWWuWWWXmZuWuWZmWWWWXxmWWahoaXtuZiWZkxszsWWrgL0mWWnWYWWWWWaeWmWoWWmWWWWWWW",
  "emWaWXWYWWmXWWWaaWeWWWaenWWmeWXWWeWWWWWWWaWW00eWWemXeWWWXYaWfWXWWgWWWWWWbaeWYWWoXaWfWo",
  "WWoYeaoWWoaemWeaWWmWbWWWWWWYoWW00oWWXWaWWWmmWaWaWYeXYipavaWWWWWaWWWWeWWXXuWWWWWfuXWWXo",
  "WWmWXaWncfoioWWWW00/X//klyd///yxp/b/y//X//////mtd/x/+hyt/b+h/+xvdoh/+vtk//dt/+l/m/////",
  "/uh//V0008689A62B00"]
  { h with crossData := CrossOracleS18.cd_x64_kissat_eagerly_subsume_last_learned }
@[expose] def ext_kissat_eagerly_subsume_last_learned : List (SigEntry × Nat) := []

@[expose] def hint_kissat_learn_clause : x64Isa.Hints :=
  let h := _decH #[
  "aH3718150B1G01023F0F052D020520000C34520320000E343604150505200015020G00010205240G350505",
  "241525042A25050524110A1A3A130F411101310A1A1A1A13160104111A0A241545010005050A1800301A08",
  "0A05100707223802082A1D0C131F1G1E0E6A180A08212A08082175056301030124034A0707223502052A10",
  "0813161F1D0C6A150A05212A0505850561P0015001000000000000000000000016495LBPCB987706800079",
  "87749EG5LBPCB167Y01019987749EG5LBPCBH6KF159g0100A987749EGH6KFPD5LBPCB350CAp03256495LBP",
  "CBY6O771G68102749BPCBYEGY6O775L074000749BPCBYEGY6O775L074002749BPCBYEGY6O775L074006549",
  "Y6O77BPCB165G100749BPCBZJFYEGY6O771674101849BPCBZJFYEGY6O77ZP6084001849BPCBZJFYEGY6O77",
  "ZP6158410A549aD6CBY6O77054002449aD6CBY6O1544115C49aD6CBc3Fc5GbG7bF7c13bD5bE0bVCbUD0Cw4",
  "002B49aD6CBc3Fc5GbG7bF7c13bD5bE0bVC0Bw4001649aD6CBc3Fc5GbG7064001349CBBP13321031490100",
  "03949CBeF6eHFdS7dR7eD3eB8eA009X2002849CBeF6eHFdS7dR7eD3eB808X200D020A39230012321Y32314",
  "XQ22008226212090M2200Q2200X82221T230572270YF22003YD5l///////////VcT6ZM6acXscysXnmYdsbg",
  "fmyukWuYeWcuvvaiZZWaligqpXvmXkeWXzZWmWYXWamWWdYWkeWuucWwiiXmWpYWukcXmyiZZWaL0eoWWWWWWW",
  "WWWWWYWWmWWWWWWWWWeXWWeWWWmWWW00eWWWWWWYWeeWWWYYXWmWYeWWWWWWXWWaWmmWWWaaYWWWXWmWabafWY",
  "WfbWqeWWmonWWeYWmWWYmWWaWmWaXWWeWYm00YWWWWWWWWoWWWWWWWWWWWWWeWWWWWWWWXaWWWWWWWcWWWaWWW",
  "WWWWWWWWWWWYWWYWWXWXWWWWXeWeYoWmbaXfWW00X//l/////xx/ll///xxz+/yvl//////z/tt++////ttx/h",
  "/z+//prtj/x/jn+tl/++uy//lv+l/vwp//p+//tz//l/w/V0003689A62B00"]
  { h with crossData := CrossOracleS19.cd_x64_kissat_learn_clause }
@[expose] def ext_kissat_learn_clause : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 248),
   (("kissat_defrag_vectors_impl", [i64], []), 152),
   (("kissat_reduce", [i64, .bool], [i64]), 1208),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 360),
   (("kissat_reduce_purge", [i64], [i64]), 1096),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 120),
   (("kissat_eagerly_subsume_last_learned", [i64, i64], []), 120)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_determine_new_level,
    hint_kissat_one_literal_on_conflict_level, hint_kissat_eagerly_subsume_last_learned,
    hint_kissat_learn_clause]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 248),
   (("kissat_defrag_vectors_impl", [i64], []), 152),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 296),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 120),
   (("kissat_reduce", [i64, .bool], [i64]), 1208),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 360),
   (("kissat_reduce_purge", [i64], [i64]), 1096)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Learn
