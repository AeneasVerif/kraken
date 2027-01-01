module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS73

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Search

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64 Kraken.X64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbx, Reg64.rdi, Reg64.r12, Reg64.rax, Reg64.r14, Reg64.rdx, Reg64.rcx, Reg64.rsi,
  Reg64.r15, Reg64.r9, Reg64.r8]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag CondCode.nz), (.flag CondCode.z), (.gpr Reg64.r12), (.gpr Reg64.r8), (.gpr Reg64.rdi),
  (.gpr Reg64.rsi), (.gpr Reg64.rdx), (.gpr Reg64.r14), (.gpr Reg64.rax), (.flag CondCode.c),
  (.flag CondCode.nc), (.gpr Reg64.rbx), (.gpr Reg64.rcx), (.slot 1 .w64), (.gpr Reg64.r15),
  (.slot 3 .w64), (.gpr Reg64.r9), (.slot 0 .w64), (.slot 2 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_preprocess : x64Isa.Hints :=
  let h := _decH #[
  "XB30211211012011101113141500513006071809302000310110110101180A600020110010102151101011",
  "11C00180010000000000000000000000814B17101004Q3S44BU5278402015Q3S44BU5X1817501022XF74B0",
  "200002XF74B0200032XF74B02000714B01000014B01000202001YA20231XH51ofXaioWWuXnafXWWmcWciWd",
  "ZmgoecWfJ0YWWWWWWeWWWWWWmWeWWWWWWW00XaoeWnaYnWgWWWabfbWXemeWaXWaoeqY40nWmWWWWWW00Z////",
  "zsxl+ztuz/h///tqjn/zk/cltz/sxkdxN0000302400"]
  { h with crossData := CrossOracleS73.cd_x64_kissat_preprocess }
@[expose] def ext_kissat_preprocess : List (SigEntry × Nat) :=
  [(("kissat_lucky", [i64], [i64]), 1624),
   (("kissat_search_propagate", [i64], [i64]), 1064),
   (("kissat_sparse_collect_impl", [i64, .bool], [i64]), 616),
   (("kissat_compact", [i64], [i64]), 1192),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 112),
   (("kissat_probe", [i64, .bool], [i64]), 1432)]

@[expose] def hint_kissat_simplify : x64Isa.Hints := _decH #[
  "L50181120211C160020100A50100809201120100808B0018001000000000000000024B6602000124B6D020",
  "00414B01000114B01000034BN6LC183010134BN6LC03000344BN6LCV804000314B01000402001423154230",
  "3022300auWcWYdmXZXeiuWaC0meWmYWeeYWWWX10XWmeaaeXYaaWnWmWG0mWWWWWWWW00d+j+/lptlzxtt+z+/",
  "+V00021000"]
@[expose] def ext_kissat_simplify : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 200),
   (("kissat_probe", [i64, .bool], [i64]), 1432),
   (("kissat_eliminate", [i64, .bool], [i64]), 1592)]

@[expose] def hint_kissat_search : x64Isa.Hints :=
  let h := _decH #[
  "ZT3120380911121101282C0A080C0A301808160808201C0C08080CN0114101110801100C1A081100111C0A",
  "0C1C0A0C10111C0910050C040601011A012121013A08010818090808080806060A0A280C0A091108183008",
  "11080A0E0707401809280019310008001A180800060C0020100A5010080931001111080811004011S00180",
  "01000000000000000014B01000114B01000514B1C1010224BX1C182010114B01000114B37E21030314B37E",
  "2103035YF7YGEYH24BYN80500045YF7YGEYH24BYN81C501124YH24BYGEYF704000344BYH2YGEYF71840100",
  "84BYH2YGEYF7ZNFZO6ZMCZL508000274BYH2YGEYF7ZNFZO6ZMC187010174BYH2YGEYF7ZNFZV8ZO61570101",
  "64BYH2YGEYF7ZO6a250600034YF7YGEYH24B18401005YF7YGEYH24BaK628C502054YF7YGEYH24B04000244",
  "BYF7YGEYH204000244BYF7YGEYH204000444BYF7YGEYH204000344BYF7YGEYH204000064BYF7YGEYH2cACc",
  "96186010164BYF7YGEYH2cACc9606000374BYF7YGEYH2cACc96cI807000B02001a0230642260X223319432",
  "53060425226034313325060732312525430731302013023132cE5123amWWWaWWXmWnyWeuWaeWWcaWuenmWe",
  "WaimWWWWWWWWWWWWYamaamWWeeaWWp////mWfmYiWZgWeWZp30YWaWmYYYXYWWWWWWWWWWWWWWWoWaWaWWeeeW",
  "WWWWWWWWWWWWWYWWWWWWWWWWWWmWWWWWW80fWbWWWeXeXXYWenXXWnWbWemXXWWemWeWWfWoWWWWqaaYeanaWX",
  "WbWmofeXaWWWWWWYWWmeeWqWmea40aWWWWmWWWWWWWWWaWWWWWWWWWYWWWWWWWWWWWWWWWWWWWWWWWWWWWaWWW",
  "WaWWWWWWW00Z//j/n//llylyzx/kzzy+j/n/c/zz//k//l/tj+hv+++ttrxlszs+z/n++xjlzt//////x/+/ll",
  "+d+/ltN00044024800"]
  { h with crossData := CrossOracleS73.cd_x64_kissat_search }
@[expose] def ext_kissat_search : List (SigEntry × Nat) :=
  [(("kissat_flush_trail", [i64], [i64]), 1080),
   (("kissat_lucky", [i64], [i64]), 1624),
   (("kissat_set_watermark", [i64, i64, i64], []), 32),
   (("kissat_search_propagate", [i64], [i64]), 1064),
   (("kissat_reduce", [i64, .bool], [i64]), 1288),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("kissat_restart", [i64], []), 232),
   (("kissat_reorder_impl", [i64], [i64]), 352),
   (("kissat_rephase", [i64], []), 1288),
   (("kissat_simplify", [i64, .bool, .bool], [i64]), 1624),
   (("kissat_decide", [i64], [i64]), 232),
   (("kissat_switch_search_mode", [i64], []), 224),
   (("kissat_analyze", [i64], [i64]), 1432)]

@[expose] def hint_kissat_solve_bytes_seeded : x64Isa.Hints := _decH #[
  "U610101080908090808080409060C05111003110100083118081G011C110830018001000000009542OHPBT",
  "D9I185010602021K4307329020035231AI22A1522920aYeWaWWWWWW00XWWeWmWWWWW00mWaWgnaYXaL0Xeo0",
  "0l/z+//t/YztvuoL000320200"]
@[expose] def ext_kissat_solve_bytes_seeded : List (SigEntry × Nat) :=
  [(("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 200),
   (("kissat_parse_dimacs_body_impl", [i64, i64], [i64]), 1112),
   (("kissat_preprocess", [i64], [i64]), 1656),
   (("kissat_search", [i64], [i64]), 1704),
   (("kissat_extend_stack", [i64], []), 40),
   (("kissat_unpermute_model", [i64], []), 0),
   (("kissat_check_model", [i64, i64, i64, i64, i64], [i64]), 48)]

@[expose] def hint_kissat_solve_bytes : x64Isa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_solve_bytes : List (SigEntry × Nat) :=
  [(("kissat_solve_bytes_seeded", [i64, i64, i64, i64, i64, i64], [i64]), 1752)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_preprocess, hint_kissat_simplify,
    hint_kissat_search, hint_kissat_solve_bytes_seeded, hint_kissat_solve_bytes]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_lucky", [i64], [i64]), 1624),
   (("kissat_search_propagate", [i64], [i64]), 1064),
   (("kissat_sparse_collect_impl", [i64, .bool], [i64]), 616),
   (("kissat_compact", [i64], [i64]), 1192),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 112),
   (("kissat_probe", [i64, .bool], [i64]), 1432),
   (("kissat_backtrack", [i64, i64], []), 200),
   (("kissat_eliminate", [i64, .bool], [i64]), 1592),
   (("kissat_flush_trail", [i64], [i64]), 1080),
   (("kissat_set_watermark", [i64, i64, i64], []), 32),
   (("kissat_reduce", [i64, .bool], [i64]), 1288),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("kissat_restart", [i64], []), 232),
   (("kissat_reorder_impl", [i64], [i64]), 352),
   (("kissat_rephase", [i64], []), 1288),
   (("kissat_decide", [i64], [i64]), 232),
   (("kissat_switch_search_mode", [i64], []), 224),
   (("kissat_analyze", [i64], [i64]), 1432),
   (("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 200),
   (("kissat_parse_dimacs_body_impl", [i64, i64], [i64]), 1112),
   (("kissat_extend_stack", [i64], []), 40),
   (("kissat_unpermute_model", [i64], []), 0),
   (("kissat_check_model", [i64, i64, i64, i64, i64], [i64]), 48)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Search
