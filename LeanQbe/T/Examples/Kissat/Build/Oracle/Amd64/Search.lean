module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS75
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS76

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Search

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbx, Reg64.rdi, Reg64.r12, Reg64.rax, Reg64.r14, Reg64.rdx, Reg64.rsi, Reg64.rcx,
  Reg64.rbp, Reg64.r15, Reg64.r9, Reg64.r8]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag CondCode.nz), (.flag CondCode.z), (.gpr Reg64.r12), (.gpr Reg64.r8), (.gpr Reg64.rsi),
  (.gpr Reg64.rdx), (.gpr Reg64.rax), (.flag CondCode.c), (.gpr Reg64.rdi), (.gpr Reg64.r14),
  (.flag CondCode.nc), (.gpr Reg64.rbx), (.gpr Reg64.rcx), (.slot 1 .w64), (.gpr Reg64.rbp),
  (.gpr Reg64.r15), (.slot 2 .w64), (.slot 0 .w64), (.gpr Reg64.r9)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_preprocess : x64Isa.Hints :=
  let h := _decH #[
  "XD302112110120111011131415005106073008090607302000310110110101160A60002011001010215110",
  "101111B00160010000000000000000000000814B191010044BU5Q3S4296402042XG94B0200002XG94B0200",
  "032XG94B02000714B01000014B01000202001YD20231XL51aoefZamWcWifYeeWaXmXpWZmZmgoecWfJ0mWWW",
  "WWYWWWWWWaWYWWWWWWWW00faoWafWqeYmWWXXgfeWgaYWXaXWaoeqY40emWmWWWWWW00/////jsx/tj+dlw///",
  "zzZil/htvdytz/sxkdxN0000302400"]
  { h with crossData := CrossOracleS75.cd_x64_kissat_preprocess }
@[expose] def ext_kissat_preprocess : List (SigEntry × Nat) :=
  [(("kissat_lucky", [i64], [i64]), 1624),
   (("kissat_search_propagate", [i64], [i64]), 1080),
   (("kissat_sparse_collect_impl", [i64, .bool], [i64]), 616),
   (("kissat_compact", [i64], [i64]), 1208),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 112),
   (("kissat_probe", [i64, .bool], [i64]), 1448)]

@[expose] def hint_kissat_simplify : x64Isa.Hints := _decH #[
  "O5016112021151C00200A100A50060710060720112010060690016001000000000000000024B6502000124",
  "B6D02000414B01000114B01000034BL5NC163010914B010004020014231542303022300auWcWaW+WeZXeiu",
  "WaC0maWmWWWWeYWWWX10XWmeYefWYmqaWnWmWG0YWWWWWWWWW00d+j+/lvlb/w+tt+z+/+V00021000"]
@[expose] def ext_kissat_simplify : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 232),
   (("kissat_probe", [i64, .bool], [i64]), 1448),
   (("kissat_eliminate", [i64, .bool], [i64]), 1592)]

@[expose] def hint_kissat_search : x64Isa.Hints :=
  let h := _decH #[
  "ZV3120360711121101262C0A060C0A301606150606201C0C06060CN0114101110601100E1A061100111C0A",
  "0C1C0A0C10111C0710050C080401011A012121013A013A16070606060605050A0A260C0A07110616300611",
  "060A0F0909401607260017310006001A160600050C00200A100A50060710060731001111060611004011Q0",
  "016001000000000000000014B01000114B01000514B1C1010224BX1C162010114B01000114B39F21030314",
  "B39F2103035YF9YGFYH24BYN60500045YF9YGFYH24BYN61C501124YH24BYGFYF904000344BYH2YGFYF91A4",
  "0100AYH24BYGFYF9ZNDZO4ZOGZMCZMHZL50A00028YH24BYGFYF9ZNDZOGZMCZMH1E801018YH24BYGFYF9ZND",
  "ZVEZO4ZOG1H801007YH24BYGFYF9ZNDZVEZOG0700054YF9YGFYH24B16401005YF9YGFYH24BaM526C502054",
  "YF9YGFYH24B04000244BYF9YGFYH204000244BYF9YGFYH204000444BYF9YGFYH204000344BYF9YGFYH2040",
  "00064BYF9YGFYH2cB5cCC166010602001b86326311307A40832704426230372083820832cI5123YeWWWYWW",
  "WuWmZuXWiWYaWWZYWiaeuWaWYceWWWWWWWWWWWWWYamaamWWeeaWWp////mWfmYiWZgWeWZp30mYWWWWXXWnWW",
  "WWWWWWWWWWWWWfWYWYWmWeeeWWWWWWWWWWWWWWYWWWWWWWWWWWWmWWWWWW80amYmWWaWqWfXaWgYmmmemYmaeW",
  "mmWaeWaWWamfWWWeWqaaYeanaWXWbWmofeXaWWWWWWYWWmeeWqWmea40eWWWWeWWWWWWWWWYWWWWWWWWWXWWWW",
  "WWWWWWWWWWWWWWWWWWWWWWWWaWWWWaWWWWWWW00X//s/u//tt+d/byt/hw++lc/u/pl++//tl/t/xs/byzlk+t",
  "trxlszs+z/n++xjlzt//////x/+/ll+d+/ltN000350249800"]
  { h with crossData := CrossOracleS76.cd_x64_kissat_search }
@[expose] def ext_kissat_search : List (SigEntry × Nat) :=
  [(("kissat_flush_trail", [i64], [i64]), 1096),
   (("kissat_lucky", [i64], [i64]), 1624),
   (("kissat_set_watermark", [i64, i64, i64], []), 32),
   (("kissat_search_propagate", [i64], [i64]), 1080),
   (("kissat_reduce", [i64, .bool], [i64]), 1304),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("kissat_restart", [i64], []), 264),
   (("kissat_reorder_impl", [i64], [i64]), 352),
   (("kissat_rephase", [i64], []), 1288),
   (("kissat_simplify", [i64, .bool, .bool], [i64]), 1624),
   (("kissat_decide", [i64], [i64]), 232),
   (("kissat_switch_search_mode", [i64], []), 224),
   (("kissat_analyze", [i64], [i64]), 1448)]

@[expose] def hint_kissat_solve_bytes_seeded : x64Isa.Hints := _decH #[
  "U610101060706070606060807050C04111003110100063116061I011C110630016001000000009542OHPBT",
  "D9G165010602021K430632A020035231BI22B1522A20aYeWaWWWWWW00XWWeWmWWWWW00mWaWgnaYXaL0Xeo0",
  "0l/z+//t/YztvuoL000320200"]
@[expose] def ext_kissat_solve_bytes_seeded : List (SigEntry × Nat) :=
  [(("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 200),
   (("kissat_parse_dimacs_body_impl", [i64, i64], [i64]), 1128),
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
   (("kissat_search_propagate", [i64], [i64]), 1080),
   (("kissat_sparse_collect_impl", [i64, .bool], [i64]), 616),
   (("kissat_compact", [i64], [i64]), 1208),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 112),
   (("kissat_probe", [i64, .bool], [i64]), 1448),
   (("kissat_backtrack", [i64, i64], []), 232),
   (("kissat_eliminate", [i64, .bool], [i64]), 1592),
   (("kissat_flush_trail", [i64], [i64]), 1096),
   (("kissat_set_watermark", [i64, i64, i64], []), 32),
   (("kissat_reduce", [i64, .bool], [i64]), 1304),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("kissat_restart", [i64], []), 264),
   (("kissat_reorder_impl", [i64], [i64]), 352),
   (("kissat_rephase", [i64], []), 1288),
   (("kissat_decide", [i64], [i64]), 232),
   (("kissat_switch_search_mode", [i64], []), 224),
   (("kissat_analyze", [i64], [i64]), 1448),
   (("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), 200),
   (("kissat_parse_dimacs_body_impl", [i64, i64], [i64]), 1128),
   (("kissat_extend_stack", [i64], []), 40),
   (("kissat_unpermute_model", [i64], []), 0),
   (("kissat_check_model", [i64, i64, i64, i64, i64], [i64]), 48)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Search
