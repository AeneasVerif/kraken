module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Parse

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbp, Reg64.rsi, Reg64.rbx, Reg64.rdi, Reg64.r12, Reg64.r13, Reg64.rax, Reg64.rcx,
  Reg64.r14, Reg64.r15]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rax), (.gpr Reg64.rbp), (.flag CondCode.nc), (.gpr Reg64.rcx), (.gpr Reg64.rdx),
  (.flag CondCode.nz), (.gpr Reg64.rdi), (.flag CondCode.c), (.gpr Reg64.r8), (.gpr Reg64.rsi),
  (.gpr Reg64.r12), (.gpr Reg64.r13), (.gpr Reg64.rbx), (.flag CondCode.z), (.gpr Reg64.r9),
  (.gpr Reg64.r15), (.gpr Reg64.r14), (.flag CondCode.g), (.slot 0 .w64), (.slot 3 .w64),
  (.slot 1 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_activate_literal : x64Isa.Hints := _decH #[
  "XP30010213241504431607040618191324240240001010002A0665030219142510020300002302060A0810",
  "001207351B05140433031232004510500000002581514CR6X1305A00100000084YJA8151YI610441107YJA",
  "8151YI6YK8Z0B4C1074111040010232O51V6XmXsdayWpmoWcWfrWiiqfYfmgwqYtXj10eWWWWWWWWWWWWWXWW",
  "WWWWWWWWWWWW00aWeeWYabWYWXYWemWWWWWaWWWWWYW80uWpXWjWWmWWZWWWWWWWWWWmWWWmWWW00////t/ll/",
  "xtn/x/zx/k//////t//+l/x/F000042045"]
@[expose] def ext_kissat_activate_literal : List (SigEntry × Nat) :=
  [(("f64u_inv_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16)]

@[expose] def hint_kissat_parse_clause : x64Isa.Hints := _decH #[
  "ZU311A1B1620007D0D1803030E02200D0002040E120913130900190910091000230808230303002D050F0G",
  "122G3502051023030317133303031713330303171333030317100302071023030317000710070523203H0D",
  "030709290307151A29090A070D0D1D0003000022340204351B1618111A190E651405042D250404B400J001",
  "00010049A4C71BB34F94031099A4C71BBD6DIHJ595K2GF90213AMGNF4CBBD6DIHJ5K719A280A1201BMGNF4",
  "CBBD6DIHJ5K719AS810B11056YH471BB4CYIFYJ90610007YH4YIFYJ99A4C71BB107111079A4C71YH4YIFYJ",
  "9BB107811389A4C71YH4YIFYJ9BBYN008a800189A4C71YH4YIFYJ9BBYN008a800189A4C71YH4YIFYJ9BBYN",
  "008a800189A4C71YH4YIFYJ9BBYN008a800824C711B201104YH471BB4C2934123534C71b5B03400034C71b",
  "5B1A34114000000394CbK3cB1cDAbM0cF9c98c76c5B09200284CbK3cB1cDAbM0cF9c98c760820070202372",
  "30374336311D223022230K2327822621fQ6xZkziZZWaligrfukiWWWcWWcWXxWWYWeuWXYdYakaeyenmWWXnW",
  "iWWnYaammWcWaXywL0eXXWWWWWWWWWmeWWaWaWWWXWeWWeWeWWmWXWWYWWWmWWWWWWWWWWYWXWmWWWW00aWmmW",
  "WWYXWmWgaWYYWYgWXWmamWbWaWWeWWmWXWWgeWYWmWWWWWWXWemaXeWW00XWWWWWWWWXaWWWeWWWWWZWWZWWfm",
  "WWWWiWmWZmWdWWkWWuWWWmWYmWinoWWWWYWWWWW00///////tt++////xz+/xZp/xv/vZ/z+lo//m/t//l/+//",
  "z//Xl/xu///////ymk/tyl//V00046204589"]
@[expose] def ext_kissat_parse_clause : List (SigEntry × Nat) :=
  [(("kissat_next_lit", [i64, i64], [i64]), 0),
   (("kissat_activate_literal", [i64, i32], []), 64),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 328)]

@[expose] def hint_kissat_tumble_finish : x64Isa.Hints := _decH #[
  "X63E0213140500000E101D00020002393D09193D09193D0918092D0800020738002D080700000E40000000",
  "23467EC40300004467EC4A319401004467EC4A310401000XWWciWWvXwZqdiWWnWb30eWWeWWWWWWWWXWWXW0",
  "0aWWbWWWWWWWWemWWm80YaWmeWeWmXaaWWWW00//tl/qz/x/t/l/cz/+bF00000"]
@[expose] def ext_kissat_tumble_finish : List (SigEntry × Nat) := []

@[expose] def hint_kissat_parse_dimacs_body_impl : x64Isa.Hints := _decH #[
  "YF30340713050205A00902073007954D0D30175G1D0D0D000D0B170G001D0D3017200713090607090D0017",
  "130D070007152E021319050205363D06163D06163D0618062D0800020738002D080700000EJ00100010024",
  "C5102000124C5102000044CB4E351104010044CB4E35110401062514C14201002514C3BGA2030024C5133B",
  "02030024C512BA202013514CXHA343G303005XFBXGG514CXHA0500063514CXVA343G3030934CYL45110301",
  "0034C51YL4103010334C51YL4103010624CYL402000144CYL4ZDEZI904000054CYL4ZDEZI9ZG3165010054",
  "CYL4ZDEZI9ZG3105010304001023ZG2306122700YWWiuWXoZqdekuWYnmWWaWWWXWYWWWaWWWWaWWd+gWuWbg",
  "riWXXL0mWWmWWWWWWWWWmWWefWmeWWWeWWWWYmWWmWWWWWeWmWWWWWee00eWWgWWWWWWWWgeaaaamWbWaWaWYW",
  "eXgWWeYmeWWaWgWWWWbaa00aeXWmWmXWYeWWWWWWWWWWWWWWWWWWWWWWWWWWWWeXWWWaWWW00X///k//fx/t/l",
  "+//Xlttps/dslt/p/Z/liZ//du/l//p/X////mttV0001520458"]
@[expose] def ext_kissat_parse_dimacs_body_impl : List (SigEntry × Nat) :=
  [(("kissat_next_lit", [i64, i64], [i64]), 0),
   (("kissat_parse_clause", [i64, i64], [i64]), 424),
   (("kissat_search_propagate", [i64], [i64]), 1000),
   (("kissat_defrag_vectors_impl", [i64], []), 152)]

@[expose] def hint_kissat_parse_dimacs_body : x64Isa.Hints := _decH #["000000000000300000"]
@[expose] def ext_kissat_parse_dimacs_body : List (SigEntry × Nat) :=
  [(("kissat_parse_dimacs_body_impl", [i64, i64], [i64]), 1064)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_activate_literal,
    hint_kissat_parse_clause, hint_kissat_tumble_finish, hint_kissat_parse_dimacs_body_impl,
    hint_kissat_parse_dimacs_body]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("f64u_inv_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 16),
   (("kissat_next_lit", [i64, i64], [i64]), 0),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 328),
   (("kissat_search_propagate", [i64], [i64]), 1000),
   (("kissat_defrag_vectors_impl", [i64], []), 152)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Parse
