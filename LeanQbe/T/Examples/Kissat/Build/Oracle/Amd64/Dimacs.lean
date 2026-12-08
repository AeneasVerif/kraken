module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS00

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Dimacs

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rax, Reg64.rdi, Reg64.r12, Reg64.r8, Reg64.rbp, Reg64.rcx, Reg64.rbx, Reg64.rdx,
  Reg64.r14, Reg64.rsi, Reg64.r15]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rax), (.gpr Reg64.rdi), (.flag CondCode.c), (.gpr Reg64.rcx), (.flag CondCode.z),
  (.gpr Reg64.rdx), (.gpr Reg64.rsi), (.flag CondCode.nc), (.gpr Reg64.r8), (.flag CondCode.nz),
  (.gpr Reg64.r9), (.flag CondCode.l), (.gpr Reg64.r12), (.flag CondCode.g), (.gpr Reg64.r15),
  (.gpr Reg64.r14), (.gpr Reg64.rbx), (.gpr Reg64.rbp)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_is_ws : x64Isa.Hints := _decH #["41001020000000000020J0000000"]
@[expose] def ext_kissat_is_ws : List (SigEntry × Nat) := []

@[expose] def hint_kissat_is_digit : x64Isa.Hints := _decH #["211020000000001010000000"]
@[expose] def ext_kissat_is_digit : List (SigEntry × Nat) := []

@[expose] def hint_kissat_skip_ws_comments : x64Isa.Hints := _decH #[
  "G22130405020400022004020200020002300100010015610101041561310101020010XWWW00YYYZWYYW00X",
  "XXWaWXf1000yyzytyybT0000000"]
@[expose] def ext_kissat_skip_ws_comments : List (SigEntry × Nat) := []

@[expose] def hint_kissat_skip_ws1 : x64Isa.Hints := _decH #[
  "O3007030403020302050405020002030403021002030403026001000100000000000000013564170030003",
  "3564170030002256411020100010eXWWWWWXWW00ammammammf4000Z/o+lo+/o+lbN0000000"]
@[expose] def ext_kissat_skip_ws1 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_read_nat : x64Isa.Hints := _decH #[
  "Q3007050503020300020505080233050307000205050802340502500100010000000021562031020015635",
  "0310310256413503203000eWWWWWWWW10XWmWWee00ammfWeaa40eWWW00l/o+la/dtpN0000000"]
@[expose] def ext_kissat_read_nat : List (SigEntry × Nat) := []

@[expose] def hint_kissat_parse_header : x64Isa.Hints :=
  let h := _decH #[
  "ZT321004030204010221040202010201021719011700040002010200040002110203040302000203021929",
  "29000703040302000203040302100203040302030708080002080302200001020400020800080703024A00",
  "07030403020002030403021002030403020307080800020803022000010204000208000807030200K00100",
  "01000000000256651120100000000025665112010425665102010A2566502000135665U103000225665112",
  "010B2566502000135665XU00300022566510201062566502000225665238202002566523820206365ZDA56",
  "03000146556ZDAZE004000236556ZDA1030106265ZDA020002365ZDA56238302000XWWWWWWWWWWWWWWWWWW",
  "XYWWWWWWWWWWWWWWWWWvoWWWWWWWWWYaWWWWXWWW00YWWYYWWaWWmYWWWWWWWYWWXWWeWXWaWWWWWWWWWWmYWW",
  "WWWWWYYYZWYYW00XaWXbWYYYWfXWfXWoeWXaWomaaaWoYWoYXanYaoWfXWfXWoefXXXWaWXf10XWWWWWWWWWWW",
  "WWWWWWWXWWWWWWWWWWWWWWWWWeWWWWWWWWWWWWWWWWWW00Z///yp/yq/xvx/by/bz+hl/yp+gltpt+hv+hxysz",
  "xsh/by/bz+hljyyzytyybT0000000"]
  { h with crossData := CrossOracleS00.cd_x64_kissat_parse_header }
@[expose] def ext_kissat_parse_header : List (SigEntry × Nat) := []

@[expose] def hint_kissat_next_lit : x64Isa.Hints := _decH #[
  "Y8300213040502040002200402020002000217140808030208030220000502040002080008070302400412",
  "000000070808030208030220000502040002080008070302400412000000D0010001000000000000000024",
  "1561020100000000024156102010424156132010A156010001156238102002564123820208156010002156",
  "2381020025641238202000XYaWWWWWWWWWafWWWWWWWWmWWWWaWWW10aWWYWWmWWWWXWWWmWaWWeeeiWeeW00Y",
  "eWYeXbWeeeWfWWoWfeYYXaaaaWmWba40uWWWYWWWWWWXWWWWmWWWWWWWWWWWWWW00l/vl/vdyq/ldl/b/+f/bd",
  "xvztppto/pmtN0000000"]
@[expose] def ext_kissat_next_lit : List (SigEntry × Nat) := []

@[expose] def hint_kissat_check_model : x64Isa.Hints := _decH #[
  "X0723934040005440B0C0D0C0E12100213040502040002200402020002000219008001000100000000225F",
  "6G02000035F6G7H1E3010145F6GGE7H1C4010525F6G102010025F6G102010425F6G1320101080230450670",
  "890mWWWaYWW+WWk80XXXXmXXWWWeeWWWWW20mmmYWWqmmaWXWbWmG0YWWW00++kk+h+kY+/pzr/n++V0000562",
  "8A400"]
@[expose] def ext_kissat_check_model : List (SigEntry × Nat) :=
  [(("kissat_parse_header", [i64, i64, i64], [.bool]), 0),
   (("kissat_next_lit", [i64, i64], [i64]), 0)]

@[expose] def hint_kissat_skip_clause : x64Isa.Hints := _decH #[
  "43404140440010001000000000000000224G5C0200010402906100000qA000l+d3000026200"]
@[expose] def ext_kissat_skip_clause : List (SigEntry × Nat) :=
  [(("kissat_next_lit", [i64, i64], [i64]), 0)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_is_ws, hint_kissat_is_digit,
    hint_kissat_skip_ws_comments, hint_kissat_skip_ws1, hint_kissat_read_nat,
    hint_kissat_parse_header, hint_kissat_next_lit, hint_kissat_check_model,
    hint_kissat_skip_clause]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Dimacs
