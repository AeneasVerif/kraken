module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS00

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Dimacs

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64 Kraken.X64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rcx, Reg64.rdi, Reg64.r12, Reg64.r8, Reg64.rbp, Reg64.rbx, Reg64.rdx, Reg64.r14,
  Reg64.rsi, Reg64.r15]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rax), (.gpr Reg64.rdi), (.flag CondCode.c), (.flag CondCode.z), (.gpr Reg64.rdx),
  (.gpr Reg64.rcx), (.gpr Reg64.rsi), (.flag CondCode.nc), (.gpr Reg64.r8), (.flag CondCode.nz),
  (.gpr Reg64.r9), (.flag CondCode.l), (.gpr Reg64.r12), (.flag CondCode.g), (.gpr Reg64.r15),
  (.gpr Reg64.r14), (.gpr Reg64.rbx), (.gpr Reg64.rbp)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_is_ws : x64Isa.Hints := _decH #["41001020000000000020J0000000"]
@[expose] def ext_kissat_is_ws : List (SigEntry × Nat) := []

@[expose] def hint_kissat_is_digit : x64Isa.Hints := _decH #["211020000000001010000000"]
@[expose] def ext_kissat_is_digit : List (SigEntry × Nat) := []

@[expose] def hint_kissat_skip_ws_comments : x64Isa.Hints := _decH #[
  "E22100304020305022503020505124001500100156151010115615101031561010101020010eWW00aWeWYW",
  "00YWbWnf1000Xx/r+ybT0000000"]
@[expose] def ext_kissat_skip_ws_comments : List (SigEntry × Nat) := []

@[expose] def hint_kissat_skip_ws1 : x64Isa.Hints := _decH #[
  "O3007050305020502040304020002050305021002050305026001000100000000000000013564170030003",
  "3564170030002256411020100010eXWWWWWXWW00ammammammf4000Z/o+lo+/o+lbN0000000"]
@[expose] def ext_kissat_skip_ws1 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_read_nat : x64Isa.Hints := _decH #[
  "Q3007040405020500020404080235040507000204040802330402500100010000000021562051020015634",
  "0510310256413405203000eWWWWWWWW10XWmWWee00ammfWeaa40eWWW00l/o+la/dtpN0000000"]
@[expose] def ext_kissat_read_nat : List (SigEntry × Nat) := []

@[expose] def hint_kissat_parse_header : x64Isa.Hints :=
  let h := _decH #[
  "ZR321003010203050225030205051217190517000300020502000300021002050305020002050219292900",
  "0705030502000205030502100205030502050708080002080502200001020300020800080705024A000705",
  "0305020002050305021002050305020507080800020805022000010203000208000807050200K001000100",
  "00000002566415201002566415201012566415201032566410201062566402000135664T50300022566410",
  "2010B2566402000135664XT00300022566410201062566402000225664258202002566425820206364ZCA5",
  "603000146456ZCAZD004000236456ZCA1030106264ZCA020002364ZCA5625830201020010XWWWWWWWWWWWW",
  "WWWWWWXYWWWWWWWWWWWWWWWWWvoWWWWWWWWWYaWWWeWW00YWWYYWWaWWmYWWWWWWWYWWXWWeWXWaWWWWWWWWWW",
  "mYWWWWWWWaWeWYW00XaWXbWYYYWfXWfXWoeWXaWomaaaWoYWoYXanYaoWfXWfXWoefYWbWnf10XWWWWWWWWWWW",
  "WWWWWWWXWWWWWWWWWWWWWWWWWeWWWWWWWWWWWWWWWW00Z///yp/yq/xvx/by/bz+hl/yp+gltpt+hv+hxyszxs",
  "h/by/bz+hljx/r+ybT0000000"]
  { h with crossData := CrossOracleS00.cd_x64_kissat_parse_header }
@[expose] def ext_kissat_parse_header : List (SigEntry × Nat) := []

@[expose] def hint_kissat_next_lit : x64Isa.Hints := _decH #[
  "Y6350210030402030502250302050512171308080002080502200004020300020800080705024003120000",
  "05070808000208050220000402030002080008070502400312000000D00100010000000000000000241561",
  "52010024156152010124156152010324156102010615601000115625810200256412582020815601000215",
  "62581020025641258202000XYaWWWWWWWWWafWWWWWWWWmWWXWWW10aWWYWWmWWWWXWWWmWaWWmXWWeW00YeWY",
  "eXbWeeeWfWWoWfeYYXaeWqYba40uWWWYWWWWWWXWWWWmWWWWWWWWWWWW00l/vl/vdyq/ldl/b/+f/bdxvztl+t",
  "xmtN0000000"]
@[expose] def ext_kissat_next_lit : List (SigEntry × Nat) := []

@[expose] def hint_kissat_check_model : x64Isa.Hints := _decH #[
  "U723933030004430B0C0D0C0E1215021003040203050225030205051219009001000100000000225F6G020",
  "00035F6G7H1E3010145F6GGE7H1C4010525F6G152010025F6G152010125F6G152010325F6G102010108023",
  "0400560780aWWWaYWW+WWk80YWaWXWWWeeWWWWW20XWYmeqmmaWXWbWmG0YWWW00Xzz/w/kY+/pzr/n++V0000",
  "55279400"]
@[expose] def ext_kissat_check_model : List (SigEntry × Nat) :=
  [(("kissat_parse_header", [i64, i64, i64], [.bool]), 0),
   (("kissat_next_lit", [i64, i64], [i64]), 0)]

@[expose] def hint_kissat_skip_clause : x64Isa.Hints := _decH #[
  "43303130340010001000000000000000224G5C0200010402805100000qA000l+d3000025200"]
@[expose] def ext_kissat_skip_clause : List (SigEntry × Nat) :=
  [(("kissat_next_lit", [i64, i64], [i64]), 0)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_is_ws, hint_kissat_is_digit,
    hint_kissat_skip_ws_comments, hint_kissat_skip_ws1, hint_kissat_read_nat,
    hint_kissat_parse_header, hint_kissat_next_lit, hint_kissat_check_model,
    hint_kissat_skip_clause]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Dimacs
