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
  Reg64.rax, Reg64.rdi, Reg64.r14, Reg64.r8, Reg64.rbp, Reg64.rcx, Reg64.rbx, Reg64.rdx,
  Reg64.r12, Reg64.rsi, Reg64.r15]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rax), (.gpr Reg64.rdi), (.flag CondCode.c), (.gpr Reg64.rcx), (.gpr Reg64.rdx),
  (.flag CondCode.z), (.gpr Reg64.rsi), (.flag CondCode.nc), (.gpr Reg64.r8),
  (.flag CondCode.nz), (.gpr Reg64.r9), (.flag CondCode.l), (.gpr Reg64.r14),
  (.flag CondCode.g), (.gpr Reg64.r12), (.gpr Reg64.rbx), (.gpr Reg64.rbp), (.gpr Reg64.r15)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_is_ws : x64Isa.Hints := _decH #["41001020000000000020J0000000"]
@[expose] def ext_kissat_is_ws : List (SigEntry × Nat) := []

@[expose] def hint_kissat_is_digit : x64Isa.Hints := _decH #["211020000000001010000000"]
@[expose] def ext_kissat_is_digit : List (SigEntry × Nat) := []

@[expose] def hint_kissat_skip_ws_comments : x64Isa.Hints := _decH #[
  "E2213040102040500121105020002300100010015610101031561010101020010XWWW00YYeaYW00XXaWXe1",
  "000yztvzpT0000000"]
@[expose] def ext_kissat_skip_ws_comments : List (SigEntry × Nat) := []

@[expose] def hint_kissat_skip_ws1 : x64Isa.Hints := _decH #[
  "N30070304030204030204080402080002130403020400022001000104256411020100010XXWWYWem00mmXX",
  "Wae4000X+ldz+lppN0000000"]
@[expose] def ext_kissat_skip_ws1 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_read_nat : x64Isa.Hints := _decH #[
  "N330708080002080302200004020400020408000807030230010001021562381020025641238202000XWWW",
  "WWWW10XWWXWWe00oWmmaa40mWWWW00/+f/cltpN0000000"]
@[expose] def ext_kissat_read_nat : List (SigEntry × Nat) := []

@[expose] def hint_kissat_parse_header : x64Isa.Hints :=
  let h := _decH #[
  "ZM321003080203050112100502010217190117000300020301021301030201000200020302192929000703",
  "0103020100021301030201000203070808000208030220000102010002010800080703024A000703010302",
  "010002130103020100020307010100020103022000080206000206110001070302F0010001002645611201",
  "00264561120103264561120107264560200022645610201082566402000225664102010326456020002264",
  "56238202002645623820205364Z8A5603000235664Z8A1030105264Z8A23120200364Z8A56231302000eWW",
  "YWWWWWWWWWWWWnWWWWWWWWWWWWWWZceWWWWWWXYWWXWWW00YWWYYWWmWaaWWmWWXWWXWWeWYYWWeWWWWWaaWWm",
  "WWYYeaYW00XaWXXWeeeYYWaeaWWoWmmaaaXXWYaYaeoeYYWaeaanXaWXe10XWWWWWWWWWWWWWWWWmWWWWWWWWW",
  "WWWWXWWWWWWWWWWWWWW00///yp/+i/ldlvy/tpt/+f/cltpty+lxvxtkvlvy/tptsyztvzpT0000000"]
  { h with crossData := CrossOracleS00.cd_x64_kissat_parse_header }
@[expose] def ext_kissat_parse_header : List (SigEntry × Nat) := []

@[expose] def hint_kissat_next_lit : x64Isa.Hints := _decH #[
  "Y8300213040802040500121305020002171508080302080302200004020400020408000807030240051200",
  "000007080803020803022000040204000204080008070302400512000000A0010001002415610201002415",
  "61020103241561020107156010001156238102002564123820207156010002156238102002564123820200",
  "0aemWWWWWWWWXYeWWWWWWWeWWaWWW10mWWmWaWWWWWeWWeWYWWefWmeW00fWWfWeeYYYWYeWamaaXXWoaamWbW",
  "40ZWWWWeWWWWWWeWWWaWWWWWWWWWWWW00l/b//a/pdxvx/vl/olvpzy+xps/dslN0000000"]
@[expose] def ext_kissat_next_lit : List (SigEntry × Nat) := []

@[expose] def hint_kissat_check_model : x64Isa.Hints := _decH #[
  "U723935050004450B0C0D0C00121002130406020405001213050200021900700100010225E6F02000035E6",
  "F7G1H3010145E6FGH7G1C4010525E6F102010025E6F102010325E6F1020101080230450670890mWWWaYWW+",
  "WWk80XXaYXWWWeeWWWWW20moWWqWmaWXWbWmG0YWWW00k+kxy+v+/pzr/n++V00005682A400"]
@[expose] def ext_kissat_check_model : List (SigEntry × Nat) :=
  [(("kissat_parse_header", [i64, i64, i64], [.bool]), 0),
   (("kissat_next_lit", [i64, i64], [i64]), 0)]

@[expose] def hint_kissat_skip_clause : x64Isa.Hints := _decH #[
  "435051505200100010224F5E0200010408906100000qA000Z+d3000026800"]
@[expose] def ext_kissat_skip_clause : List (SigEntry × Nat) :=
  [(("kissat_next_lit", [i64, i64], [i64]), 0)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_is_ws, hint_kissat_is_digit,
    hint_kissat_skip_ws_comments, hint_kissat_skip_ws1, hint_kissat_read_nat,
    hint_kissat_parse_header, hint_kissat_next_lit, hint_kissat_check_model,
    hint_kissat_skip_clause]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Dimacs
