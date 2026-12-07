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
  (.gpr Reg64.rax), (.gpr Reg64.rdi), (.flag CondCode.c), (.gpr Reg64.rcx), (.gpr Reg64.rdx),
  (.flag CondCode.z), (.gpr Reg64.rsi), (.flag CondCode.nc), (.gpr Reg64.r8),
  (.flag CondCode.nz), (.gpr Reg64.r9), (.flag CondCode.l), (.gpr Reg64.r12),
  (.flag CondCode.g), (.gpr Reg64.r15), (.gpr Reg64.r14), (.gpr Reg64.rbx), (.gpr Reg64.rbp)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_is_ws : x64Isa.Hints := _decH #["41001020000000000020J0000000"]
@[expose] def ext_kissat_is_ws : List (SigEntry × Nat) := []

@[expose] def hint_kissat_is_digit : x64Isa.Hints := _decH #["211020000000001010000000"]
@[expose] def ext_kissat_is_digit : List (SigEntry × Nat) := []

@[expose] def hint_kissat_skip_ws_comments : x64Isa.Hints := _decH #[
  "F221304010204050002200502020002300100010015610101031561310101020010XWWW00YYYWYYW00XXWa",
  "WXe1000yzytyzpT0000000"]
@[expose] def ext_kissat_skip_ws_comments : List (SigEntry × Nat) := []

@[expose] def hint_kissat_skip_ws1 : x64Isa.Hints := _decH #[
  "S3007030403020403020408040208000203040302041002030403020440010001000000000000000425641",
  "1020100010eXWWWYWem00aWmeXXWae4000X/v+lpz+lppN0000000"]
@[expose] def ext_kissat_skip_ws1 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_read_nat : x64Isa.Hints := _decH #[
  "R3007040403020300020404080233040307000204040802310402015001000100000000215620310200156",
  "340310310256413403203000aWWWWWWWW10XWmWWee00aWmfWeaa40eWWW00d/v+la/dtpN0000000"]
@[expose] def ext_kissat_read_nat : List (SigEntry × Nat) := []

@[expose] def hint_kissat_parse_header : x64Isa.Hints :=
  let h := _decH #[
  "a7321003080203050102210502020102171901170003000203010200030002031002030103020100020302",
  "19292900070301030201000203010302011002030103020103070808000208030220000102010002010800",
  "080703024A0007030103020100020301030201100203010302010307080800020803022000010206000206",
  "08000807030200H00100010000000002645611201000000000256641120103256641020109264560200022",
  "64561020109256640200022566410201042645602000226456238202002645623820205364ZJA560300023",
  "6456ZJA1030104264ZJA020002364ZJA56238302000mWWWWWWWWWWWWWWWWYaWWWWWWWWWWWWWWWXpaWWWWWW",
  "WWYaWWWXWWW00XWWeeWWmWaWmWWYWWWaWWaWXWWeXWWWaWWWWWYWeWWXWWWYYYWYYW00oWaaWeeeYWeaWnWmWY",
  "eYYWmmmaWmeXYXYafaXWaYWemefXXWaWXe10mWWWWWWWWWWWWWWWWYWWWWWWWWWWWWWWWWmWWWWWWWWWWWWWWW",
  "W00X///+f/vp/ldly/dv++k//vdyv++k/v+lpzyzxtit+lpy/ldljyzytyzpT0000000"]
  { h with crossData := CrossOracleS00.cd_x64_kissat_parse_header }
@[expose] def ext_kissat_parse_header : List (SigEntry × Nat) := []

@[expose] def hint_kissat_next_lit : x64Isa.Hints := _decH #[
  "Y9300213040802040500022005020200021715080803020803022000040204000204080008070302400512",
  "00000007080803020803022000040204000204080008070302400512000000D00100010000000000000000",
  "24156102010000000002415610201032415613201091560100011562381020025641238202071560100021",
  "562381020025641238202000enWWWWWWWWWYamWWWWWWWmWWWaWWW10XWWXWWeWWWWWmWWmWaWWeeeWeeW00oW",
  "WoWmmaaaWamWfWeeYYXaaaWmWbW40cWWWWmWWWWWWmWWWeWWWWWWWWWWWWW00Z/+h/+f/cltpt/o//a/pdxvzt",
  "pto/pslN0000000"]
@[expose] def ext_kissat_next_lit : List (SigEntry × Nat) := []

@[expose] def hint_kissat_check_model : x64Isa.Hints := _decH #[
  "V723935050004450B0C0D0C0E121002130406020405000220050202000219008001000100000000225F6G0",
  "2000035F6G7H1E3010145F6GGE7H1C4010525F6G102010025F6G102010325F6G1320101080230450670890",
  "mWWWaYWW+WWk80XXXWXXWWWeeWWWWW20mmYWWqWmaWXWbWmG0YWWW00++k+h+kv+/pzr/n++V00005628A400"]
@[expose] def ext_kissat_check_model : List (SigEntry × Nat) :=
  [(("kissat_parse_header", [i64, i64, i64], [.bool]), 0),
   (("kissat_next_lit", [i64, i64], [i64]), 0)]

@[expose] def hint_kissat_skip_clause : x64Isa.Hints := _decH #[
  "43505150540010001000000000000000224G5C0200010402906100000qA000l+d3000026200"]
@[expose] def ext_kissat_skip_clause : List (SigEntry × Nat) :=
  [(("kissat_next_lit", [i64, i64], [i64]), 0)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_is_ws, hint_kissat_is_digit,
    hint_kissat_skip_ws_comments, hint_kissat_skip_ws1, hint_kissat_read_nat,
    hint_kissat_parse_header, hint_kissat_next_lit, hint_kissat_check_model,
    hint_kissat_skip_clause]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Dimacs
