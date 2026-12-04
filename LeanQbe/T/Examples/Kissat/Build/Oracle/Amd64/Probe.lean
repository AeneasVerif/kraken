module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS32

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Probe

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rdi, Reg64.rsi, Reg64.rbx, Reg64.rbp, Reg64.rax, Reg64.rcx, Reg64.rdx, Reg64.r12,
  Reg64.r13, Reg64.r14, Reg64.r15]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag CondCode.nz), (.gpr Reg64.rax), (.gpr Reg64.rcx), (.gpr Reg64.rdx),
  (.flag CondCode.nc), (.gpr Reg64.rdi), (.gpr Reg64.r15), (.gpr Reg64.r8), (.flag CondCode.c),
  (.gpr Reg64.rbp), (.gpr Reg64.r13), (.flag CondCode.z), (.gpr Reg64.r14), (.gpr Reg64.rsi),
  (.gpr Reg64.r9), (.gpr Reg64.r12), (.gpr Reg64.rbx), (.slot 2 .w64), (.slot 1 .w64),
  (.slot 0 .w64), (.slot 3 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_probe_delta_ticks : x64Isa.Hints := _decH #[
  "84011120302010401200110010114501000262300022000Xe60G080eW00z//F00010"]
@[expose] def ext_kissat_probe_delta_ticks : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_probe : x64Isa.Hints :=
  let h := _decH #[
  "e9762201020201014201024167106005020118200100012019102A1B010801011410010110010802011B19",
  "104910301B1910301B19103B100100012019102A1C0D1B010102080002020410010110010802011B191049",
  "10301B1910301B1910301B1910270105050421020408120402020004301910300A0A10080D2B19102E0700",
  "0B0F0820020460050201081B0F081910401100013019203F1B0A0801012420110130110802012B08201B19",
  "203920492050010D01010D0D1B1920401100013019203A2C1D0103031B0101010800020204201101301108",
  "02012B08201B192039204920501B1920310205050422030408230403030004401920401F0F1001020D0D0D",
  "2B19102539292920XK00110010034GB65H03000164GB6JIVJ5HQK1F6010074GB65HX5FQKJIVJ197010084G",
  "X67B6JIVJ5HX5FQK2218020284GB65HX5FXL9QKJIVJ08000084GB6VJJI5HX5FXL9QK08000084GB65HX5FXL",
  "9QKJIVJ08000684GB65HX5FXL9QKJIVJ08000084GB65HX5FXL9QKJIVJ08000284GB65HX5FXL9QKJIVJ0800",
  "0184GB65HX5FXL9QKJIVJ08000484GB65HX5FXL9QKJIVJ08000384GB65HX5FXL9QKJIVJ08000484GB65HX5",
  "FXL9QKJIVJ08000084GB6JIVJ5HX5FXL9QK08000084GB65HX5FXL9QKJIVJ08000684GB65HX5FXL9QKJIVJ0",
  "8000084GB65HX5FXL9QKJIVJ08000384GB65HX5FXL9QKJIVJ08000184GB65HX5FXL9QKJIVJ08000484GB65",
  "HX5FXL9QKJIVJ08000384GB65HX5FXL9QKJIVJ08000384GB65HX5FXL9QKJIVJ08000394GB65HX5FXL9JIQK",
  "VJcF71190100A4GB6cF7cI55HX5FXL9QKJIVJ212A020384G5HX5FXL9B6JIVJQK08000684GB65HX5FXL9JIV",
  "JQK08000194GB65HX5FXL9JIVJQKdEA09000384GB65HJIVJQKX5FXL91280100A4G5HX5FXL9dT7dSEB6JIVJ",
  "QK212A020844GB65H691F4010044GB6695H04000044GB65H6904000664GB65H69fFFfIA06000064GB65H69",
  "fFFfIA06000264GB65H69fFFfIA06000164GB65H69fFFfIA0600085h7F4GB65H6905000344GB65H691F401",
  "0054GB6h7F695H0500005h7F4GB65H6905000674GB65H69h7FiGCiOJ07000074GB65H69h7FiGCiOJ070003",
  "74GB65H69h7FiGCiOJ07000174GB65H69h7FiGCiOJ07000844GB65H6904000454GB65H69kS1125010064GB",
  "65HkS1kV5692236020944GB65H6904000154GB65H69m0F05000324GB60200070432102002034I2314B4304",
  "335iJ2243f32304722608XC51Y851aR51ZK54YP51Z751bK51ZC54XYjXXWafeWWYecepeiWWYWWWoawWcYawY",
  "awafqWiWeaZaecWWWXgoawZWXWvYjWWZafqYawafqWiWaYXoaZZWWoawZWXWvYgWWWlWiWWafeWWeXafeeWWWW",
  "WWnbWYeomXafeWoaqafeWWXWWmWWWenbXWWXWnbWYeomXafeafeWWWmWemWYaqaWWaadmpzy+XnE0XWfaWfWWW",
  "WWemmWWWWWWWWWWWWWWWWWWWWWWWWWeWeYWWWaWeWWWWWWWWWWWWWWWWWWWWWWWWeWeYWWWYWmWWWeWWWWWWWW",
  "WWWWWWXaWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWeWWWWWWWWWWWWWWWWWWWWWWWWWWWWXWWmWWWWWWWW00m",
  "WWWWYWmWaWeWaWmWoWameWXWaeWXWWXWWYWemqWWaWWeefXWWWXWaWaXWWmYWaWYWWXWWYWemqWWYWWaaXaWXW",
  "aWaXWWmXaeWYWaqWYWmWmYWYWmXaWoXWWeYaWaXYWYWnWXWWYWmWYWXYYeeWWeYWaYeWeYaWaXYWYWWYWmWXWW",
  "nWoWXWeWmeeWXWWWWWW00mWWWWWWWWWWWWWWWWWWWWXWWWWWYWWWWWWWWWWWWWWWgWWWWWWWWWWWWWWmWWWWWe",
  "WWWWWWWWWWWWWXXWWWWWWWWWWWWWWWWXWWWWWWWWWWWWWWWWWWWWWWWeWWWWmWWWWWWWWWWWWWWWWWWWWWWWWW",
  "aWWWWaWWWWWWWWWmmWWWWqW00l+/////x+//t/l/t+/+wls/l/z/tl/z//z//x/k+ty/t//lljz///z/t/tz/+",
  "/x/t/x//z//x/k+t+lx//ttzt/z/t/tz/+/yta/w/ot/x+z+/x/x+/zq+xz//lxt/tzx/x+z/z//x+/dx/zxxl",
  "l//lx/txl/lxt/tzx/x//x+/pz/+z+x/z/l+/lclz//////V0004623789A"]
  { h with crossData := CrossOracleS32.cd_kissat_probe }
@[expose] def ext_kissat_probe : List (SigEntry × Nat) :=
  [(("kissat_probe_delta_ticks", [i64, .bool], [i64]), 16),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_enter_dense_mode_extended", [i64, .bool], [.bool]), 1096),
   (("kissat_congruence", [i64, i64], [i64]), 1048),
   (("kissat_forward_dense_roundtrip", [i64], []), 392),
   (("kissat_resume_sparse_nosort", [i64], [i64]), 1032),
   (("kissat_substitute", [i64], [i64]), 1128),
   (("kissat_binary_clauses_backbone", [i64, i64], [i64]), 1096),
   (("kissat_vivify", [i64], [i64]), 1176),
   (("kissat_sweep", [i64, i64, i64], [i64]), 920),
   (("kissat_transitive_reduction", [i64, i64], [i64]), 1096),
   (("kissat_has_factor_candidates", [i64], [.bool]), 0),
   (("kissat_factor", [i64, i64], [i64]), 904),
   (("kissat_classify", [i64], []), 0),
   (("kissat_nlogpown", [i64, i64], [i64]), 80),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("f64u_to_u64", [i64], [i64]), 0),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 48)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_probe_delta_ticks, hint_kissat_probe]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_enter_dense_mode_extended", [i64, .bool], [.bool]), 1096),
   (("kissat_congruence", [i64, i64], [i64]), 1048),
   (("kissat_forward_dense_roundtrip", [i64], []), 392),
   (("kissat_resume_sparse_nosort", [i64], [i64]), 1032),
   (("kissat_substitute", [i64], [i64]), 1128),
   (("kissat_binary_clauses_backbone", [i64, i64], [i64]), 1096),
   (("kissat_vivify", [i64], [i64]), 1176),
   (("kissat_sweep", [i64, i64, i64], [i64]), 920),
   (("kissat_transitive_reduction", [i64, i64], [i64]), 1096),
   (("kissat_has_factor_candidates", [i64], [.bool]), 0),
   (("kissat_factor", [i64, i64], [i64]), 904),
   (("kissat_classify", [i64], []), 0),
   (("kissat_nlogpown", [i64, i64], [i64]), 80),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("f64u_to_u64", [i64], [i64]), 0),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 48)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Probe
