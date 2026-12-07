module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS79

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Probe

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rdi, Reg64.rbx, Reg64.rsi, Reg64.r12, Reg64.rax, Reg64.rcx, Reg64.rdx, Reg64.r14,
  Reg64.r15, Reg64.rbp, Reg64.r13]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag CondCode.nz), (.gpr Reg64.rax), (.gpr Reg64.rcx), (.gpr Reg64.rdx),
  (.flag CondCode.nc), (.gpr Reg64.rdi), (.flag CondCode.c), (.flag CondCode.z),
  (.gpr Reg64.rbp), (.gpr Reg64.r14), (.gpr Reg64.r8), (.gpr Reg64.r12), (.gpr Reg64.r13),
  (.gpr Reg64.rsi), (.gpr Reg64.r9), (.gpr Reg64.r15), (.gpr Reg64.rbx), (.slot 2 .w64),
  (.slot 1 .w64), (.slot 3 .w64), (.slot 0 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_probe_delta_ticks : x64Isa.Hints := _decH #[
  "84011120302020402200120010114501000262300022000Xe60G080eW00z//F0001000"]
@[expose] def ext_kissat_probe_delta_ticks : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_probe : x64Isa.Hints :=
  let h := _decH #[
  "fV402031062020203106170010A8210901010909520102216A1060050B011620010001201B102C17010601",
  "01141001011001060201171B104B1037171710010001201B102C110D170101020600020204100101100106",
  "0201171B104B1037171702010A0A04210504061504050500040112021505050215051101010506201B1030",
  "010C0C01020110060D271B10230E00070F06200504600A050106170F061B103B103B103B103B103B104011",
  "0001301B2039170F060101242011013011060201270611271B203B204B20310D01010D0D1720110001301B",
  "203F2C1D0103031701010106000202042011013011060201270601271B203B204B20471B20310205050422",
  "0304062304030300041112021303030213031101010306301B2040110909010F0F10010D0D060D271B103B",
  "2047272020201031061700106B20253B2B2B20XP0011001000000000000000034G5D5H03000024G5H02000",
  "424G5H02000224G5H02000434G5HXE803000164GXE8XM9Y1IXUJ5H1F6010074GXE8Y7FXUJ5HXM9Y1I1B701",
  "0084GY8AXE8XM9Y1IY7FXUJ5H2B18020284GXE8Y7FYNBXUJ5HXM9Y1I08000084GXE8XM9Y1IY7FYNBXUJ5H0",
  "8000084GXE8Y7FYNBXUJ5HXM9Y1I08000684GXE8Y7FYNBXUJ5HXM9Y1I08000084GXE8Y7FYNBXUJ5HXM9Y1I",
  "08000284GXE8Y7FYNBXUJ5HXM9Y1I08000184GXE8Y7FYNBXUJ5HXM9Y1I08000784GXE8Y7FYNBXUJ5HXM9Y1",
  "I08000084GXE8XM9Y1IY7FYNBXUJ5H08000084GXE8Y7FYNBXUJ5HXM9Y1I08000684GXE8Y7FYNBXUJ5HXM9Y",
  "1I08000084GXE8Y7FYNBXUJ5HXM9Y1I08000384GXE8Y7FYNBXUJ5HXM9Y1I08000184GXE8Y7FYNBXUJ5HXM9",
  "Y1I08000794GXE8Y7FYNB5HXM9XUJY1Ic921190100A4GXE8c92cCAY7FYNBXUJ5HXM9Y1I215A020384GY7FY",
  "NB5HXE8XM9Y1IXUJ08000684GXE8Y7FYNB5HXM9Y1IXUJ080001A4GXE8Y7FYNB5HXM9Y1IXUJdQCdT10A0003",
  "84G5HXE8XM9Y1IXUJY7FYNB1580100A4GY7FYNBeCEeB35HXE8XM9Y1IXUJ215A020D44GXE85HX9B19401004",
  "4GXE8X9B5H04000044GXE85HX9B04000664GXE85HX9BgS9gVF06000064GXE85HX9BgS9gVF06000264GXE85",
  "HX9BgS9gVF06000164GXE85HX9BgS9gVF06000844GXE85HX9B194010054GXE8iK9X9B5H0500005iK94GXE8",
  "5HX9B05000674GXE85HX9BiK9jJCjRK07000074GXE85HX9BiK9jJCjRK07000374GXE85HX9BiK9jJCjRK070",
  "00174GXE85HX9BiK9jJCjRK07000744GXE85HX9B04000354GXE8X9B5HlR1125010064GXE8lR1lU55HX9B22",
  "36020944GXE85HX9B04000164GXE85HnI9X9BnLF06000434GXE85H03000234G5HXE803000224GXE8020000",
  "34G5HXE803000234GXE85H03000524GXE80200090201022322XV2034T4314335b62304aV230452243gD230",
  "4722608ZD51Y851ZL51XU54ZE51b851aT51Z554afqaaWncmrgWeWkecXpZZafqeomWWaXWvYjXmWoYgWXWWWf",
  "YjWXYjXYjYawWmWmecemiWWWYrafqcWYXmWepeepencmbWYXWvYXnmWfYjXmWminbYaqeonYgafenbWWWdmcWW",
  "YaqWWaWXafeeWfXaWWWWWWWeomnbWWWaWYWWWXYaqaWWaWXYgYaqWWWmWemWYaqaWWaadmpzpyZYyYreXWXvmi",
  "uXvJ0YWWmWWeeWWWWWWWWWWWWWWWXWWWWoWamWWWWaeWWWWWWWWWWWWWWWWWWWWWWWWWmWmaWWWWWWWWWWWWWW",
  "WWWWWWWWWWWaWaXWWWWWWWWWWWWWWWWXWeWWWaWWWWWWWWWWWWWWWWWWWfWWWWWWWWWWWWWWWWWWWWWWWXWWWW",
  "WWWWWWWWWWWWWWWWWXWWmWWWWWWWWWWWWWWeWXWWWW00YWWWWWeWWWWonWmeYaaaWYWWaXWWeWXWWmYWmWWWfW",
  "YeaWWmYWWmWWmWXWaXeWWeWWmmoYWWWYWeWeYaWWaWWaWWeXWbWWXWWYYWoWWmYWYWmWeWXWWaWWmWYWWeWoaW",
  "XWYgWXWeWeWYWYWmeWWWfWamefaWaWWeYWWeWaefXWWXWeWmfamWmWXWeWXWWnWoWXWeWmeeWXWWWWWWWWWWYg",
  "aYWnWaY40cWuWWeWWWWWWWWWWWWWWWWWWWYWWWWWiWWWWWWWWWWWWqWWWWWWWWWWWWeWWWWWaWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWWmmWWWWWWWWWWWWWWWZWiWWeWWWWWWWWWWWXWWWWcWWWWWWWWWWWWWWWWWWaWWWWaWWWWWWWW",
  "WmmWWWXeWWWWWWWWWWWWWW00d/x/////l///+uz+/lxttt/x//tzx/l/z/+/x+l///jdxlt/+/x/+//+//z/tz",
  "lv/l/+++xx///x/l/lxt//t//t//lz/r/dz//xx+x/+/x/x+//l/z//t/+//x//l+holzlvh/z/k/l/x/x+/d/",
  "//jds/ljt/t//lxy/l/tljz//z/l+/js/+//z/lpz/+z+x/z/l+/lclz//////////xZtx+z/txN0004613789",
  "A00"]
  { h with crossData := CrossOracleS79.cd_x64_kissat_probe }
@[expose] def ext_kissat_probe : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 232),
   (("kissat_search_propagate", [i64], [i64]), 1048),
   (("kissat_probe_delta_ticks", [i64, .bool], [i64]), 16),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]), 1144),
   (("kissat_congruence", [i64, i64], [i64]), 1208),
   (("kissat_resume_sparse_nosort", [i64], [i64]), 1064),
   (("kissat_substitute", [i64], [i64]), 1304),
   (("kissat_binary_clauses_backbone", [i64, i64], [i64]), 1144),
   (("kissat_vivify", [i64], [i64]), 1224),
   (("kissat_sweep", [i64, i64, i64], [i64]), 1048),
   (("kissat_transitive_reduction", [i64, i64], [i64]), 1128),
   (("kissat_factor", [i64, i64], [i64]), 856),
   (("kissat_classify", [i64], []), 0),
   (("kissat_nlogpown", [i64, i64], [i64]), 80),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("f64u_to_u64", [i64], [i64]), 0),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 64)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_probe_delta_ticks, hint_kissat_probe]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_backtrack", [i64, i64], []), 232),
   (("kissat_search_propagate", [i64], [i64]), 1048),
   (("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]), 1144),
   (("kissat_congruence", [i64, i64], [i64]), 1208),
   (("kissat_resume_sparse_nosort", [i64], [i64]), 1064),
   (("kissat_substitute", [i64], [i64]), 1304),
   (("kissat_binary_clauses_backbone", [i64, i64], [i64]), 1144),
   (("kissat_vivify", [i64], [i64]), 1224),
   (("kissat_sweep", [i64, i64, i64], [i64]), 1048),
   (("kissat_transitive_reduction", [i64, i64], [i64]), 1128),
   (("kissat_factor", [i64, i64], [i64]), 856),
   (("kissat_classify", [i64], []), 0),
   (("kissat_nlogpown", [i64, i64], [i64]), 80),
   (("f64u_mul", [i64, i64], [i64]), 32),
   (("f64u_to_u64", [i64], [i64]), 0),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 64)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Probe
