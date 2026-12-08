module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS72

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Probe

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbx, Reg64.rdi, Reg64.rsi, Reg64.r12, Reg64.rax, Reg64.rcx, Reg64.rdx, Reg64.r14,
  Reg64.r15, Reg64.rbp, Reg64.r13]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag CondCode.nz), (.gpr Reg64.rax), (.gpr Reg64.rcx), (.gpr Reg64.rdx),
  (.flag CondCode.nc), (.gpr Reg64.rbx), (.flag CondCode.c), (.flag CondCode.z),
  (.gpr Reg64.rbp), (.gpr Reg64.r14), (.gpr Reg64.r8), (.gpr Reg64.rdi), (.gpr Reg64.r12),
  (.gpr Reg64.r13), (.gpr Reg64.rsi), (.gpr Reg64.r9), (.gpr Reg64.r15), (.slot 2 .w64),
  (.slot 1 .w64), (.slot 3 .w64), (.slot 0 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_probe_delta_ticks : x64Isa.Hints := _decH #[
  "840111203020204022001200101145010001020010Xe60G080eW00z//F00001000"]
@[expose] def ext_kissat_probe_delta_ticks : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_probe : x64Isa.Hints :=
  let h := _decH #[
  "eK402031061758210901010909520102216A10600B0C01162001000120130D170106010114100101100106",
  "02011713231717171001000120130D110E170101020600020204100101100106020117132317171702010A",
  "0A04210B04061B040B0B00040112021B0B0B021B0B1101010B06201310030D0D030103060E2713030F0007",
  "0G06200B04600A0B0106170G0613131313131320110001301319170G060101242011013011060201270611",
  "27131323110E01010E0E172011000130131G2D1E0103031701010106000202042011013011060201270601",
  "27131323271311020B0B042203040623040303000411120213030302130311010103063013201309090301",
  "03010E0E060E2713132727202017130B3C2C23XH00110010000000003455E5H0300002455H020004345O85",
  "H030001645O8X09XBIX8J5H1G60100745O8XHGX8J5HX09XBI1C70100845XIAO8X09XBIXHGX8J5H2C180202",
  "845O8XHGY1CX8J5HX09XBI080000845O8X09XBIXHGY1CX8J5H080000845O8XHGY1CX8J5HX09XBI08000584",
  "5O8XHGY1CX8J5HX09XBI080000845O8XHGY1CX8J5HX09XBI080002845O8XHGY1CX8J5HX09XBI080001845O",
  "8XHGY1CX8J5HX09XBI080005845O8XHGY1CX8J5HX09XBI080000845O8X09XBIXHGY1CX8J5H080000845O8X",
  "HGY1CX8J5HX09XBI080005845O8XHGY1CX8J5HX09XBI080000845O8XHGY1CX8J5HX09XBI080003845O8XHG",
  "Y1CX8J5HX09XBI080001845O8XHGY1CX8J5HX09XBI080005945O8XHGY1C5HX09XBIX8JaR21190100A45O8a",
  "R2aUAXHGY1CX8J5HX09XBI21BA0203845XHGY1CO85HX09XBIX8J080005845O8XHGY1C5HX09XBIX8J080002",
  "845O85HX09XBIX8JXHGY1C1B80100A45XHGY1CcKFcJ3O85HX09XBIX8J21BA0207445O8JC5H1940100445O8",
  "JC5H040000445O8JC5H040005645O8JC5He79eAG060000645O8JC5He79eAG060002645O8JC5He79eAG0600",
  "01645O8JC5He79eAG060005445O8JC5H1940100545O8fG9JC5H0500005fG945O8JC5H050005745O8JC5HfG",
  "9gADgIK070000745O8JC5HfG9gADgIK070003745O8JC5HfG9gADgIK070001745O8JC5HfG9gADgIK0700044",
  "45O8JC5H040002545O8JC5HhU11250100645O8hU1i1BJC5H22360208445O85HJC040002345O85H03000234",
  "5O85H030003245O80200080200122322K2034T4314335a62304a72243d8230472260FX2393L51Y051YT51T",
  "3G54YO51ZF51X33XA3XA51XF3H54XN3YYYWaWZcccaaWWWmieiWamomWeWWYaWYXXWeWeaZaecWWWXgnXmWmiW",
  "XWmmbWYXWvYXnmWemuWecaaaaaaWWW+WuWWaWWWYaaWamoWWWWWWWYXWWWaWYWWWXXXWWXWWaYWWWeWaeWWmmW",
  "Wmm+YlslmihmWXvJ0mWWmmWWWWWWWWWeWWWamXaWWWnWWWWWWWWWWWWWWWWWWaWaXWWWWWWWWWWWWWWWWWWYWY",
  "WmWWWWWWaXWWWWmWWWWWWWWWWWWWWamWWWWWWWWWWWWWWWWWWeWWWWWWWWWWWWWWWWaWYWWWWWWWWWWWWW00ea",
  "eeeWWeWWWmWmaWWWYeWoXWWeWWWYWqWWaWWeefXWWWYWYWnWWWWXWbWWXWWYYWoWXWXWeWWWWWWYemWaWfeWeW",
  "WaWeaWWWamYeaaoWWYWWeWaefXWWYWaYfaWWaWWmWemfWXWYXXWWaWWWWWWWmaY40XmcWWYWWWWWWWWWWWWXWW",
  "WWWcWWWWWWWWWWbWWWWWWWeWWWWWaWWWWWWWWWWWWWWWYYWWWWWWWWWWWXmcWWaWWWWWWWWXWWWWcWWWWWWWWW",
  "WWWWYWWWWYWWWWWWWYYWWWWbWWWWWW00Z/////ltlll//k//+/+/p///xf+xz//l///x+ty/t//lljz///x/x+",
  "z////z/r/dz//xx+x/z/z/l//////vkf/r/bl/k//t/lp///spxltsx//xy/l/tljz//x/txjt//tv+//k/j/z",
  "/xzyv/t//////+/txN0004603789A00"]
  { h with crossData := CrossOracleS72.cd_x64_kissat_probe }
@[expose] def ext_kissat_probe : List (SigEntry × Nat) :=
  [(("kissat_flush_trail", [i64], [i64]), 1096),
   (("kissat_probe_delta_ticks", [i64, .bool], [i64]), 16),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]), 1192),
   (("kissat_set_watermark", [i64, i64, i64], []), 32),
   (("kissat_congruence", [i64, i64], [i64]), 1192),
   (("kissat_resume_sparse_nosort", [i64], [i64]), 1112),
   (("kissat_substitute", [i64], [i64]), 1352),
   (("kissat_binary_clauses_backbone", [i64, i64], [i64]), 1192),
   (("kissat_vivify", [i64], [i64]), 1224),
   (("kissat_sweep", [i64, i64, i64], [i64]), 1064),
   (("kissat_transitive_reduction", [i64, i64], [i64]), 1176),
   (("kissat_factor", [i64, i64], [i64]), 888),
   (("kissat_classify", [i64], []), 0),
   (("kissat_nlogpown", [i64, i64], [i64]), 128),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_to_u64", [i64], [i64]), 0),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 112)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_probe_delta_ticks, hint_kissat_probe]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_flush_trail", [i64], [i64]), 1096),
   (("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]), 1192),
   (("kissat_set_watermark", [i64, i64, i64], []), 32),
   (("kissat_congruence", [i64, i64], [i64]), 1192),
   (("kissat_resume_sparse_nosort", [i64], [i64]), 1112),
   (("kissat_substitute", [i64], [i64]), 1352),
   (("kissat_binary_clauses_backbone", [i64, i64], [i64]), 1192),
   (("kissat_vivify", [i64], [i64]), 1224),
   (("kissat_sweep", [i64, i64, i64], [i64]), 1064),
   (("kissat_transitive_reduction", [i64, i64], [i64]), 1176),
   (("kissat_factor", [i64, i64], [i64]), 888),
   (("kissat_classify", [i64], []), 0),
   (("kissat_nlogpown", [i64, i64], [i64]), 128),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_to_u64", [i64], [i64]), 0),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 112)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Probe
