module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS73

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
  (.flag CondCode.nc), (.gpr Reg64.rbx), (.gpr Reg64.rbp), (.flag CondCode.c),
  (.flag CondCode.z), (.gpr Reg64.r14), (.gpr Reg64.r8), (.gpr Reg64.rdi), (.gpr Reg64.r12),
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
  "eK362020310718610901010909520102216A10600B0C01172001000120130D180107010114100101100107",
  "02011813231818181001000120130D110E180101020700020204100101100107020118132318181802010A",
  "0A04210B04071B040B0B00040112021B0B0B021B0B1101010B07201310030D0D030103070E2813030F0008",
  "0G07200B04600A0B0107180G0713131313131320110001301319180G070101242011013011070201280711",
  "28131323110E01010E0E182011000130131G2D1E0103031801010107000202042011013011070201280701",
  "28131323281311020B0B042203040723040303000411120213030302130311010103073013201309090301",
  "03010E0E070E2813132828202018130B3C2C23XH0011001000000000445765E5H040000376455H03000434",
  "5765H03000164576X09XBIX8J5H1G6010074576XHGX8J5HX09XBI1C70100845XIA76X09XBIXHGX8J5H2C18",
  "020284576XHGY1CX8J5HX09XBI08000084576X09XBIXHGY1CX8J5H08000084576XHGY1CX8J5HX09XBI0800",
  "0584576XHGY1CX8J5HX09XBI08000084576XHGY1CX8J5HX09XBI08000284576XHGY1CX8J5HX09XBI080001",
  "84576XHGY1CX8J5HX09XBI08000584576XHGY1CX8J5HX09XBI08000084576X09XBIXHGY1CX8J5H08000084",
  "576XHGY1CX8J5HX09XBI08000584576XHGY1CX8J5HX09XBI08000084576XHGY1CX8J5HX09XBI0800038457",
  "6XHGY1CX8J5HX09XBI08000184576XHGY1CX8J5HX09XBI08000594576XHGY1C5HX09XBIX8JaR21190100A4",
  "576aR2aUAXHGY1CX8J5HX09XBI21BA0203845XHGY1C765HX09XBIX8J08000584576XHGY1C5HX09XBIX8J08",
  "0002845765HX09XBIX8JXHGY1C1B80100A45XHGY1CcKFcJ3765HX09XBIX8J21BA020744576LC5H19401004",
  "4576LC5H04000044576LC5H04000564576LC5He79eAG06000064576LC5He79eAG06000264576LC5He79eAG",
  "06000164576LC5He79eAG06000544576LC5H194010054576fG9LC5H0500005fG94576LC5H05000574576LC",
  "5HfG9gADgIK07000074576LC5HfG9gADgIK07000374576LC5HfG9gADgIK07000174576LC5HfG9gADgIK070",
  "00444576LC5H04000254576LC5HhU1125010064576hU1i1BLC5H22360208445765HLC040002345765H0300",
  "02345765H030003245760200080200152322L2034Q4314335a62304a72243d8230472260FX3393L51Y051Y",
  "T51T3G54YO51ZF51X33XA3XA51XF3H54XN3aaaWeWciiieeWWXWumuWfXbWWmWWaeWaYYWmWmecemiWWWYrYZW",
  "XWuWYXXWgWaYXoaZZWWnXmWmieeeeeeWWXyXmWWeWWWaeeWfXaWWWWWWWaYWWWeWaWWWYYYWWYWWeaWWWmWemW",
  "XXWWXXXya/i/WvuWWkiP0XWWXXWWWWWWWWWWmWWWfWYeWWXYWWWWWWWWWWWWWWWWWWeWeYWWWWWWWWWWWWWWWW",
  "WWaWaXWWWWWWWeYWWWXWWWWWWWWWWWWWWWfWWWWWWWWWWWWWWWWWWWmWWWWWWWWWWWWWWWWeWaWWWWWWWWWeWW",
  "W00memmmWWmWWXWXWeWWWamXaYWWmWWWaXeWWeWWmmoYWWWaWaXYWWWWYWgWWYWWaaXaWYWYWmWWWWWWanWWeW",
  "omWmWWeWmeWWWfWamefaWWaWWmWemoYWWaWeaoeWWeWXWWnWoWYWaYYWWeWWWWWWaXWn00ZWiWWaWWWWWWWWWW",
  "WWYWWWWWiWWWWWWWWWWgWWWWWWWmWWWWWeWWWWWWWWWWWWWWWaaWWWWWWWWWWWZWiWWeWWWWWWWWYWWWWiWWWW",
  "WWWWWWWWWaWWWWaWWWWWWWaaWWWWgWWWWWW00d////+/k++//+z//z/z/d///spztx/+////tzlv/l/+++xx//",
  "/t/tzx////x/h+lx//ttzt/x/x+///////oyp/h+g/+z//l+/d///jds/ljt//tv+//k+xx//t/lsxl//lpz/+",
  "z+x/x/txvp/l//////tz+zV0004603789A00"]
  { h with crossData := CrossOracleS73.cd_x64_kissat_probe }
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
