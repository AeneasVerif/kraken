module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS70

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Probe

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64 Kraken.X64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rdi, Reg64.rbx, Reg64.rsi, Reg64.r12, Reg64.rax, Reg64.rcx, Reg64.rdx, Reg64.r14,
  Reg64.r15, Reg64.rbp, Reg64.r13]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag CondCode.nz), (.gpr Reg64.rax), (.gpr Reg64.rcx), (.gpr Reg64.rdx),
  (.flag CondCode.nc), (.gpr Reg64.rdi), (.gpr Reg64.rbp), (.flag CondCode.c),
  (.flag CondCode.z), (.gpr Reg64.r14), (.gpr Reg64.r8), (.gpr Reg64.r12), (.gpr Reg64.r13),
  (.gpr Reg64.rsi), (.gpr Reg64.r9), (.gpr Reg64.r15), (.gpr Reg64.rbx), (.slot 2 .w64),
  (.slot 1 .w64), (.slot 3 .w64), (.slot 0 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_probe_delta_ticks : x64Isa.Hints := _decH #[
  "84011120302010401200110010114501000262300022000Xe601080eW00z//F0001000"]
@[expose] def ext_kissat_probe_delta_ticks : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_probe : x64Isa.Hints :=
  let h := _decH #[
  "eK362020310718610901010909520102216A1060050B01172001000120130C180107010114100101100107",
  "02011813231818181001000120130C110D180101020700020204100101100107020118132318181802010A",
  "0A04210504071504050500040112021505050215051101010507201310030C0C030103070D2813030E0008",
  "0F07200504600A050107180F0713131313131320110001301319180F070101242011013011070201280711",
  "28131323110D01010D0D182011000130131F2C1D0103031801010107000202042011013011070201280701",
  "28131323281311020505042203040723040303000411120213030302130311010103073013201309090301",
  "03010D0D070D281313282820201813053B2B23XH001100100000000044G765D5H0400003764G5H03000434",
  "G765H03000164G76X09XBIX8J5H1F6010074G76XHFX8J5HX09XBI1B7010084GXIA76X09XBIXHFX8J5H2B18",
  "020284G76XHFY1BX8J5HX09XBI08000084G76X09XBIXHFY1BX8J5H08000084G76XHFY1BX8J5HX09XBI0800",
  "0584G76XHFY1BX8J5HX09XBI08000084G76XHFY1BX8J5HX09XBI08000284G76XHFY1BX8J5HX09XBI080001",
  "84G76XHFY1BX8J5HX09XBI08000584G76XHFY1BX8J5HX09XBI08000084G76X09XBIXHFY1BX8J5H08000084",
  "G76XHFY1BX8J5HX09XBI08000584G76XHFY1BX8J5HX09XBI08000084G76XHFY1BX8J5HX09XBI08000384G7",
  "6XHFY1BX8J5HX09XBI08000184G76XHFY1BX8J5HX09XBI08000594G76XHFY1B5HX09XBIX8JaR21190100A4",
  "G76aR2aUAXHFY1BX8J5HX09XBI215A020384GXHFY1B765HX09XBIX8J08000584G76XHFY1B5HX09XBIX8J08",
  "000284G765HX09XBIX8JXHFY1B1580100A4GXHFY1BcKEcJ3765HX09XBIX8J215A020744G76LB5H19401004",
  "4G76LB5H04000044G76LB5H04000564G76LB5He79eAF06000064G76LB5He79eAF06000264G76LB5He79eAF",
  "06000164G76LB5He79eAF06000544G76LB5H194010054G76fG9LB5H0500005fG94G76LB5H05000574G76LB",
  "5HfG9gACgIK07000074G76LB5HfG9gACgIK07000374G76LB5HfG9gACgIK07000174G76LB5HfG9gACgIK070",
  "00444G76LB5H04000254G76LB5HhU1125010064G76hU1i15LB5H2236020844G765HLB04000234G765H0300",
  "0234G765H03000324G760200080201052322L2034Q4314335a62304a72243d8230472260FX3393L51Y051Y",
  "T51T3G54YO51ZF51X33XA3XA51XF3H54XN3aaaWeWciiieeWWXWumuWfXbWWmWWaeWaYYWmWmecemiWWWYrYZW",
  "XWuWYXXWgWaYXoaZZWWnXmWmieeeeeeWWXyXmWWeWWWaeeWfXaWWWWWWWaYWWWeWaWWWYYYWWYWWeaWWWmWemW",
  "XXWWXXXya/i/WvuWWkiP0XWWXXWWWWWWWWWWmWWWfWYeWWXYWWWWWWWWWWWWWWWWWWeWeWWWWWWWWWWWWWWWWW",
  "WWaWaWWWWWWWWeYWWWXWWWWWWWWWWWWWWWfWWWWWWWWWWWWWWWWWWWmWWWWWWWWWWWWWWWWeWaWWWWWWWWWeWW",
  "W00memmmWWmWWXWXWeWWWamXaYWWmWWWaXeWWeWWmmoYWWWaWaXYWWWWYWgWWYWWaaXaWYWYWmWWWWWWanWWeW",
  "omWmWWeWmeWWWfWamefaWWaWWmWemoYWWaWeaoeWWeWXWWnWoWYWaYYWWeWWWWWWaXWn00ZWiWWaWWWWWWWWWW",
  "WWYWWWWWiWWWWWWWWWWgWWWWWWWmWWWWWeWWWWWWWWWWWWWWWaaWWWWWWWWWWWZWiWWeWWWWWWWWYWWWWiWWWW",
  "WWWWWWWWWaWWWWaWWWWWWWaaWWWWgWWWWWW00d////+/k++//+z//z/z/d///spztx/+////tzlv/l/+++xx//",
  "/t/tzx////x/h+lx//ttzt/x/x+///////oyp/h+g/+z//l+/d///jds/ljt//tv+//k+xx//t/lsxl//lpz/+",
  "z+x/x/txvp/l//////tz+zV0004613789A00"]
  { h with crossData := CrossOracleS70.cd_x64_kissat_probe }
@[expose] def ext_kissat_probe : List (SigEntry × Nat) :=
  [(("kissat_flush_trail", [i64], [i64]), 1080),
   (("kissat_probe_delta_ticks", [i64, .bool], [i64]), 16),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]), 1176),
   (("kissat_set_watermark", [i64, i64, i64], []), 32),
   (("kissat_congruence", [i64, i64], [i64]), 1176),
   (("kissat_resume_sparse_nosort", [i64], [i64]), 1096),
   (("kissat_substitute", [i64], [i64]), 1336),
   (("kissat_binary_clauses_backbone", [i64, i64], [i64]), 1176),
   (("kissat_vivify", [i64], [i64]), 1208),
   (("kissat_sweep", [i64, i64, i64], [i64]), 1096),
   (("kissat_transitive_reduction", [i64, i64], [i64]), 1160),
   (("kissat_factor", [i64, i64], [i64]), 888),
   (("kissat_classify", [i64], []), 0),
   (("kissat_nlogpown", [i64, i64], [i64]), 128),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_to_u64", [i64], [i64]), 0),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 112)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_probe_delta_ticks, hint_kissat_probe]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_flush_trail", [i64], [i64]), 1080),
   (("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]), 1176),
   (("kissat_set_watermark", [i64, i64, i64], []), 32),
   (("kissat_congruence", [i64, i64], [i64]), 1176),
   (("kissat_resume_sparse_nosort", [i64], [i64]), 1096),
   (("kissat_substitute", [i64], [i64]), 1336),
   (("kissat_binary_clauses_backbone", [i64, i64], [i64]), 1176),
   (("kissat_vivify", [i64], [i64]), 1208),
   (("kissat_sweep", [i64, i64, i64], [i64]), 1096),
   (("kissat_transitive_reduction", [i64, i64], [i64]), 1160),
   (("kissat_factor", [i64, i64], [i64]), 888),
   (("kissat_classify", [i64], []), 0),
   (("kissat_nlogpown", [i64, i64], [i64]), 128),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_to_u64", [i64], [i64]), 0),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 112)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Probe
