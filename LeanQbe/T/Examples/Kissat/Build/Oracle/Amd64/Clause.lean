module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS02

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Clause

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r12, Reg64.rsi, Reg64.r15, Reg64.rdi, Reg64.rcx, Reg64.rbx, Reg64.r14, Reg64.rbp,
  Reg64.rdx, Reg64.r9, Reg64.rax, Reg64.r8]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rbx), (.flag CondCode.z), (.flag CondCode.c), (.gpr Reg64.r12), (.gpr Reg64.rax),
  (.gpr Reg64.rsi), (.gpr Reg64.rbp), (.flag CondCode.nc), (.gpr Reg64.rdx), (.gpr Reg64.r8),
  (.gpr Reg64.r9), (.gpr Reg64.r14), (.gpr Reg64.rcx), (.gpr Reg64.rdi), (.gpr Reg64.r15),
  (.flag CondCode.g), (.flag CondCode.l), (.flag CondCode.nz), (.slot 1 .w64), (.slot 3 .w64),
  (.slot 4 .w64), (.slot 5 .w64), (.slot 6 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_new_clause : x64Isa.Hints :=
  let h := _decH #[
  "ZD5001020304151605020414070825087129090718450A550A550A5508050702184508020518080B250808",
  "14041C0C071C1538083A0A020D220D15020807A809070238020DA51B250B0251180808050303151D0D1404",
  "07191C340435050108220A1C020407A408070234020A3505F001400100000000244E907C5316481025X364",
  "E53907C0540006X364E907C53X89186G1106X364E907C53X89186G1195X364EZ5CYV4ZND0500007X364EZ5",
  "CYV4ZNDZHAZP518701007X364EZ5CYV4ZNDZHAZP518701051X360100014X36534E901B42114000000344Eb",
  "Q9bKDcCA04000064EbQ9bKDcCAc65cEC146010064EbQ9bKDcCAc65cEC146010304001023Z62304Z422402b",
  "Q6a76yWZmXmWgrguWeuddgYWWYWcyWudYfbuWuWbgriWaiZprXWXWmXyWW/ZylnyWudkcaXe10mXWWWWWYWWWW",
  "WWWmWWWWmWWWWWWeWmWWWWWWWWWWWWWmXWWaWWWWWWWWWWWWWWW00eWqWWWWnXXWWWmWWWWeWeWWWWWWaWgWWW",
  "WemmmWWeWWWWmWYmWWWWWWaYWWWWeWK0mYWWWeeeWZYWeWWWWWWWiWWWWWWeXWWWaaaWXnWaWWWWWgWebmsYug",
  "XWZcYWaY00l////d+Z///+jyz//+/////l/d//////p/X////c+k///l///+l/ul//////tx//+/Xk70001550",
  "62700"]
  { h with crossData := CrossOracleS02.cd_x64_kissat_new_clause }
@[expose] def ext_kissat_new_clause : List (SigEntry × Nat) :=
  [(("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 296),
   (("kissat_mark_added_literal", [i64, i32], []), 0)]

@[expose] def hint_kissat_new_binary_clause_impl : x64Isa.Hints :=
  let h := _decH #[
  "Y3490403070C070B0114100F1A0F0G0G1G010G040400007B0B073C070H1C1819101A1A0A6H140H04212H04",
  "0484044A050739071H1910131919196H140H04212H04048404C001400100000000000000000000005A4DH4",
  "EBCC896855A3J0MA0Ax400264DH4EBCC896806X4005000000394D55XP0XRIXABX9BXN9XL8XJC09X200284D",
  "55XP0XRIXABX9BXN9XL808X2001000000394D68ZHJZJKZ15Z0AZF3ZD0ZBL09X200284D68ZHJZJKZ15Z0AZF",
  "3ZD008X200JX96303318321222304223062230O231912339722A3R4303321322303224132212U235B1233B",
  "1234BT2245663033183213223034212244342812432ZF6YJ6cuxouccWe+vgrakWWjntbmiiWnzngrWyXueeW",
  "WeWeqW10mYYWWWWWWWWWWWWWWWWWWWWWWWWWWWWWYeWWW00eXXWWWWfWmWWWWWWWmYYWWWWgXWWWWXgXbYXaG0",
  "eWWWWWWWYeWWWWWWWmWWWWWWWamWWWWWWWWWWWWWWW00d///////llzz////j+//////++/xx////hz////zhz",
  "rxyWV0006350600"]
  { h with crossData := CrossOracleS02.cd_x64_kissat_new_binary_clause_impl }
@[expose] def ext_kissat_new_binary_clause_impl : List (SigEntry × Nat) :=
  [(("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 296),
   (("kissat_mark_added_literal", [i64, i32], []), 0),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 120)]

@[expose] def hint_kissat_new_binary_clause_raw : x64Isa.Hints := _decH #[
  "A44040C070C0704040C0C30014001000000000000000204318053C43243010dXXWW1000aG0Y80/////mV00",
  "031500"]
@[expose] def ext_kissat_new_binary_clause_raw : List (SigEntry × Nat) :=
  [(("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 296),
   (("kissat_mark_added_literal", [i64, i32], []), 0)]

@[expose] def hint_kissat_new_binary_clause : x64Isa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_new_binary_clause : List (SigEntry × Nat) :=
  [(("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 376)]

@[expose] def hint_kissat_assign_unit : x64Isa.Hints := _decH #[
  "R4H080C27143F0G39071H191A1A1A1A1A0A6H140H04212H0404840470014001000000000000000024D5502",
  "2004000000294D55X3LX5MAC98X1KVJT909X200284D55X3LX5MAC98X1KVJ08X200E5430331104230211T23",
  "3912349123591236912379722A7O22A3122A4063033113243223034242286342112451Y86XWxZkhWuuXZxY",
  "rgeydfm30YWWW80XWaaWWWWoXeYW40XWWWWWWWWfWWWWWWWW00d//////zz/tt///+xylx/N0008000"]
@[expose] def ext_kissat_assign_unit : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 232),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 120)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_new_clause,
    hint_kissat_new_binary_clause_impl, hint_kissat_new_binary_clause_raw,
    hint_kissat_new_binary_clause, hint_kissat_assign_unit]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 296),
   (("kissat_mark_added_literal", [i64, i32], []), 0),
   (("kissat_deactivate_variable", [i64, i32, i32], []), 120),
   (("kissat_backtrack", [i64, i64], []), 232)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Clause
