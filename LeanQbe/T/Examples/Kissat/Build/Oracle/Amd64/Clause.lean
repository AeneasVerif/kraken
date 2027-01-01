module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS01

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Clause

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64 Kraken.X64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r12, Reg64.rsi, Reg64.r15, Reg64.rdi, Reg64.rcx, Reg64.rbx, Reg64.r14, Reg64.rbp,
  Reg64.rdx, Reg64.rax]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rbx), (.flag CondCode.z), (.flag CondCode.c), (.gpr Reg64.r12), (.gpr Reg64.rax),
  (.gpr Reg64.rsi), (.gpr Reg64.rbp), (.flag CondCode.nc), (.gpr Reg64.rdx), (.gpr Reg64.r8),
  (.gpr Reg64.r9), (.gpr Reg64.r14), (.gpr Reg64.rcx), (.gpr Reg64.rdi), (.vec RegMm.mm0),
  (.gpr Reg64.r15), (.flag CondCode.g), (.flag CondCode.l), (.flag CondCode.nz)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_new_clause : x64Isa.Hints :=
  let h := _decH #[
  "ZJ5001020304151605020414070825087129090705184A0A540A540A54080702184508020518080B250808",
  "14041C0C071C183D0D3A0A020522001502090709070D3E680702380200A51B250B0251180808050303151D",
  "0D140407191A34043505010C22001C0208070807043E6407023402003505F001400100000000244F907C53",
  "16481025X364F53907C0540006X364F907C53X89186G1117X364F907C53X89XA5187YG1185X364FZ5CYV4Z",
  "N00500007X364FZ5CYV4ZN0ZHAZP518701039X364FZ5CYV4ZN0ZHAZP5ZT9a3E18901031X360100014X3653",
  "4F901B42114000000344FbS9bMDcE004000064FbS9bMDcE0c85cGC146010384FbS9bMDcE0c85cGCcK8cQE1",
  "48010304001023Z62304Z622402bS6a96kWXuWuWgsbmWXZWyzeeWWeWxmZWyfatWZWXgusWWaiZprXWXWmXyW",
  "X+du/ZuWudkcaXe10eWqWWWWWeWWWWWWYWWWWYWWWWWWXWYmWWWWWWWWWWWWWmXWWbWWWWWWWeWWWWWWW00aWg",
  "WWWXYaaaWWYWWWWXWXWWWWWWWmXeWWWaemmmWWeWWWWmWYmWWWWWWaYWWWWeWK0eWWYWmXXWWieXWWWWWWWXWW",
  "WWWWXWWWeYWaaWXnWaWWWWWeWWgXebWmXWZcYWaY00d////p/X///yftpt//x////z/y//////+lyd///nc+k/",
  "//l///+l/ul//////tx//+/Xk7000155062700"]
  { h with crossData := CrossOracleS01.cd_x64_kissat_new_clause }
@[expose] def ext_kissat_new_clause : List (SigEntry × Nat) :=
  [(("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 312),
   (("kissat_mark_added_literal", [i64, i32], []), 0)]

@[expose] def hint_kissat_new_binary_clause_impl : x64Isa.Hints :=
  let h := _decH #[
  "M44040507090704011A140G150G0H0H1H010H04040505500140010000000000000000000000554D685CM5J",
  "405U00502041X883313033183242223042230622300XueeWWeWeqW10YeWWW00XgXbYXaG000d//////zhzrx",
  "yWV0004000"]
  { h with crossData := CrossOracleS01.cd_x64_kissat_new_binary_clause_impl }
@[expose] def ext_kissat_new_binary_clause_impl : List (SigEntry × Nat) :=
  [(("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 312),
   (("kissat_mark_added_literal", [i64, i32], []), 0),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 216)]

@[expose] def hint_kissat_new_binary_clause_raw : x64Isa.Hints := _decH #[
  "A440403070B070808040430014001000000000000000206068001053C23090dXXWW1000aG0Y80/////mV00",
  "01350600"]
@[expose] def ext_kissat_new_binary_clause_raw : List (SigEntry × Nat) :=
  [(("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 312),
   (("kissat_mark_added_literal", [i64, i32], []), 0)]

@[expose] def hint_kissat_new_binary_clause : x64Isa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_new_binary_clause : List (SigEntry × Nat) :=
  [(("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]), 360)]

@[expose] def hint_kissat_assign_unit : x64Isa.Hints := _decH #[
  "74I040427143G0H40014001000000000000000024053022001040010530mdfm30YWWW80XeYW40XWW00Z/yl",
  "x/N000025000"]
@[expose] def ext_kissat_assign_unit : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 200),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 216)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_new_clause,
    hint_kissat_new_binary_clause_impl, hint_kissat_new_binary_clause_raw,
    hint_kissat_new_binary_clause, hint_kissat_assign_unit]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 312),
   (("kissat_mark_added_literal", [i64, i32], []), 0),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 216),
   (("kissat_backtrack", [i64, i64], []), 200)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Clause
