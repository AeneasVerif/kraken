module

public import LeanQbe.T.Main
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Search
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS76
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS77

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Search

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbx, Reg64.rdi, Reg64.r12, Reg64.rax, Reg64.r14, Reg64.rdx, Reg64.rcx, Reg64.rsi,
  Reg64.r15, Reg64.r9, Reg64.r8]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.flag CondCode.nz), (.flag CondCode.z), (.gpr Reg64.r12), (.gpr Reg64.r8), (.gpr Reg64.rsi),
  (.gpr Reg64.rdx), (.gpr Reg64.rax), (.flag CondCode.c), (.gpr Reg64.rdi), (.gpr Reg64.r14),
  (.flag CondCode.nc), (.gpr Reg64.rbx), (.gpr Reg64.rcx), (.slot 1 .w64), (.gpr Reg64.r15),
  (.slot 3 .w64), (.slot 2 .w64), (.slot 0 .w64), (.gpr Reg64.r9)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_preprocess : x64Isa.Hints :=
  let h := _decH #[
  "XD302112110120111011131415005106073008090607302000310110110101160A60002011001010215110",
  "101111B00160010000000000000000000000814B191010044BU5Q3S4296402042XG94B0200002XG94B0200",
  "032XG94B02000714B01000014B01000202001YD20231XL51aoefZamWcWifYeeWaXmXpWZmZmgoecWfJ0mWWW",
  "WWYWWWWWWaWYWWWWWWWW00faoWafWqeYmWWXXgfeWgaYWXaXWaoeqY40emWmWWWWWW00/////jsx/tj+dlw///",
  "zzZil/htvdytz/sxkdxN0000302400"]
  { h with crossData := CrossOracleS76.cd_x64_kissat_preprocess }
@[expose] def ext_kissat_preprocess : List (SigEntry × Nat) :=
  Oracle.Search.sigs_kissat_preprocess.zip [1624, 1080, 616, 1208, 112, 1448]

@[expose] def hint_kissat_simplify : x64Isa.Hints := _decH #[
  "O5016112021151C00200A100A50060710060720112010060690016001000000000000000024B6502000124",
  "B6D02000414B01000114B01000034BL5NC163010914B010004020014231542303022300auWcWaW+WeZXeiu",
  "WaC0maWmWWWWeYWWWX10XWmeYefWYmqaWnWmWG0YWWWWWWWWW00d+j+/lvlb/w+tt+z+/+V00021000"]
@[expose] def ext_kissat_simplify : List (SigEntry × Nat) :=
  Oracle.Search.sigs_kissat_simplify.zip [232, 1448, 1576]

@[expose] def hint_kissat_search : x64Isa.Hints :=
  let h := _decH #[
  "a03120360711121101262C0A060C0A301606150606201C0C06060CN0114101110601100C1A061100111C0A",
  "0C1C0A0C10111C0710050C080401011A012121013A06010616070606060605050A0A260C0A071106163006",
  "11060A0E0909401607260017310006001A160600050C00200A100A50060710060731001111060611004011",
  "Q0016001000000000000000014B01000114B01000514B1C1010224BX1C162010114B01000114B39E210303",
  "14B39E2103035YF9YGEYH24BYN60500045YF9YGEYH24BYN61C501124YH24BYGEYF904000344BYH2YGEYF91",
  "640100A4BYH2YGEYF9ZNFZO4ZOGZMCZMHZL50A000284BYH2YGEYF9ZNFZOGZMCZMH1D8010184BYH2YGEYF9Z",
  "NFZVDZO4ZOG1H8010174BYH2YGEYF9ZO4ZOGa2H0700034YF9YGEYH24B16401005YF9YGEYH24BaK526C5020",
  "54YF9YGEYH24B04000244BYF9YGEYH204000244BYF9YGEYH204000444BYF9YGEYH204000344BYF9YGEYH20",
  "4000064BYF9YGEYH2c95cAC166010902001a0230642260X26327331306A42603130413Z/yWWWWWWWWW0313",
  "342723030627213Z/yWWWWWWWWW0303623132cE5123amWWWaWWXmXWdmYWuWaeWWcaWuenmWeWaimWWWWWWWW",
  "WWWWYamaamWWeeaWWp////mWfmYiWZgWeWZp30XWaWWWWYYXYWWWWWWWWWWWWWWWoWaWaWWeeeWWWWWWWWWWWW",
  "WWYWWWWWWWWWWWWmWWWWWW80fWbWWWeXeWoYeWqbXXWnWbWemXXWWemWeWWfWoWWWWqaaYeanaWXWbWmofeXaW",
  "WWWWWYWWmeeWqWmea40mWWWWmWWWWWWWWWaWWWWWWWWWYWWWWWWWWWWWWWWWWWWWWWWWWWWWaWWWWaWWWWWWW0",
  "0Z//j/n//llyl+hvl+trzy+j/n/c/zz//k//l/tj+hv+++ttrxlszs+z/n++xjlzt//////x/+/ll+d+/ltN00",
  "044024800"]
  { h with crossData := CrossOracleS77.cd_x64_kissat_search }
@[expose] def ext_kissat_search : List (SigEntry × Nat) :=
  Oracle.Search.sigs_kissat_search.zip
    [1096, 1624, 32, 1080, 1304, 80, 48, 264, 352, 1288, 1608, 232, 224, 1448]

@[expose] def hint_kissat_solve_bytes_seeded : x64Isa.Hints := _decH #[
  "U610101060706070606060807050C04111003110100063116061I011C110630016001000000009542OHPBT",
  "D9G165010602021K4307329020035231AI22A1522920aYeWaWWWWWW00XWWeWmWWWWW00mWaWgnaYXaL0Xeo0",
  "0l/z+//t/YztvuoL000320200"]
@[expose] def ext_kissat_solve_bytes_seeded : List (SigEntry × Nat) :=
  Oracle.Search.sigs_kissat_solve_bytes_seeded.zip [200, 1128, 1656, 1704, 40, 0, 48]

@[expose] def hint_kissat_solve_bytes : x64Isa.Hints := _decH #["00000000000030000000"]
@[expose] def ext_kissat_solve_bytes : List (SigEntry × Nat) :=
  Oracle.Search.sigs_kissat_solve_bytes.zip [1752]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_preprocess, hint_kissat_simplify,
    hint_kissat_search, hint_kissat_solve_bytes_seeded, hint_kissat_solve_bytes]

@[expose] def ext : List (SigEntry × Nat) :=
  Oracle.Search.sigs.zip
    [1624, 1080, 616, 1208, 112, 1448, 232, 1576, 1096, 32, 1304, 80, 48, 264, 352, 1288, 232, 224,
     1448, 200, 1128, 40, 0, 48]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Search
