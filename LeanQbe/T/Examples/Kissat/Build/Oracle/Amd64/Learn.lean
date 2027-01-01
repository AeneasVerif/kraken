module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS18

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Learn

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64 Kraken.X64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rax, Reg64.rsi, Reg64.rdi, Reg64.rbp, Reg64.rcx, Reg64.r13, Reg64.r8, Reg64.rdx,
  Reg64.r15, Reg64.rbx, Reg64.r12, Reg64.r14]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rcx), (.flag CondCode.z), (.flag CondCode.nc), (.gpr Reg64.rsi),
  (.flag CondCode.c), (.gpr Reg64.rax), (.gpr Reg64.r12), (.gpr Reg64.rbx), (.gpr Reg64.r14),
  (.flag CondCode.nz), (.gpr Reg64.r9), (.gpr Reg64.r8), (.gpr Reg64.r15), (.gpr Reg64.rbp),
  (.gpr Reg64.r13), (.gpr Reg64.rdx), (.gpr Reg64.rdi), (.slot 0 .w64), (.slot 3 .w64),
  (.slot 2 .w64), (.slot 5 .w64), (.slot 6 .w64), (.slot 1 .w64), (.slot 4 .w64),
  (.flag CondCode.g), (.vec RegMm.mm0), (.slot 7 .w64)]

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_determine_new_level : x64Isa.Hints := _decH #[
  "7300100020324051001500101020010u1000X4000XyyN0000000"]
@[expose] def ext_kissat_determine_new_level : List (SigEntry × Nat) := []

@[expose] def hint_kissat_one_literal_on_conflict_level : x64Isa.Hints :=
  let h := _decH #[
  "ZA26172125050024381709553A0B3B0B0C04040C0A040D010D000D0D450441244E3D053B0C04353A0A3A04",
  "0B000504190B33020F4F0A1A04190A1A041F2402130103020F240310282C0537053602070603012401040D",
  "0807130103020024031F0F09071508351900090F07J001500100000000000000000000000000000264G4HP",
  "7N866EI43JKL68480666P74G4HN8EI53D0E56G5O1766P74G4HN8EIV543D0E7YG48494G4HP7N866XUJXVKEI",
  "Y0L09e800164G4HY0LEIXUJXVK06400094G4HP7N866XUJXVKEIY0L1E9e8110D4G4HYJCP7N866Y0LEIXUJXV",
  "KYDDY9EY8E10DbYK110D4G4HP7Y8EYDDY9EN866YJCXUJXVKEIY0L3B05DagO372AYJC4G4HP7N866Y0LEIXUJ",
  "XVK0AYH002HYJC4G4HP7N866Y0LEIXUJXVKYDDZ9BZ9MZD3ZDNY9EZKF0HYvYH001H4G4HYJCP7N866Y0LEIXU",
  "JXVKYDDZ9BZ9MZD3ZDNY9EZKF0HYvYK00554G4HY0LEIXUJ135410384G4Hb36b27aMCaJ8aR7b0608c000254",
  "G4HbBDbD7bC8135K10F7230232330XE632335436592220XE4341316J237708220261214277D22201221402",
  "26112220B2282A2282X12220U22200taWWiWmWcWkkjmWZWaWWmeeYYlWdWWZpmZppmiWWWWXvuYyuvL0mWWWW",
  "WWWWWaWeWWWWWWWWeWWWWWWXWaWWWWWWWWWW00aWWoWeemWWWWWWanYWWXWaeWWmYaWWWmWWWnYWWXWWWeXWY0",
  "0ZWWWWWWWWWccWWWWWWWWWWmWadWZWWXnmXnmWWWWWWWuuYiWW00l/r//t+khmlkn/////pozx//y/td/+dhol",
  "/+///+zv/WX///ly/xV000869AB83500"]
  { h with crossData := CrossOracleS18.cd_x64_kissat_one_literal_on_conflict_level }
@[expose] def ext_kissat_one_literal_on_conflict_level : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 216),
   (("kissat_defrag_vectors_impl", [i64], []), 184),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 312),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 216)]

@[expose] def hint_kissat_eagerly_subsume_last_learned : x64Isa.Hints :=
  let h := _decH #[
  "YI3810131B1E151F1G093F25049C090C05121A003F11190F0405020935333907040001250411091530000G",
  "0G042O00492105040505050F0509053G04193G2F044F092015041405023P600430040425302F0905M00000",
  "000CLM46B3BLDB78909KJIHJFE5Q0C0000DLGLM78909K46B3BLDBJIHJFE5Q15D01025LM789KDB5Q1D50100",
  "ALM46BLDB789KJIHJFE5Q2GDA0200BLM46BLDBJIHJFE789K5QX4G1DB0106HX5DLM46BLDB789KX4GJIX8CHJ",
  "FEXFAXPFXGNXKF5Q10HXmm0100HX5DLM46BLDB789KX4GJIX8CHJFEXFAXPFXGNXKF5Q3075HXmm0341IX5DLM",
  "46BLDB789KX4GJIX8CHJFEXFAXPFXGNXKF5QY05207Ibmm0205ELM46BLDBJIHJFE789K5QX4GXPFXFAXGN0Ee",
  "W0000HX5DLM46BLDBJIHJFE789K5QX4HX8CXFAXPFXGNXKF15HZaW0111IX5DLM46BLDBJIHJFE789K5QX4HX8",
  "CXFAXPFXGNXKFYL50IdaW0005BLM46BLDBJIHJFE789K5QX4G0B00023DB5QZPD0300008ZPDL5LM78909KDB5",
  "Q1F801022DB5Q0200012DB5Q10201002DB5Q205202003DB5Qa4510301022DB5Q10201023DB5QaMP1030103",
  "3DB5Q5A153010B020A242371BA312337320361354X02216M2344X12302L2212422232222032220R22450jn",
  "mWuYrniWWZXmWxWWiWWWWilXmZmWWWWkyWWXYynWj+WxWrgL0aWWaeXWWWXYaWeYeWWeWYWXWXWaaWWaeWWWWX",
  "YaeWaYWWeWWWW00YWWYaWmWWWnYWaWaWYaWXWWmmmYYWWoaaamWanYaWYXWWaWYWW00amWWeWWmaeWXWmWfWWW",
  "WYWWWXWXXmWWWWYiWeWWimWaWWfWWW00dul/xp+l//+jv/t/p/xp/z/+k+/xx/+xppo//sjxt/vz//p/x//V00",
  "0869AB83500"]
  { h with crossData := CrossOracleS18.cd_x64_kissat_eagerly_subsume_last_learned }
@[expose] def ext_kissat_eagerly_subsume_last_learned : List (SigEntry × Nat) := []

@[expose] def hint_kissat_learn_clause : x64Isa.Hints :=
  let h := _decH #[
  "Z3381F150E1A011C0C1D0D052G0G040213030525050402326B0B00200004023504396D020C010D0200240D",
  "35050524152504292505052411091939130C41110131091919191311060411190924154F01050F0F091005",
  "351900090F102301030124034921L0015001000000000000000000000016475JBHCE78IC1G681017475JBH",
  "CEIC78KD363G7Y83207475JBHCEIC78KD23G7Y82109475JBHCEIC78KD9FEA463G59Y84219475JBHCEIC78K",
  "D9FEA363G9Y8323A475JBHCEIC78KD9FEAXE5363GAY83246475JBHCEYBM781D68102747BHCEYKDYBM785J0",
  "74000747BHCEYKDYBM785J074002747BHCEYKDYBM785J074006547YBM78BHCE165G100747BHCEZPCYKDYBM",
  "781674101847BHCEZPCYKDYBM78ZV6084001847BHCEZPCYKDYBM78ZV6158410A547aJ6CEYBM78054002447",
  "aJ6CEYBM1F44112347CEBH133210B0209292300C2321XS2318XR220082282120A0M2200Q2200X82221P220",
  "00YZZmcWoWXkeWXzZWmWYXWamWWdYWkeWuucWwiiXmWYcWWWiiWWieWuoaL0enWWWWWWWWWWWWYWWmWWWWWWWW",
  "WnWaWWmaWYeWWW00aaWWoWWWWXWmWabaemYWfbWqeWWmonWWeYWmWWYeWWemoWWeoWXaWWm00mWWWWWcWWWaWW",
  "WWWWWWWWWYWWYWWYWWXWXWWWWWYWWWbaWWbWWgWW00//tt/ch//h/z+//prtc/x/jn+tl/++uy//lv+l/vvh//",
  "kkh//kh/zt/+/V000369AB83500"]
  { h with crossData := CrossOracleS18.cd_x64_kissat_learn_clause }
@[expose] def ext_kissat_learn_clause : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 216),
   (("kissat_defrag_vectors_impl", [i64], []), 184),
   (("kissat_reduce", [i64, .bool], [i64]), 1288),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 376),
   (("kissat_reduce_purge", [i64], [i64]), 1112),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 216),
   (("kissat_eagerly_subsume_last_learned", [i64, i64], []), 120)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_determine_new_level,
    hint_kissat_one_literal_on_conflict_level, hint_kissat_eagerly_subsume_last_learned,
    hint_kissat_learn_clause]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack_after_conflict", [i64, i64], []), 216),
   (("kissat_defrag_vectors_impl", [i64], []), 184),
   (("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]), 312),
   (("kissat_unwatch_large", [i64, i32, i32], []), 24),
   (("kissat_assign_at_level", [i64, i32, i32, i32], []), 216),
   (("kissat_reduce", [i64, .bool], [i64]), 1288),
   (("kissat_new_clause", [i64, i32, i32, .bool], [i64]), 376),
   (("kissat_reduce_purge", [i64], [i64]), 1112)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Learn
