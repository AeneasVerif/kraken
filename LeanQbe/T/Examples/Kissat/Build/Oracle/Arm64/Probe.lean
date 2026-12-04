module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS32

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Probe

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X1)),
  (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X2)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24)),
  (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X26)), (XRegOrSp.reg (XReg.X27)),
  (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X29))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X1))), (.flag LeanQbe.T.Arm64.ArmCond.ne),
  (.gpr (XRegOrSp.reg (XReg.X0))), (.flag LeanQbe.T.Arm64.ArmCond.cc),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X29))),
  (.gpr (XRegOrSp.reg (XReg.X21))), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X27))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X26))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.gpr (XRegOrSp.reg (XReg.X20))),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.gpr (XRegOrSp.reg (XReg.X28))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.gpr (XRegOrSp.reg (XReg.X22))), (.slot 1 .w64), (.slot 0 .w64), (.slot 3 .w64),
  (.slot 2 .w64), (.slot 4 .w64)]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_probe_delta_ticks : armIsa.Hints := _decH #[
  "B2000010000120302020402200120010114201000262300022001D6XW00G080eW00zd/F00010"]
@[expose] def ext_kissat_probe_delta_ticks : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def hint_kissat_probe : armIsa.Hints :=
  let h := _decH #[
  "j642021520020000020226000702074208091A0B1C02014D110D0E020D03120102010212011F02010G0G0H",
  "1I020302020E0402010202020102030E021I1F02010G0G2F02010G0G02011I1F02010G0G02011I1F02010G",
  "0G1I020102010212011F02010G0G0H1J001I02020E03010E0E0K02010202020102030E021I1F02010G0G2F",
  "02010G0G02011I1F02010G0G02011I1F02010G0G02011I1F02010G0G0C020D0D04220E04031E040E0E010K",
  "22011F02010G0G02010H0H020103002I1F02010G0G0L0C010I0M0302110E044D110D0E02031I0M031F0201",
  "0G0G0202010200010022011F0202010G0G1M1I0B0302021004020201020000020202010002030702001I03",
  "12011I1F0202010G0G1F0202010G0G2F0202010G0G22010200020200001I1F0202010G0G02020102000100",
  "22011F0202010G0G1B29100207071I0H0202030100000K020201020000020202010002030702001I031201",
  "1I1F0202010G0G1F0202010G0G2F0202010G0G22011I1F0202010G0G12000D0D04270E040320040000010K",
  "32011F0202010G0G0M02010B0909020103020000002I1F02010G0G023F2F2F0202010G0GXK00120010034G",
  "B556030001C4GM6B5X4BJNX3AX19X08VONP5QQR1MC0100D4GM6B5NP5QX5MQRX4BJNX19X08VOX3A1FD0100E",
  "4GM6X6CB5X4BJNX3AX19X08VONP5QX5MQR2E2E0202E4GM6B5NP5QX5MXLFQRX4BJNX3AX19X08VO0E0000E4G",
  "M6B5JNX19X08VOX4BX3ANP5QX5MXLFQR0E0000E4GM6B5NP5QX5MXLFQRX4BJNX19X08VOX3A0E0006E4GM6B5",
  "NP5QX5MXLFQRX4BJNX3AX19X08VO0E0000E4GM6B5NP5QX5MXLFQRX4BJNX3AX19X08VO0E0002E4GM6B5NP5Q",
  "X5MXLFQRX4BJNX3AX19X08VO0E0001E4GM6B5NP5QX5MXLFQRX4BJNX3AX19X08VO0E0004E4GM6B5NP5QX5MX",
  "LFQRX4BJNX3AX19X08VO0E0003E4GM6B5NP5QX5MXLFQRX4BJNX3AX19X08VO0E0004E4GM6B5NP5QX5MXLFQR",
  "X4BJNX3AX19X08VO0E0000E4GM6B5NP5QX5MXLFQRX4BJNX19X08VOX3A0E0000E4GM6B5NP5QX5MXLFQRX4BJ",
  "NX3AX19X08VO0E0006E4GM6B5NP5QX5MXLFQRX4BJNX3AX19X08VO0E0000E4GM6B5NP5QX5MXLFQRX4BJNX3A",
  "X19X08VO0E0003E4GM6B5NP5QX5MXLFQRX4BJNX3AX19X08VO0E0001E4GM6B5NP5QX5MXLFQRX4BJNX3AX19X",
  "08VO0E0004E4GM6B5NP5QX5MXLFQRX4BJNX3AX19X08VO0E0003E4GM6B5NP5QX5MXLFQRX4BJNX3AX19X08VO",
  "0E0003E4GM6B5NP5QX5MXLFQRX4BJNX3AX19X08VO0E0003F4GM6B55QX5MXLFX4BJNX3AQRNPX19X08VOcFC1",
  "2F0100G4GM6B5cFCcIDNP5QX5MXLFQRX4BJNX3AX19X08VO22EG0203E4G5QX5MXLFB5M6X4BJNX3AX19X08VO",
  "NPQR0E0006E4GM6B55QX5MXLFX4BJNX3AX19X08VOQRNP0E0001F4GM6B55QX5MXLFX4BJNX3AX19X08VOQRdE",
  "HNP0F0003E4GB55QM6X4BJNX3AX19X08VONPQRX5MXLF1EE0100G4G5QX5MXLFdTCdSLB5M6X4BJNX3AX19X08",
  "VONPQR22EG020844GB5566F1M4010044GB56F5604000044GB5566F04000664GB5566FfFMfIB06000064GB5",
  "566FfFMfIB06000264GB5566FfFMfIB06000164GB5566FfFMfIB0600085h7M4GB5566F05000344GB5566F1",
  "M4010054GB5h7M6F560500005h7M4GB5566F05000674GB5566Fh7MiG9iOH07000074GB5566Fh7MiG9iOH07",
  "000374GB5566Fh7MiG9iOH07000174GB5566Fh7MiG9iOH07000844GB5566F04000454GB5566FkS21750100",
  "64GB556kS2kVD6F27E6020954GlRMB5566F05000174GlRMB5566Fm09lUB07000324GB502000C0401203002",
  "04072321A2310B6300345332i922037220312254R221212212P2212122128XC51Y851aR51ZK54YP51Z751b",
  "K51ZC54XXXWWWeWWWWWWWeaWWYWWWmWYWYWWYWWYWWaWaWWWWWWWWWWXgmWYXWWWWWXWWXWWaWWYWWaWaWWWWW",
  "WWXWWmWYXWWWWWYWWWhWeWWWWeWWWWWWeWWWWWWWWXWWWWmWWWeWWWaWWeWWWWWWWWWeWXWWWWWWXWWWWmWWWe",
  "WWeWWWWWWWWWWaWWWWWbmWnycXn20XWfaWfWWWWWemmWWWWWWWWWWWWWWWWWWWWWWWWWeWeYWWWaWeWWWWWWWW",
  "WWWWWWWWWWWWWWWWeWeYWWWYWmWWWeWWWWWWWWWWWWWWXaWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWeWWWWW",
  "WWWWWWWWWWWWWWWWWWWWWWWXWWmWWWWWWWW00mWWWWYWmWaWeWaWmWoWameWXWaeWXWWXWWYWemqWWaWWeefXW",
  "WWXWaWaXWWmYWaWYWWXWWYWemqWWYWWaaXaWXWaWaXWWmXaeWYWaqWYWmWmYWYWmXaWoXWWeYaWaXYWYWnWXWW",
  "YWmWYWXYYeeWWeYWaYeWeYaWaXYWYWWYWmWXWWnWoWXWeWmeeWXWWWWWW00XWWWWWWWWWWmWWWWWWWWWWWWWWW",
  "WWWWWXWWWWWYWWWWWWWWWWWWWWWkWWWWWWWWWWWWWWmWWWWWeWWWWWWWWWWWWWXXWWWWWWWWWWWWWWWWXWWWWW",
  "WWWWWWWWWWWWWWWWWWeWWWWmWWWWWWWWWWWWWWWWWWWWWWWWWaWWWWaWWWWWWWWWmmWWWWyW00l+/////x+ylt",
  "/l/t+/+wls/l/z/tl/z//z//x/k+ty/t//lljz///z/t/tz/+/x/t/x//z//x/k+t+lx//ttzt/z/t/tz/+/yt",
  "a/w/ot/x+z+/x/x+/zq+xz//lxt/tzx/x+z/z//x+/dx/zxxll//lx/txl/lxt/tzx/x//x+/pz/+z+x/z/l+/",
  "lYlz//////V0mWWWWWWWWWWWWYWWWWWWWWWWWWWWWWWWWWWWWWWWaWWWWWWWWWWWWXWWWWWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWeWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWWW",
  "WWWWWWWWWWWWWWWWWWWWXWYW005B3416789ABCD"]
  { h with crossData := CrossOracleS32.cd_kissat_probe }
@[expose] def ext_kissat_probe : List (SigEntry × Nat) :=
  [(("kissat_probe_delta_ticks", [i64, .bool], [i64]), 16),
   (("kissat_tiers_init", [i64], []), 0),
   (("kissat_enter_dense_mode_extended", [i64, .bool], [.bool]), 960),
   (("kissat_congruence", [i64, i64], [i64]), 832),
   (("kissat_forward_dense_roundtrip", [i64], []), 208),
   (("kissat_resume_sparse_nosort", [i64], [i64]), 896),
   (("kissat_substitute", [i64], [i64]), 960),
   (("kissat_binary_clauses_backbone", [i64, i64], [i64]), 960),
   (("kissat_vivify", [i64], [i64]), 1056),
   (("kissat_sweep", [i64, i64, i64], [i64]), 704),
   (("kissat_transitive_reduction", [i64, i64], [i64]), 960),
   (("kissat_has_factor_candidates", [i64], [.bool]), 0),
   (("kissat_factor", [i64, i64], [i64]), 720),
   (("kissat_classify", [i64], []), 0),
   (("kissat_nlogpown", [i64, i64], [i64]), 64),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("f64u_to_u64", [i64], [i64]), 0),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 32)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_probe_delta_ticks, hint_kissat_probe]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_enter_dense_mode_extended", [i64, .bool], [.bool]), 960),
   (("kissat_congruence", [i64, i64], [i64]), 832),
   (("kissat_forward_dense_roundtrip", [i64], []), 208),
   (("kissat_resume_sparse_nosort", [i64], [i64]), 896),
   (("kissat_substitute", [i64], [i64]), 960),
   (("kissat_binary_clauses_backbone", [i64, i64], [i64]), 960),
   (("kissat_vivify", [i64], [i64]), 1056),
   (("kissat_sweep", [i64, i64, i64], [i64]), 704),
   (("kissat_transitive_reduction", [i64, i64], [i64]), 960),
   (("kissat_has_factor_candidates", [i64], [.bool]), 0),
   (("kissat_factor", [i64, i64], [i64]), 720),
   (("kissat_classify", [i64], []), 0),
   (("kissat_nlogpown", [i64, i64], [i64]), 64),
   (("f64u_mul", [i64, i64], [i64]), 16),
   (("f64u_to_u64", [i64], [i64]), 0),
   (("kissat_scale_delta_probe", [i64, i64], [i64]), 32)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Probe
