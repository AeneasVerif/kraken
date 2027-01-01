module

public import LeanQbe.T.Main
public import LeanQbe.T.OracleDecoder
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Examples.Kissat.Build.Inl.CrossOracleS00

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Dimacs

open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Arm64 Kraken.AArch64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X23)),
  (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X2)),
  (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X1)), (XRegOrSp.reg (XReg.X22)),
  (XRegOrSp.reg (XReg.X0))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X1))), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.gpr (XRegOrSp.reg (XReg.X2))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.gpr (XRegOrSp.reg (XReg.X3))), (.flag LeanQbe.T.Arm64.ArmCond.ls),
  (.gpr (XRegOrSp.reg (XReg.X4))), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X6))),
  (.flag LeanQbe.T.Arm64.ArmCond.lt), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.flag LeanQbe.T.Arm64.ArmCond.gt), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X19))),
  (.gpr (XRegOrSp.reg (XReg.X23)))]

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  decHints _regs _vregs _conds _locs chunks

@[expose] def hint_kissat_is_ws : armIsa.Hints := _decH #["4100102000011600000020J0000000"]
@[expose] def ext_kissat_is_ws : List (SigEntry × Nat) := []

@[expose] def hint_kissat_is_digit : armIsa.Hints := _decH #["21102001060000001010000000"]
@[expose] def ext_kissat_is_digit : List (SigEntry × Nat) := []

@[expose] def hint_kissat_skip_ws_comments : armIsa.Hints := _decH #[
  "F23140506020501031401050301011340011001001501110101150111010315011101004D656761600aWeW",
  "YW00YWbWnf10a00Xx/r+ybT0000000"]
@[expose] def ext_kissat_skip_ws_comments : List (SigEntry × Nat) := []

@[expose] def hint_kissat_skip_ws1 : armIsa.Hints := _decH #[
  "O3407060506020603080508020403060506021403060506026001100100000000000000013504174030003",
  "35041740300022504114201003D6E6E610eXWWWWWXWW00ammammammf40YWWYWWYWWa00Z/o+lo+/o+lbN000",
  "0000"]
@[expose] def ext_kissat_skip_ws1 : List (SigEntry × Nat) := []

@[expose] def hint_kissat_read_nat : armIsa.Hints := _decH #[
  "Q340708080602060403080809023608060A040308080902350802500110010000000021502461020015038",
  "4610310350412Y0eWWWW0B3846303005A606B60626eWWWWWWWW10XWmWWee00ammfWeaa40YWeWeaWY00l/o+",
  "la/dtpN0000000"]
@[expose] def ext_kissat_read_nat : List (SigEntry × Nat) := []

@[expose] def hint_kissat_parse_header : armIsa.Hints :=
  let h := _decH #[
  "a033160508020501031601050301011317060C01170605060201030605060211030605060201020602060C",
  "160C160C010706050602010306050602110306050602060709090102090603210108020501020901090A06",
  "034D010706050602010306050602110306050602060709090102090603210108020501020901090A060301",
  "K00110010000000002506411201002506411201012506411201032506411201062506402000135064T1030",
  "00225064112010B2506402000135064XT1030002250641120106250640200022506426920200350642Y0eW",
  "WWW0B26930206364ZCD5003000146450ZCDZD104000236450ZCD1130106264ZCD020002464ZCD502Y0eWWW",
  "W0B26940200ND6567616A6D6E6I6D6C6E6O606I60626O6E6O606O60626XWWWWWWWWWWWWWWWWWWXYWWWWWWW",
  "WWWWWWWWWWemWWWWWWWWWYWWWWWWW00YWWYYWWaWWmYWWWWWWWYWWXWWeWXWaWWWWWWWWWWmYWWWWWWWaWeWYW",
  "00XaWXbWYYYWfXWfXWoeWXaWomaaaWoYWoYXanYaoWfXWfXWoefYWbWnf10XWWmmWXWWaWWaWWeWWWXWeeWYWW",
  "eWWeWWmWWWeWaWWaWWeWWWWWWWa00Z///yp/yq/xvx/by/bz+hl/yp+gltpt+hv+hxyszxsh/by/bz+hljx/r+",
  "ybT0000000"]
  { h with crossData := CrossOracleS00.cd_arm_kissat_parse_header }
@[expose] def ext_kissat_parse_header : List (SigEntry × Nat) := []

@[expose] def hint_kissat_next_lit : armIsa.Hints := _decH #[
  "YA3403160508020504031604050304041317060509090602090603240408020504020904090A0603410504",
  "030101040709090602090603240408020504020904090A060341050403010101D001100100000000000000",
  "0024150142010024150142010124150142010324150142010615001000115026910200350412Y0eWWWW0B2",
  "693020815001000215026910200350412Y0eWWWW0B26930200HF6567616H606I60626G6569606I60626H6Y",
  "aWWWWWWWWWWfWWWWWWWWWWWWWWW10aWWYWWmWWWWXWWWmWaWWmXWWeW00YeWYeXbWeeeWfWWoWfeYYXaeWqYba",
  "40uWWWYWmmWaWXWWWWmaaWXWWWWWWWm00l/ul/vdyq/ldl/X/+f/bdxvztl+txmtN0000000"]
@[expose] def ext_kissat_next_lit : List (SigEntry × Nat) := []

@[expose] def hint_kissat_check_model : armIsa.Hints := _decH #[
  "X36102210C3505010010250E0F0G0F0H0002110310050402050103100105030101131C0190011001000000",
  "00225I6J02000035I6J7K1H3010145I6JGH7K1F4010525I6J112010025I6J112010125I6J112010325I6J1",
  "120101080010230450676M6C6L6567616aWWWwWWc00YWaWXWWWeeWWWWW20XWYmeqmmaWXWbWmG0YWWWWWoWW",
  "W00Xzz/w/kY+/nzr/n++V000054608200"]
@[expose] def ext_kissat_check_model : List (SigEntry × Nat) :=
  [(("kissat_parse_header", [i64, i64, i64], [.bool]), 0),
   (("kissat_next_lit", [i64, i64], [i64]), 0)]

@[expose] def hint_kissat_skip_clause : armIsa.Hints := _decH #[
  "43505150540011001000000000000000224J5I0200010406704900000qA000l+d3000024600"]
@[expose] def ext_kissat_skip_clause : List (SigEntry × Nat) :=
  [(("kissat_next_lit", [i64, i64], [i64]), 0)]

@[expose] def hints : List armIsa.Hints := [hint_kissat_is_ws, hint_kissat_is_digit,
    hint_kissat_skip_ws_comments, hint_kissat_skip_ws1, hint_kissat_read_nat,
    hint_kissat_parse_header, hint_kissat_next_lit, hint_kissat_check_model,
    hint_kissat_skip_clause]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Dimacs
