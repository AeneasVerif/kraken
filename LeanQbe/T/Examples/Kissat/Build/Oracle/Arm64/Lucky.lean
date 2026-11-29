module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Lucky

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X26)),
  (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X1)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X20)), (XRegOrSp.reg (XReg.X21)),
  (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24)), (XRegOrSp.reg (XReg.X25)),
  (XRegOrSp.reg (XReg.X27)), (XRegOrSp.reg (XReg.X28)), (XRegOrSp.reg (XReg.X29)),
  (XRegOrSp.reg (XReg.X12)), (XRegOrSp.reg (XReg.X7)), (XRegOrSp.reg (XReg.X6))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X0))), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X12))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X7))),
  (.flag LeanQbe.T.Arm64.ArmCond.eq), (.gpr (XRegOrSp.reg (XReg.X5))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.flag LeanQbe.T.Arm64.ArmCond.hi), (.gpr (XRegOrSp.reg (XReg.X14))),
  (.gpr (XRegOrSp.reg (XReg.X15))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.gpr (XRegOrSp.reg (XReg.X9))), (.gpr (XRegOrSp.reg (XReg.X13))),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.gpr (XRegOrSp.reg (XReg.X23))),
  (.gpr (XRegOrSp.reg (XReg.X28))), (.gpr (XRegOrSp.reg (XReg.X27))),
  (.gpr (XRegOrSp.reg (XReg.X29))), (.gpr (XRegOrSp.reg (XReg.X24))),
  (.gpr (XRegOrSp.reg (XReg.X25))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.gpr (XRegOrSp.reg (XReg.X19))), (.slot 0 .w64),
  (.slot 1 .w64), (.gpr (XRegOrSp.reg (XReg.X26))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.flag LeanQbe.T.Arm64.ArmCond.gt),
  (.flag LeanQbe.T.Arm64.ArmCond.ge)]

@[expose] def _d64 (c : Char) : Nat :=
  let n := c.toNat
  if n >= 97 then n - 61
  else if n >= 65 then n - 55
  else if n >= 48 then n - 48
  else if n == 43 then 62 else 63

@[expose] def _rNatAux (acc : Nat) : List Char → Nat × List Char
  | [] => (acc, [])
  | c :: cs =>
    let v := _d64 c; let acc' := acc * 32 + v % 32
    if v >= 32 then _rNatAux acc' cs else (acc', cs)

@[expose] def _rNat (cs : List Char) : Nat × List Char := _rNatAux 0 cs

@[expose] def _rList {α : Type} (f : List Char → α × List Char) :
    Nat → List Char → List α × List Char
  | 0, cs => ([], cs)
  | n + 1, cs =>
    let (x, cs1) := f cs; let (xs, cs2) := _rList f n cs1; (x :: xs, cs2)

@[expose] def _rDeltas {α : Type} (f : List Char → α × List Char) :
    Nat → Bool → Nat → List Char → List (Nat × α) × List Char
  | 0, _, _, cs => ([], cs)
  | n + 1, isF, prev, cs =>
    let (d, cs1) := _rNat cs
    let k := if isF then d else prev + 1 + d
    let (v, cs2) := f cs1
    let (rest, cs3) := _rDeltas f n false k cs2
    ((k, v) :: rest, cs3)

@[expose] def _rTrie {α : Type} (f : List Char → α × List Char)
    (cs : List Char) : Trie α × List Char :=
  let (n, cs1) := _rNat cs
  let (ps, cs2) := _rDeltas f n true 0 cs1
  (ps.foldl (fun t (k, v) => t.insert k v) .empty, cs2)

@[expose] def _rTrieOpt {α : Type} (f : List Char → Option α × List Char)
    (cs : List Char) : Trie α × List Char :=
  let (n, cs1) := _rNat cs
  let (ps, cs2) := _rDeltas f n true 0 cs1
  (ps.foldl (fun t (k, vo) => match vo with | some v => t.insert k v | none => t) .empty,
    cs2)

@[expose] def _mkBTGo (i t f : Nat) (acc : Trie Bool) : Trie Bool :=
  if h : t = 0 ∧ f = 0 then acc
  else
    let acc' := if t % 2 == 1 then acc.insert i true
      else if f % 2 == 1 then acc.insert i false else acc
    _mkBTGo (i + 1) (t / 2) (f / 2) acc'
termination_by t + f

@[expose] def _rBTrie (cs : List Char) : Trie Bool × List Char :=
  let (tm, cs1) := _rNat cs; let (fm, cs2) := _rNat cs1
  (_mkBTGo 0 tm fm .empty, cs2)

@[expose] def _rBoolsAux : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, m => (m % 2 == 1) :: _rBoolsAux n (m / 2)

@[expose] def _rBools (cs : List Char) : List Bool × List Char :=
  let (n, cs1) := _rNat cs; let (m, cs2) := _rNat cs1
  (_rBoolsAux n m, cs2)

@[expose] def _sw : Nat → SlotWidth
  | 0 => .w64 | 1 => .w128 | 2 => .w256 | _ => .w512

@[expose] def _rSymArg (cs : List Char) : SymArg × List Char :=
  let (t, cs1) := _rNat cs
  match t with
  | 0 => (.immBool false, cs1)
  | 1 => (.immBool true, cs1)
  | 2 => let (w, c2) := _rNat cs1; let (c, c3) := _rNat c2
    (.immBits w (BitVec.ofNat 64 c), c3)
  | 3 => let (w, c2) := _rNat cs1; let (c, c3) := _rNat c2
    (.immVec (_sw w) (BitVec.ofNat 512 c), c3)
  | k + 4 => (.var k, cs1)

@[expose] def _rLoc (cs : List Char) : Option (Loc armIsa.Reg armIsa.VReg
    armIsa.Cond) × List Char :=
  let (i, cs1) := _rNat cs; (_locs[i]?, cs1)

@[expose] def _rMove (cs : List Char) : Option (Move armIsa.Reg armIsa.VReg
    armIsa.Cond) × List Char :=
  let (t, cs1) := _rNat cs
  match t with
  | 0 => let (d, c2) := _rNat cs1; let (s, c3) := _rNat c2
    ((_regs[d]?.bind fun dr => _regs[s]?.map (.mov dr ·)), c3)
  | 1 => let (d, c2) := _rNat cs1; let (c, c3) := _rNat c2
    (_regs[d]?.map (.movi · (BitVec.ofNat 64 c)), c3)
  | 2 => let (d, c2) := _rNat cs1; let (i, c3) := _rNat c2
    (_regs[d]?.map (.ld · i), c3)
  | 3 => let (i, c2) := _rNat cs1; let (s, c3) := _rNat c2
    (_regs[s]?.map (.st i ·), c3)
  | 4 => let (d, c2) := _rNat cs1; let (c, c3) := _rNat c2
    ((_regs[d]?.bind fun dr => _conds[c]?.map (.setcc dr ·)), c3)
  | 5 => let (w, c2) := _rNat cs1; let (d, c3) := _rNat c2; let (s, c4) := _rNat c3
    ((_vregs[d]?.bind fun dv => _vregs[s]?.map (.vmov (_sw w) dv ·)), c4)
  | 6 => let (w, c2) := _rNat cs1; let (d, c3) := _rNat c2; let (c, c4) := _rNat c3
    (_vregs[d]?.map (.vmovi (_sw w) · (BitVec.ofNat 512 c)), c4)
  | 7 => let (w, c2) := _rNat cs1; let (d, c3) := _rNat c2; let (i, c4) := _rNat c3
    (_vregs[d]?.map (.vld (_sw w) · i), c4)
  | _ => let (w, c2) := _rNat cs1; let (i, c3) := _rNat c2; let (s, c4) := _rNat c3
    (_vregs[s]?.map (.vst (_sw w) i ·), c4)

@[expose] def _rEntry (cs : List Char) : Entry armIsa.Reg armIsa.VReg
    armIsa.Cond × List Char :=
  let (nl, c1) := _rNat cs
  let (lv, c2) := _rList (fun s => let (sa, s1) := _rSymArg s
    let (lo, s2) := _rLoc s1; (lo.map (sa, ·), s2)) nl c1
  let (np, c3) := _rNat c2
  let (pl, c4) := _rList _rLoc np c3
  let (lz, c5) := _rBools c4; let (pz, c6) := _rBools c5
  ({ live := lv.filterMap id, ploc := pl.filterMap id, liveZ := lz, plocZ := pz }, c6)

@[expose] def _rPre (cs : List Char) : PreStep armIsa.Reg armIsa.VReg
    armIsa.Cond × List Char :=
  let (pk, c1) := _rNat cs
  let (ms, c2) := _rList _rMove (pk / 2) c1
  ({ clearFlags := pk % 2 == 1, moves := ms.filterMap id }, c2)

@[expose] def _rVar (cs : List Char) : VariantHint × List Char :=
  let (t, c1) := _rNat cs
  match t with
  | 0 => (.default, c1) | 1 => (.adcx, c1) | 2 => (.adox, c1)
  | 3 => (.mulxFast, c1) | 4 => (.decInc, c1)
  | _ => let (o, c2) := _rNat c1; (.disp (Int64.ofBitVec (BitVec.ofNat 64 o)), c2)

@[expose] def _decH (chunks : Array String) : armIsa.Hints :=
  let cs := (chunks.foldl (· ++ ·) "").toList
  let (dt, c1) := _rTrieOpt _rLoc cs
  let (et, c2) := _rTrie _rEntry c1
  let (pt, c3) := _rTrie _rPre c2
  let (vt, c4) := _rTrie _rVar c3
  let (el, c5) := _rBTrie c4; let (ij, c6) := _rBTrie c5
  let (dj, c7) := _rBTrie c6; let (dl, c8) := _rBTrie c7
  let (df, c9) := _rBTrie c8; let (mh, c10) := _rBTrie c9
  let (ns, c11) := _rNat c10; let (sn, c12) := _rNat c11
  let (sv, _) := _rList (fun s => let (i, s1) := _rNat s; (_regs[i]?, s1)) sn c12
  { dest := dt, entry := et, pre := pt, variant := vt, elide := el, invertJnz := ij
    deferJnz := dj, deferLea := dl, deadFlags := df, mulHiIps := mh
    nslots := ns, saved := sv.filterMap id }

@[expose] def hint_full_lucky_ord_fid : armIsa.Hints := _decH #[
  "bJ20111213141506170809070A0909070B0C07160C066B4B4B1B2D070C0E372D0E170F0G0E2H0H0I0B0A07",
  "0E3B1A070E0I0I0C070J0J0C070C061707770B0C0E370E06060C061B0B1D0D0E2K0K1D0D0E2K0K1D0D0E2K",
  "0D1B0B0E2D070B0C0E4B0B0E2D070E0C063B0B0E2B4B0B0E2B4B0B0E2B4B0B0E2B170B0C0E3B0B0E2B170E",
  "2E060C06110171070C0E310E0647070E240A0E211B0E16070A0E271C4B0A0E2B07110E060C370727072707",
  "2701070C1E37010EX80010001006G581A2E460C31960100260A2020004781C3G5E460U9A21B701007G581U",
  "9A2E460C31B701007G581U9A2E460C317701064U960C3A2040000981C3Y6GG5E460U9Y5FA22D790201981C",
  "3Y6GG5E460U9Y5FA22D790201AY8D81Y6GG5E460C3U9Y5FA217A0105DC381YBHYUJY6GG5E460U9Y5FYQIA2",
  "YPI0DaW0000DYQIYPI81C3YBHYUJY6GG5E460U9Y5FA217D2100DYQIYPI81C3YBHYUJY6GG5E460U9Y5FA21B",
  "D2106AC381A2YUJY6GG5E460U9Y5F0A0000CC381YBHYUJY6GG5E460U9Y5FYQIA217C0100CC381YBHYUJY6G",
  "G5E460U9Y5FYQIA217C0104EC381YBHYUJY6GG5E460U9Y5FYQIA2ZQ7ZSB0E0001EC381YBHYUJY6GG5E460U",
  "9Y5FYQIA2ZQ7ZSB0E0001EC381YBHYUJY6GG5E460U9Y5FYQIA2ZQ7ZSB0E0001DC381YBHYUJY6GG5E460U9Y",
  "5FYQIA2ZQ70D0003DC381YBHYUJY6GG5E460U9Y5FYQIA2b070D0002AC381A2YUJY6GG5E460U9Y5F17A0100",
  "AC381A2YUJY6GG5E460U9Y5F17A0103BC381A2YUJY6GG5E460U9Y5FbE71BB0101BC381A2YUJY6GG5E460U9",
  "Y5FbE71BB0101BC381A2YUJY6GG5E460U9Y5FbE71BB0101BC381A2YUJY6GG5E460U9Y5FbE71BB0103BC381",
  "A2YUJY6GG5E460U9Y5FcQ71BB01034A2C360U90400004U960C3A211401004U960C3A217401063A260C3113",
  "01004A2C360U92B1402015A2C360U9e0B11501043A260C3271302013A260C317301034A260C3eT11740103",
  "260A21120100260A21120100260A21120101020010iWWuuuuWWZWcWiWWWiWiZWWuWbgrWWWWWucWWiZnmkcX",
  "uucWWWiZmWZWmuacXXmeWWWZWWrgqWWWWWWsWWWWZiWZfy+lmWWWWXXgL0eWnWWWWWaeWfWeXaemWoXWWeWmWW",
  "WWWenWYWaWXWWaWWmWYWWamXWXWWeWYWWmWaWWWXWYWWWWWXWWXYWWWWXWWeWWWWWWXWWeeeW00aWemWWWWoaW",
  "amaWoaeWfWmYaWgWWWWbaemXWYmWmWYWWeWXWYmeWmWqWaWXWWeWYWYnemXeWWWWqYXWnWamYWmWbWWWWWWqnW",
  "aaaW00aWeeeeeWWXWYWaWWWaWaXWWeXWWWaWWWWeYWeaXmmcYWueYWWWaXmYXWWeWYWWmYWWWXWaWWWmWWmWWY",
  "WXWWXaWnWeaYmWWeWWWW00Zp/kl///+hp/s/t+xtd/j+/xp/X////mtklz/ul+//x//l/z/u/d+/+Z/t/z//l/",
  "x/wiklyd///+dvykj/slx+Z/m/////+Y+fpnt/ViWnmWWWXqiWfWeXaeuWoXWaiW+WWWWlenmYWdmXWWaWWmWY",
  "WdWuXWXyWeWYWWmWaWbpnmZuWWWXucZnoWfmaXyWlWWWWWXzXsikeW00000"]
@[expose] def ext_full_lucky_ord_fid : List (SigEntry × Nat) := []

@[expose] def hint_full_lucky_scan : armIsa.Hints := _decH #[
  "a04L2M1N1O101P0QC6170727070E23160703030A030A03070R0R0703000E30130707000C00010C0B20060K",
  "04090D0I00014116010601010A2601012A31010000200020001A0A020C0A000A3A061A0A12000A00000107",
  "0E3717010000030C030B0C032B060K04090D0I0B4316030603030A2603032A31010101210020001A0A0S0E",
  "C001000100B4THUFO5VBMDN8LJP6X0KQ9X11SB0101C4THUFO5VBMDN8LJP6X0KQ9X1X2S0C0005D4TXORHUFO",
  "5VBMDN8LJP6X0KQ9X1X2S0D2003L4TXORHUFO5VBMDN8LJP6X0KQ9X1X2SYIDYJIY47YK0YH9Y23YG4YFK0LfW",
  "W2002K4TXORHUFO5VBMDN8LJP6X0KQ9X1X2SYIDYJIY47YK0YH9Y23YG40KfWW2001G4TXORHUFO5VBMDN8LJP",
  "6X0KQ9X1X2SYIDYJIY470GXWW2004C4THUFO5VBMDN8LJP6X0KQ9X1X2S10C0108C4THUFO5VBMDN8LJP6X0KQ",
  "9X1X2S0C0003L4THUFO5VBMDN8LJP6X0KQ9X1X2SaN7b8Db9IaQ0bABb79aO1b64b5K0LfaW0002K4THUFO5VB",
  "MDN8LJP6X0KQ9X1X2SaN7b8Db9IaQ0bABb79aO1b640KfaW0001G4THUFO5VBMDN8LJP6X0KQ9X1X2SaN7b8Db",
  "9IaQ00GXaW0007040230411231502061N2301V2251B2210aF22500ccWgeucWWYxWWuWWfuWWXWWWWWWWWuuX",
  "fZWuWWhiWXmWXdWWWWbmiX//or90eWWWWWWWWWWWWmaeWWWWWWWWWWWWWWWWaWWWWWWWWYWnWWWWWWWWWWXWma",
  "WWWWWW00aWWWqWWWWWYWWeYaWWYXYWWYWmWXfeXbYmWWWWWeWXWemWWaYaWWeWemeYWYWWWW00YWWWWWWWWWfW",
  "WeWeWWWWWWWWWWWWWeWWWWWWWWXaWWmWmWWWWWWmbWWWWW00Zp//+d/////x/llxt//xzx//u+//yilzru////",
  "//lzz/k///txt//Z/k/lx/x////ViWWXuWWWWWaWmmaeWWaYaWWdXWWZpmYgdWWWWWWmYYWnWWWeaeWWyWnWma",
  "WaWWWW0002B47869AB2CDE"]
@[expose] def ext_full_lucky_scan : List (SigEntry × Nat) :=
  [(("full_lucky_ord_fid", [i64], [i64]), 0),
   (("full_propagate_ignore_hot", [i64, i64], [i64]), 560),
   (("full_analyze_core_m6", [i64], [i64]), 848),
   (("m6_hdr_dr_update", [i64], []), 48),
   (("full_backtrack", [i64, i64], []), 96)]

@[expose] def hint_full_lucky_polar_m7 : armIsa.Hints := _decH #[
  "aH2I0G1H1K1B121F110R3X20707020X2293707020X216021E2706020E0702021207080C0505093J1A0C1A0",
  "C0C0C0J07080C0569090E2X30X41A0T0S090S0C270E240T040D0S0D0C6E231602030B0B0A020404040B0B0",
  "B0B0B340409080908040E4D160B0E09090E0B0E1901091609010B0E1B0B03030303033B0B040804080B0E4",
  "916030E04040E030E1407041A0407030E220000H00100010076I40FU9H7GHFBK24D70200A6I40FU9H7GHFB",
  "KKRJ1DB34D3Aa0301DKRL4MD40FU6I9HBKJ1DBN37GHF0D1002DL4MD40FU6I9HBKKRJ1DBN37GHF12Da0113D",
  "DBJ1L4MDN39H7G6IKR40FUBKHF12De0100EL4MD40FU6I9HBKKRJ1DBN37GHFXA20Ea000CE6I40FU9H7GHFBK",
  "XM2KRJ1DBN3MDL42TSEe0200HL4MD6I40FU9H7GHFBKXM2KRJ1DBN3YD5YDVY0J3TS7HYXW0300IL4MD6I40FU",
  "9H7GHFBKXM2KRJ1DBN3YD5YDVY0JYG72TSIYXW020676I40FU9H7GHFBK3172703002ZI1ZJ7020001AZI1ZJ7",
  "6IZK240FU9H7GHFBK0A000286I40FU9H7GHFBKZK221780202AZJ76IZK29H7GHF40FUBKZS311A0102BZJ76I",
  "ZK29H7GHF40FUBKZS3aI421BB0209AbC140FU6I9HBKZK2bTB7GHF273A0204G2305YS231FY722G0XR22H00a",
  "eWWYuWWZmWWaeWWYuWWZmWWWsWYWWWWXWudWWWWaXkWWWWZWYXxWWWgr90eWXWYWWXYWWWeWXWYWWXYWWWWWWY",
  "mWWeWWgYWWWWWWWWWWWWmeWWWWXeWW00aWWoXaWenWWWaWWoXaWenWWWaXWWeaWaaWbXWWqYnegWWqWWeaamWe",
  "WaWW00eWeXneWWWWWWeWeXneWWYWWWWWWWWWZWZWWWWceWWmXWWavWWWWW00Z//pj+eyt/kj///pj+eyt/kj//",
  "/tz//lt/ptZnz/+pwzlh/+p+lltsXxd/t//VioXtZeWnoWWWioXtZeWnoWWWeYWWmeWieykYWXibYmqWXiXmme",
  "f+auWeWW00023478"]
@[expose] def ext_full_lucky_polar_m7 : List (SigEntry × Nat) := []

@[expose] def hint_full_lucky_late_m7 : armIsa.Hints := _decH #[
  "YF2006100610120X21A0A461A2A2A1L1X11R1P1QC00630160002020A020A020002000201070E3711020207",
  "0C07030C0723060K0B04090D030I4716070607070A2607072A31010101210220001A0A0S000X2B00100010",
  "114T01000114T01000414T101010114T101010264TX9QX7PX1LX3X1X5R1S6010174TX9QX7PX1LX3X1X5RXO",
  "S07000474TX9QX7PX1LX3X1X5RXOS070003G4TX9QX7PX1LX3X1X5RXOSY70Z19Z2DYJ2Z33Z04YH1YVBYUK0G",
  "fa0002F4TX9QX7PX1LX3X1X5RXOSY70Z19Z2DYJ2Z33Z04YH1YVB0Ffa0001B4TX9QX7PX1LX3X1X5RXOSY70Z",
  "19Z2DYJ20BXa0001020410XWWWWWWZZWbaiZWWXjmWcWWayWWWWsW//wrWWWWYemWgWH0YWWWWWWWWWWWWeYaW",
  "WWWWWWWWWaYWWWWWWWWefWWaYWa00XWWWgWWWWWXWWaXYWWWmemWXWXYXWYWWWWWaaamWYnWY40XWWWWWWWWWa",
  "mWYWYWWWWWWYWWWWWWWWWWWWWWW00lyl//Z/////z/ttzx//+/k//ylzxz/x////ltts//uz/xNZmWWyWWWWWY",
  "WeeYaWWXWnWWZmYaYWaWWWWmeefWWdYWa8000747869AB"]
@[expose] def ext_full_lucky_late_m7 : List (SigEntry × Nat) :=
  [(("full_backtrack", [i64, i64], []), 96),
   (("full_propagate_ignore_hot", [i64, i64], [i64]), 560),
   (("full_lucky_polar_m7", [i64], [i64]), 48),
   (("full_lucky_scan", [i64, .bool, .bool], [i64]), 960)]

@[expose] def hints : List armIsa.Hints := [hint_full_lucky_ord_fid, hint_full_lucky_scan,
    hint_full_lucky_polar_m7, hint_full_lucky_late_m7]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("full_propagate_ignore_hot", [i64, i64], [i64]), 560),
   (("full_analyze_core_m6", [i64], [i64]), 848),
   (("m6_hdr_dr_update", [i64], []), 48),
   (("full_backtrack", [i64, i64], []), 96)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Lucky
