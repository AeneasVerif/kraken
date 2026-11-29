module

public import LeanQbe.T.Main
public import LeanQbe.T.Arm64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Watch

open LeanQbe.T LeanQbe.T.Arm64

@[expose] def _regs : Array armIsa.Reg := #[
  (XRegOrSp.reg (XReg.X5)), (XRegOrSp.reg (XReg.X2)), (XRegOrSp.reg (XReg.X14)),
  (XRegOrSp.reg (XReg.X0)), (XRegOrSp.reg (XReg.X13)), (XRegOrSp.reg (XReg.X1)),
  (XRegOrSp.reg (XReg.X4)), (XRegOrSp.reg (XReg.X3)), (XRegOrSp.reg (XReg.X20)),
  (XRegOrSp.reg (XReg.X22)), (XRegOrSp.reg (XReg.X19)), (XRegOrSp.reg (XReg.X10)),
  (XRegOrSp.reg (XReg.X21)), (XRegOrSp.reg (XReg.X23)), (XRegOrSp.reg (XReg.X24)),
  (XRegOrSp.reg (XReg.X25)), (XRegOrSp.reg (XReg.X7))]
@[expose] def _vregs : Array armIsa.VReg := #[]
@[expose] def _conds : Array armIsa.Cond := #[]
@[expose] def _locs : Array (Loc armIsa.Reg armIsa.VReg armIsa.Cond) := #[
  (.gpr (XRegOrSp.reg (XReg.X6))), (.gpr (XRegOrSp.reg (XReg.X4))),
  (.flag LeanQbe.T.Arm64.ArmCond.ls), (.gpr (XRegOrSp.reg (XReg.X2))),
  (.gpr (XRegOrSp.reg (XReg.X7))), (.flag LeanQbe.T.Arm64.ArmCond.hi),
  (.flag LeanQbe.T.Arm64.ArmCond.cc), (.gpr (XRegOrSp.reg (XReg.X0))),
  (.gpr (XRegOrSp.reg (XReg.X1))), (.gpr (XRegOrSp.reg (XReg.X3))),
  (.gpr (XRegOrSp.reg (XReg.X5))), (.gpr (XRegOrSp.reg (XReg.X12))),
  (.flag LeanQbe.T.Arm64.ArmCond.ne), (.gpr (XRegOrSp.reg (XReg.X8))),
  (.flag LeanQbe.T.Arm64.ArmCond.cs), (.gpr (XRegOrSp.reg (XReg.X9))),
  (.gpr (XRegOrSp.reg (XReg.X10))), (.gpr (XRegOrSp.reg (XReg.X11))),
  (.gpr (XRegOrSp.reg (XReg.X13))), (.flag LeanQbe.T.Arm64.ArmCond.eq),
  (.gpr (XRegOrSp.reg (XReg.X14))), (.gpr (XRegOrSp.reg (XReg.X22))),
  (.gpr (XRegOrSp.reg (XReg.X23))), (.gpr (XRegOrSp.reg (XReg.X21))),
  (.gpr (XRegOrSp.reg (XReg.X24))), (.gpr (XRegOrSp.reg (XReg.X25))),
  (.gpr (XRegOrSp.reg (XReg.X20))), (.slot 2 .w64), (.slot 1 .w64),
  (.gpr (XRegOrSp.reg (XReg.X19))), (.gpr (XRegOrSp.reg (XReg.X15))),
  (.flag LeanQbe.T.Arm64.ArmCond.gt)]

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

@[expose] def hint_full_wsort_sift : armIsa.Hints := _decH #[
  "V400102530303030304030520000000000006030441010000000002200001023000000003475879301A303",
  "014475879DA23440221020010ZWZWWuWc00YWW00aWeWWWXWW40XXvWkeZo00dp/l/p/y//JiWmWiWZWWC0000"]
@[expose] def ext_full_wsort_sift : List (SigEntry × Nat) := []

@[expose] def hint_full_wstack_radix_sort_m6 : armIsa.Hints := _decH #[
  "b86B100C1000700D0E0630060E0C3D0D0D0D0D0D0D0D0D2F0F3D0D0D0D0D0D0D0D0D2F0F3D0D0D0D0D0D0D",
  "0D0D2F0F3D0D0D0D0D0D0D0D0D2F0F000D0E053D0D0D0D0D0D0D0D0D2F0F00054F0F0G0D00060E0C3D0D0F",
  "0F0F0F0F0F0F2G0G0H0H5D0D0F0F0F0F0F0F0F2G0G0H0H5D0D0F0F0F0F0F0F0F2G0G0H0H5D0D0F0F0F0F0F",
  "0F0F2G0G0H0H200D0E053D0D0F0F0F0F0F0F0F2G0G0H0H20050E0C4D4D4D4D000D0E054D00050406G00000",
  "000781AB794758639A147010188179B44758AB639A080000881AB79B44758639A1080100881AB79B447586",
  "39A1D80103881AB7963B447589A08000088179B44758AB639A108010088179B44758AB639A1080106881AB",
  "6379B447589A080000881AB7963B447589A20D8020189AB4815863AB7947080000881AB6379B447589A108",
  "0100881AB6379B447589A1080106881AB794758639AB408000089AB4815863AB7947108010089AB4815863",
  "AB794710801000yWXy+ldWWWucWZWWucWZsXmWzmiWdiZWXmWWWuWiWcWWiWdZWXuuWkcWZWWWuWbgrW00mmWe",
  "WWWWWWYeWWWWYWWWWWWWWWWWWWWWWWWWXaWWmWWWaWWWWWWWWWWWWWWWYeWmWWWWG0eeWbWWWWWXeaWWWWXeWW",
  "WWWWWWWWWWWWWWWWqYWWeWWWYmWWWWWWWWWWWWWXeaWgWWWW80maYXWWWWfYvvWafYvvoeskiobppaniymWWWe",
  "WbpoWebppXiyuhdcYvvWWWeXWWWa40ddd/m/////ylp////yd/////////////////+dv//d///ul/////////",
  "////ylp/X////FuuWlWWWWWZmiWWWWZuWWWWWWWWWWWWWWWWWXucWWuWWWdmWWWWWWWWWWWWWZmiW+WWWWG000", "0"]
@[expose] def ext_full_wstack_radix_sort_m6 : List (SigEntry × Nat) := []

@[expose] def hint_full_wstack_defrag_m6 : armIsa.Hints := _decH #[
  "aQ27061G0G171I180C60000009093F0J05000D060A240143053J0E0903100002190309000E040C140A0002",
  "0C53030303030309052A0A0A0A0A0A0609034A0A0000000002230A00020C0C0D0C13290653030303030403",
  "0520000000000006030449090000000002200009020D0C03030909030309090C43030H0H0H0F0F34040C0D",
  "0D0F0F0C0C030E190309002020290A030E1503430A05030G0B05J0000000144KEIC7G831AD403005G8C74K",
  "EIAG513A4D505016G8C74KEIAGK341A4D604035EIC7G84KXH10500045G8EIC74KXH10500005XH1G8EIC74K",
  "14501016Y54XH1G8EIC74K3A0D603027Y54XH1G8EIC74KYCD293702255G8XH1C7EI4K1D501016G8XH1C7EI",
  "4KZND0600006G8XH1C7EI4KZND309A603017G8XH1C7EI4KZNDZVA2347022414K1G101005EIC7G84KXH12GB",
  "502018EIC7G84KXH1bIBbHGc04080001BEIC7G84KXH1bIBbHGc04bPHc3Dc5F1AB0100BEIC7G84KXH1bIBbH",
  "Gc04bPHc3Dc5F1AB0100BEIC7G84KXH1bIBbHGc04bPHc3Dc5F1AB010502023cEA3343133053423260A2432",
  "312502242624A3343133053423260A2432312502242620oYWWWyWWciuWWWWZmZWWWWWWcWcWXmWiWuWWWXmX",
  "mWiWZWWWWeeWWWiWkWaYqH0aWmWaeWWWWWWXWWWWWWXWWWWWWWaWWWWWnaWWWWWXWWamWWWWmaWWWWWWWW00YW",
  "eWYaWWWWmgWmWWYWWWmeWmWWWYWWeWeeoWaWWWWmWYeYeYWfYWWXWWWeW40YWWWWWWqXnfWYneWWYZoWymdaWe",
  "WWWWmymdaXvWWWaXWWWWaWcaWWW00d//v/d/xp///+lZ+///x//+ld+//d/v//l/lkv/t/v/+l/xdxZx/jv/zr",
  "///l/NcWuWaiWWWXmyXWWWaWWXmuXWWuWcWWmWmncWeWcWXmWauayaWocWYgWWWmW80050"]
@[expose] def ext_full_wstack_defrag_m6 : List (SigEntry × Nat) :=
  [(("full_wstack_radix_sort_m6", [i64, i64, i64, i64, i64, i64], []), 0)]

@[expose] def hint_full_watch_push_slow_m6 : armIsa.Hints := _decH #[
  "a65L17070E0C0C170J170J17270E0711010E170711010E2M1N1O0P0P0P01013F0F0Q0J0J170705170C170O",
  "052J380Q07180J08022J3F0F0Q081A02280J0J380J0J3F0F1702070J0G0G07060G170705170C07070F0F27",
  "0O05070G05480D0D0B0B0C0E0C1A000A0H2H2H2H0A000E05470A05072J3Q05070E05130373010E05330507",
  "07170303030GM0017001017797R8Q636S4T9L07YV0027797R8Q636S4T9L187YV1027797R8Q636S4T9L187Y",
  "V1008797R8Q636S4T9LO808YV003G4TXPQXAM9LXOF797RXCN8Q636SXHPXJ1XEOXNFX880GrxQ002C4TXPQ8Q",
  "XAM9LXHP797RXCN636SXEO0CXsM00374TXPQY478QXAM9LXHP07XA001F797RXCN8Q636S4TXPQXEOXAM9LXHP",
  "XJ1XOFXNF0FzbR001G797RXCNYF78Q636S4TXPQXEOXAM9LXHPXJ1XOFXNF0GXwhJ00264TXPQYF7XAM9LXOF0",
  "6XI003C4TXPQXAM9LXOF797RXCNYF78Q636S0CZpQ00254TXPQXAM9LXOF05Q002B797RXCN8Q636SXPQ4TXAM",
  "9LXHP3BFGBpR301D797RXCN8Q636SXPQ4TXAM9LXHPZRGXEO2BFDpR202F4TaHGaJ8aGFXAM9LXHPaLDXPQ797",
  "RXCN8Q636S0Fzm0000G797RXCN8Q636SaGFaJ8aNBaLDaHGXPQ4TXAM9LXHP1AGXR100G797RXCN8Q636SaGFa",
  "J8aNBaLDaHGXPQ4TXAM9LXHP14GXR10694TaHGaJ8aGFXAM9LXHPaLDXPQ09000184TaHGaJ8aGFbRQXAM9LXH",
  "P08000094TaHGaJ8aGFbRQXAM9LXHPaLD139010094TaHGaJ8aGFbRQXAM9LXHPaLD19901050A32731108609",
  "50A3XI4272211X34272211ZG230B462722112B00mWiWYrgmWWZmuWkWWiiiWWWXWWWXWmWXWyWZmcYWZmuWmW",
  "ZmueYXWXuYqWoWeeaeeW20aWeWWWWWYWaWmWaWWWWWWaWWWWeeWWeWXWWXWmWWaYaYWWaWWmmfWWWWeWWWWWYW",
  "a00YWbWWWWYnWYWeWYmWWWWYoWYWWaaWWaWWmeameWWYXYWWWYYWeeamWWWaWYXWXXWoG0cWWaWmWWYWeXmeWW",
  "WeWWWWWWqWmWWYWmWaiWXmYWWnmemWWXmfWWaWWumWWWWWWWWWW80///v/m////uj/x/d/ul////uh/ud/tpol",
  "t/+/ls/Z//xyx///xv/lds////t/xz/zz+gVcWlWWWWdoWaWuWdmWWWWdqWduWeijmeWXWmfWyWWaZaWWWacWm",
  "ufWWWWeWaYWYYXr00037A8C9DEF"]
@[expose] def ext_full_watch_push_slow_m6 : List (SigEntry × Nat) :=
  [(("full_wstack_defrag_m6", [i64], []), 48)]

@[expose] def hint_full_watch_push_m6 : armIsa.Hints := _decH #[
  "XK581A0A0E0C0C011A140C16000D0610000D061G1D1F0G0G00003H0H000C04022J33010G0E2G0J0J3G0J0J",
  "3H1802080J04022J3H01A001700101681796347589806XN0025475863798105U001981IAG179634758K498",
  "09gT000981IAG179634758K49809gT005747G1IA81X3D98X7G07XA001D47G1XF0X3D9881XDH79X5F6358K4",
  "IA0DXtI002A47G1X3D9881XDH79X5FXF0630ApQ002647G1X3D9881XDH06XQ004747G1XF0X3D9881XDH07ZI",
  "0000kZWWXXuWdWiWWycWZmgWYWWYmW20mWWWWWWXWWXWmWWWWWWeWWa00eaeaWXWmfWmWWmfWWWXWaaeWoG0cX",
  "YWWWuWZWaeWiYafnWWWWWWWW80///lplt/z+/j+l/+/a///z/ttl+gVmimeWYXWoXmWXWxWWWYWeemXr00000"]
@[expose] def ext_full_watch_push_m6 : List (SigEntry × Nat) :=
  [(("full_watch_push_slow_m6", [i64, i32, i32, i32, i32], [.bool]), 144)]

@[expose] def hint_full_wstack_defrag : armIsa.Hints := _decH #["000000000000300000"]
@[expose] def ext_full_wstack_defrag : List (SigEntry × Nat) :=
  [(("full_wstack_defrag_m6", [i64], []), 48)]

@[expose] def hint_full_watch_push : armIsa.Hints := _decH #[
  "XK581A0A0E0C0C011A140C16000D0610000D061G1D1F0G0G00003H0H000C04022J33010G0E2G0J0J3G0J0J",
  "3H1802080J04022J3H01A001700101681796347589806XN0025475863798105U001981IAG179634758K498",
  "09gT000981IAG179634758K49809gT005747G1IA81X3D98X7G07XA001D47G1XF0X3D9881XDH79X5F6358K4",
  "IA0DXtI002A47G1X3D9881XDH79X5FXF0630ApQ002647G1X3D9881XDH06XQ004747G1XF0X3D9881XDH07ZI",
  "0000kZWWXXuWdWiWWycWZmgWYWWYmW20mWWWWWWXWWXWmWWWWWWeWWa00eaeaWXWmfWmWWmfWWWXWaaeWoG0cX",
  "YWWWuWZWaeWiYafnWWWWWWWW80///lplt/z+/j+l/+/a///z/ttl+gVmimeWYXWoXmWXWxWWWYWeemXr00000"]
@[expose] def ext_full_watch_push : List (SigEntry × Nat) :=
  [(("full_watch_push_slow_m6", [i64, i32, i32, i32, i32], [.bool]), 144)]

@[expose] def hint_full_watch_pop_c0 : armIsa.Hints := _decH #[
  "X53819090E1F1109090904043A0A030J050910050D040105090E05190979000E0539050D18034000000045",
  "47Q3DF78X1D050000747Q3DF78X1DPAX311970100747Q3DF78X1DPAX3114701000XWZWWrgqWWWYWdWg20XW",
  "YWWWWWWmWWWWW00mXeWWWWqeegWWWG0XWaWWWmYYWWZYW80//+lyd///+ZlZZ//+VXmZuWWWXymyyWWX00000"]
@[expose] def ext_full_watch_pop_c0 : List (SigEntry × Nat) := []

@[expose] def hint_full_unwatch_large : armIsa.Hints := _decH #[
  "XO3819090E1C1G1901010100003H0H060F00024A0J010A0A0102031C05430301240E310100000D1A130A0E",
  "210E04040A0A000325416H0H18087000000038H9TF47FG78RHU063118a01036H9TF47FG78RH21360202647",
  "FG78RHH9TF243602006H9TF47FG78RH341360302647FG78RHH9TF21360201647FG78RHH9TF0600000YZtZu",
  "WWWXaWWZuYWWkWXuYo20YWXXWWWWWYeaWWWWWWW00XWWmmWWeWXaYXWaeWWaG0fpXeWqWWWqWXeWWucWWumW80",
  "/////z/+kl//d/ztvz/tl//sVYWXnmWWuWYecYWemWWf00000"]
@[expose] def ext_full_unwatch_large : List (SigEntry × Nat) := []

@[expose] def hint_full_has_bin : armIsa.Hints := _decH #[
  "X14909080203020J090J191A474102010801070707070731010105391C07090J071530017001043X18KAXD",
  "117311013X18KAXD117311000XiWyWZxwmW10aWWWWWWWWWWW00YYYWeWWWWWaqG0aYigXvuWW00/xvx/l/+l/",
  "/mWVacaWmWXmWWl/00000"]
@[expose] def ext_full_has_bin : List (SigEntry × Nat) := []

@[expose] def hint_full_delete_bin_side : armIsa.Hints := _decH #[
  "XC3813030E1D190303030A0A3F0F0J010530031C050A0A000J15150A0E056A3A3A3A030A0E056A03053F0F",
  "1808700000002647DD78PFF9R11360100747DD78PFF9R1641A7Y0101747DD78PFF9R1641A7Y0103647DD78",
  "PFF9R1060000647DD78PFF9R11360100647DD78PFF9R11360101020G10ekWlmWdddduWWWWYiWdWg20eWXWW",
  "WWWWWemWWWWWWW00aWWqWWWWWgaemaWfWWWG0XcWbmYZZZYuXWWXWaWZYW80X///p/+Z/////Xtkit/j//+ViW",
  "XyWWWWW+enpeWoWWX00000"]
@[expose] def ext_full_delete_bin_side : List (SigEntry × Nat) := []

@[expose] def hint_full_delete_binary : armIsa.Hints := _decH #[
  "ZA3819090E1D1109090909093F0F0J0A0534001C05090905040J0515090E056030303009000E056009053F",
  "0F19090319090E1D1109090909093F0F0J0A0534001C05090905040J0515090E056030303009000E056009",
  "053F0F190919013A0A1C080A0831011C0301180C08D00000000347635803600284763DD78PFF1RA58108a2",
  "10084763DD78PFF1RA58198a21058476358DD78PFF1RA08600084763DD78PFF1RA58198a210084763DD78P",
  "FF1RA58198a210634763580360028476358YUDYO3ZAFZ01ZCA10861008476358YUDYO3ZAFZ01ZCA1986105",
  "8476358YUDYO3ZAFZ01ZCA0860008476358YUDYO3ZAFZ01ZCA19861008476358YUDYO3ZAFZ01ZCA1986100",
  "0efuaymadWduWZpppyWWWWWfmWyXeeXXuX+WWyyy/WWWWWYiWdWg20YWWWWWWWWaWWmWWWWWWaaXWWWWWWWWWW",
  "XWWaWWWWWWXXWeWWWWWW00XWWWWWWWWYWWgWWWWWbYYmmmXaWWYWWWWmWYmWWWWXemqaaWfWWWG0yWkWWpWYuX",
  "XnnniWmWWaWmWieXWWauWsWeiiihWaWWXWaWZYW80Zz+//l////v//X/////mxwkY/zt//x///+l/ul////yc+",
  "pmt/j//+VYXWWmWWWWcWW+WWWWWlabnzWYeWWaWWWXmWdmWWWWZvXileWoWWX00000"]
@[expose] def ext_full_delete_binary : List (SigEntry × Nat) := []

@[expose] def hint_full_prioritize_binaries_m6 : armIsa.Hints := _decH #[
  "XH2H0H1G10131B0C2707070A0A34040E06040551081C0505280759052A052A0A0C0E0C1808114141410708",
  "0E054807051F057001D001005FB9G7HB0D32DF502016FB9G7HB0D3IF1D601027HDFB9G7HIFD3B02A970200",
  "8HDFB9G7HIFB0V4D337A9803069HDFB9G7HIFXS9XUAD3B017901009HDFB9G7HIFXS9XUAD3B017901000kWW",
  "+ldoWWWXmdiuWpWWdWWr90meWaWWWWWWXWmYWWXWWWYWWWW00eaWYmWWWWWqmeXWWWrWYfWWYW00eeaYWWWaWm",
  "ZaeWXWWZYWW00ddp/ul////+Y/lydi+b/xb//x/VuiWdmWWWWXzWmZupXwWawWWaW00000"]
@[expose] def ext_full_prioritize_binaries_m6 : List (SigEntry × Nat) := []

@[expose] def hint_full_sort_bin_watches_fid : armIsa.Hints := _decH #["000000000000100000"]
@[expose] def ext_full_sort_bin_watches_fid : List (SigEntry × Nat) := []

@[expose] def hint_full_has_ternary : armIsa.Hints := _decH #[
  "YE5F210C1A0A114B0305100C4005040B29051A0C4A05040B2J0U000C000U1I100A0A0A0107070B0B15210A",
  "1C02210K012A3G1C06010G0G055701240V0J050A0E0J040J0H040J0H040J0D050D052J0J60017001017I14",
  "76379589FGA24B7S23267963589FI1472AB672338XV0XTIY7BXRU7963589F1K8ZG1059YKKXV0XTIY7BXRU7",
  "963589F2AD9d0200AYKKXV0XTIY7BZ2GXRU7963589F3AD1Ak03000vmWbxZXcWWbWWZumWlYXzaD0aXWmWWYW",
  "WWWWWWWWmWWWWWWaWWWmWW00oWmfWXXgWXXeWWgWeWWWeWYYWWeeWX00emeWvXWYXZmWWXuWWdWWyW00/+x+/j",
  "aqzZ/zzl//h/l//nklxxv/ll/zVXaXWoxhYyWYYmWWqWmWWknmaacWmmWY00000"]
@[expose] def ext_full_has_ternary : List (SigEntry × Nat) := []

@[expose] def hints : List armIsa.Hints := [hint_full_wsort_sift,
    hint_full_wstack_radix_sort_m6, hint_full_wstack_defrag_m6, hint_full_watch_push_slow_m6,
    hint_full_watch_push_m6, hint_full_wstack_defrag, hint_full_watch_push,
    hint_full_watch_pop_c0, hint_full_unwatch_large, hint_full_has_bin,
    hint_full_delete_bin_side, hint_full_delete_binary, hint_full_prioritize_binaries_m6,
    hint_full_sort_bin_watches_fid, hint_full_has_ternary]

@[expose] def ext : List (SigEntry × Nat) := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Watch
