module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Lucky

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.r9, Reg64.rdi, Reg64.rbx, Reg64.rbp, Reg64.r12, Reg64.r13, Reg64.r14, Reg64.r15,
  Reg64.rdx, Reg64.rsi, Reg64.rax, Reg64.rcx, Reg64.r8]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.r12), (.gpr Reg64.rsi), (.gpr Reg64.rdx), (.gpr Reg64.rcx), (.gpr Reg64.rbx),
  (.gpr Reg64.r14), (.flag CondCode.nz), (.flag CondCode.nc), (.gpr Reg64.rbp),
  (.gpr Reg64.rax), (.flag CondCode.z), (.gpr Reg64.rdi), (.gpr Reg64.r8), (.flag CondCode.c),
  (.gpr Reg64.r9), (.gpr Reg64.r13), (.gpr Reg64.r15), (.slot 1 .w64), (.slot 0 .w64),
  (.slot 4 .w64), (.slot 3 .w64), (.slot 8 .w64), (.slot 2 .w64), (.slot 5 .w64),
  (.slot 6 .w64), (.slot 7 .w64), (.slot 9 .w64), (.flag CondCode.g), (.flag CondCode.ge)]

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

@[expose] def _rLoc (cs : List Char) : Option (Loc x64Isa.Reg x64Isa.VReg
    x64Isa.Cond) × List Char :=
  let (i, cs1) := _rNat cs; (_locs[i]?, cs1)

@[expose] def _rMove (cs : List Char) : Option (Move x64Isa.Reg x64Isa.VReg
    x64Isa.Cond) × List Char :=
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

@[expose] def _rEntry (cs : List Char) : Entry x64Isa.Reg x64Isa.VReg
    x64Isa.Cond × List Char :=
  let (nl, c1) := _rNat cs
  let (lv, c2) := _rList (fun s => let (sa, s1) := _rSymArg s
    let (lo, s2) := _rLoc s1; (lo.map (sa, ·), s2)) nl c1
  let (np, c3) := _rNat c2
  let (pl, c4) := _rList _rLoc np c3
  let (lz, c5) := _rBools c4; let (pz, c6) := _rBools c5
  ({ live := lv.filterMap id, ploc := pl.filterMap id, liveZ := lz, plocZ := pz }, c6)

@[expose] def _rPre (cs : List Char) : PreStep x64Isa.Reg x64Isa.VReg
    x64Isa.Cond × List Char :=
  let (pk, c1) := _rNat cs
  let (ms, c2) := _rList _rMove (pk / 2) c1
  ({ clearFlags := pk % 2 == 1, moves := ms.filterMap id }, c2)

@[expose] def _rVar (cs : List Char) : VariantHint × List Char :=
  let (t, c1) := _rNat cs
  match t with
  | 0 => (.default, c1) | 1 => (.adcx, c1) | 2 => (.adox, c1)
  | 3 => (.mulxFast, c1) | 4 => (.decInc, c1)
  | _ => let (o, c2) := _rNat c1; (.disp (Int64.ofBitVec (BitVec.ofNat 64 o)), c2)

@[expose] def _decH (chunks : Array String) : x64Isa.Hints :=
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

@[expose] def hint_full_lucky_ord_fid : x64Isa.Hints := _decH #[
  "b8201112131415062708090A0808090B07091607066949491C2909070D392B0D190B0E0D2C0C0F0E0A090D",
  "5A090D0F0F07090G0G07090706AB09070D3B0D0606070649090D2E0E19090D2E0E19090D2E0E19090D2E0B",
  "09070D4E0E0D290B0D070639090D2949090D2949090D2949090D291B09070D3C0C0D2C1B0D2D060706A109",
  "070D310D0641010D3A0D291B0D161A0D29175A0D2B09110D0607390929092909290309071D39030DX80019",
  "001006G581A2E460C31860100260A2020004781C3G5E460U8A21C701007G581U8A2E460C31C701007G581U",
  "8A2E460C31B701064U860C3A2040000981C3Y6HG5E460U8Y5IA22B990201981C3Y6HG5E460U8Y5IA22B990",
  "201AY8B81Y6HG5E460C3U8Y5IA219A0105DC381YBCYUGY6HG5E460U8Y5IYQFA2YPF0D0000DYQFYPF81C3YB",
  "CYUGY6HG5E460U8Y5IA21BD0100DYQFYPF81C3YBCYUGY6HG5E460U8Y5IA21BD0106AC381A2YUGY6HG5E460",
  "U8Y5I0A0000CC381YBCYUGY6HG5E460U8Y5IYQFA21BC0100CC381YBCYUGY6HG5E460U8Y5IYQFA21BC0104D",
  "C381YBCYUGY6HG5E460U8Y5IYQFA2ZQB0D0001DC381YBCYUGY6HG5E460U8Y5IYQFA2ZQB0D0001DC381YBCY",
  "UGY6HG5E460U8Y5IYQFA2ZQB0D0001DC381YBCYUGY6HG5E460U8Y5IYQFA2ZQB0D0003DC381YBCYUGY6HG5E",
  "460U8Y5IYQFA2b0B0D0002AC381A2YUGY6HG5E460U8Y5I1BA0100AC381A2YUGY6HG5E460U8Y5I1BA0103BC",
  "381A2YUGY6HG5E460U8Y5IbEB19B0101BC381A2YUGY6HG5E460U8Y5IbEB19B0101BC381A2YUGY6HG5E460U",
  "8Y5IbEB19B0101BC381A2YUGY6HG5E460U8Y5IbEB19B0103BC381A2YUGY6HG5E460U8Y5IcQB1CB01034A2C",
  "360U80400004U860C3A211401004U860C3A211401063A260C319301004A2C360U82B9402015A2C360U8e0B",
  "19501043A260C3291302013A260C319301034A260C3eT11940103260A21320100260A21320100260A21320",
  "101YS43103010iWWuuuuWWZWkWiXWWiWyZWWuWbgriWWWWucWWiZnmkcXuucWWWiZmWZWmuacXXmkWWWZWWrgr",
  "mWWWWW+WWWWZiWZfy+lmWWWWZXgL0eWnWWWWWaeWfWeXaemWoXWWeWmWWWWWenWYWaWXWWaWWmWYWWamXWXWWe",
  "WYWWmWaWWWXWYWWWWWXWWXYWWWWXWWeWWWWWWXWWeeeW00aWemWWWWoaWamaWoaeWfWmYaWgWWWWbaemXWYmWm",
  "WYWWeWXWYmeWmWqWaWXWWeWYWYnemXeWWWWqYXWnWamYWmWbWWWWWWqnWaaaW00aWeeeeeWWXWYWaWWWaWaXWW",
  "eXWWWaWWWWeYWeaXmmcYWueYWWWaXmYXWWeWYWWmYWWWXWaWWWmWWmWWYWXWWXaWnWeaYmWWeWWWW00Zp/kl//",
  "/+hp/s/t+xtd/j+/xp/X////mtklz/ul+//x//l/z/u/d+/+Z/t/z//l/x/wiklyd///+dvykj/slx+Z/m////",
  "/+Y+fppt/ViWnmWWWXqiWfWeXaeuWoXWaiW+WWWWlenmYWdmXWWaWWmWYWdWuXWXyWeWYWWmWaWbpnmZuWWWXu",
  "cZnoWfmaXyWlWWWWWXzXsiieW00026234567"]
@[expose] def ext_full_lucky_ord_fid : List (SigEntry × Nat) := []

@[expose] def hint_full_lucky_scan : x64Isa.Hints := _decH #[
  "Z745291312111GD6190923030D46002A090A09000900030B1D391B0303171907090C260E01020E0E0E0C0C",
  "560906091A2609092A99095A0A01070A1A3A061A0A11090A09090B1D33130B0909171C070C03260E010202",
  "020E00560C060C1A260C0C2A9B095A0A080DC001900100A44HJFK5LBMDH85JG6I9F18A0101B44HJFK5LBMD",
  "H85JG6I9FX280B0005C44XO0HJFK5LBMDH85JG6I9FX280C0003K44XO0HJFK5LBMDH85JG6I9FX28YINYJOY4",
  "3YKEYH2Y2BYG1YFP0K0002J44XO0HJFK5LBMDH85JG6I9FX28YINYJOY43YKEYH2Y2BYG10J0001F44XO0HJFK",
  "5LBMDH85JG6I9FX28YINYJOY430F0004B44HJFK5LBMDH85JG6I9FX2819B0108B44HJFK5LBMDH85JG6I9FX2",
  "80B0003K44HJFK5LBMDH85JG6I9FX28aN3b8Ob9PaQ9bAEb7NaOBb61b5Q0K0002J44HJFK5LBMDH85JG6I9FX",
  "28aN3b8Ob9PaQ9bAEb7NaOBb610J0001F44HJFK5LBMDH85JG6I9FX28aN3b8Ob9PaQ90F000R020211430838",
  "90205AN834933831B32A32280B22A152292922B8922C3122A4K23700235002360S22C7M2286322B5XT2283",
  "22294K2358023680239092378H22897228522285B2287322860XscjweucaWZwWXmfWfvWWXWWWWmWWcuvtfZ",
  "WumWleWZWoXdaWWidmiX//wr90eWWWWWWWWWWWWmaeWWWWWWWWWWWWWWWWaWWWWWWWWYWnWWWWWWWWWWXWmaWW",
  "WWWW00aWWWqWWWWWYWWeYaWWYXYWWYWmWXfeXbYmWWWWWeWXWemWWaYaWWeWemeYWYWWWW00YWWWWWWWWWfWWe",
  "WWWWWWWWWWWWWWWeWWWWWWWWXaWWmWWWWWWWWmbWWWWW00Zp//+d/////x/llxt//xzx//v+//yilzru//////",
  "lzz/k///txt//d/k/lx/x////ViWWXuWWWWWaWmmaeWWaYaWWcXWWZpmYgdWWWWWWmYYWnWWWeaeWWuWnWmaWa",
  "WWWW000A6234567"]
@[expose] def ext_full_lucky_scan : List (SigEntry × Nat) :=
  [(("full_lucky_ord_fid", [i64], [i64]), 72),
   (("full_propagate_ignore_hot", [i64, i64], [i64]), 696),
   (("full_analyze_core_m6", [i64], [i64]), 1000),
   (("m6_hdr_dr_update", [i64], []), 72),
   (("full_backtrack", [i64, i64], []), 168)]

@[expose] def hint_full_lucky_polar_m7 : x64Isa.Hints := _decH #[
  "a320091F151C131813023D0202090D6E0E090D16091D36090D0209091902070708084G1A071A0707070G02",
  "07073232020D2R0S120E0E020E07220D2B020B040E04076D4609042A090B0B0B31013G0G0B070B070G0D4C",
  "16010D0B0B0D010D230B160B03010D140431013C0C030703070C0D4316010D0B0B0D010D220B1A0B02010D",
  "290909H0019001007604HFL9F7KHMB52B470200A604HFL9F7KHMB5KPJ3DC3B41A0301DKPLBM44HFL609FB5",
  "J3DCN17KHM0D0002DLBM44HFL609FB5KPJ3DCN17KHM19D0103DDCJ3LBM4N19F7K60KP4HFLB5HM19D0100EL",
  "BM44HFL609FB5KPJ3DCN17KHMXA90E000CE604HFL9F7KHMB5XM9KPJ3DCN1M4LB22EE0200GLBM4604HFL9F7",
  "KHMB5XM9KPJ3DCN1XR8Y0G3NO2GXWW0300HLBM4604HFL9F7KHMB5XM9KPJ3DCN1XR8Y0GYFI2NOHXWW020696",
  "04E4HFL9F7KH8HMB53329903002ZI3ZJ2020001CZI3ZJ260ZK94E4HFL9F7KH8HMB50C0002A604E4HFL9F7K",
  "H8HMB5ZK9232A0202DZJ260ZK99F7KH8HM4E4HFCFLB5ZS41GD0102DZJ260ZK99F7KH8HM4E4HFLB5ZS4aIG2",
  "31D0209DbCG4E4HFL609FB5ZK9bTC747KH8HM221D020E04311001C23230238B1437833AYR6180358368023",
  "0842348B2284022050435020622360K4201232T2298422C81XR51auWWYuWWZpmWauWWYuWWZpmZW+WYWWWWX",
  "WudWWWWaXlWWWWdWYX/WWWgr90eWXWYWWXYWWWeWXWYWWXYWWWWWWYmWWeWWgYWWWWWWWWWWWWmeWWWWXeWW00",
  "aWWoXaWenWWWaWWoXaWenWWWaXWWeaWaaWbXWWqYnegWWqWWeaamWeWaWW00eWeXneWWWWWWeWeXneWWYWWWWW",
  "WWWWZmZWWWWceWWmXWWavWWWWW00Z//pj+eyt/kj///pj+eyt/kj///tz//lt/pt/nz/+pwzlh/+p+lltsX/d/",
  "t//VioXtZeWnoWWWioXtZeWnoWWWeYWWmeWieWkYWXibYmqWXiXmmef+WuWeWW00096234567"]
@[expose] def ext_full_lucky_polar_m7 : List (SigEntry × Nat) := []

@[expose] def hint_full_lucky_late_m7 : x64Isa.Hints := _decH #[
  "XT3626390D1A0A461A2A2A191F101312D656032A090A0903090903021D31120303171107010B260C0E050G",
  "0C0C0B0B560106011A2601012A92035A0A081DB00190010114401000114401000414419101011441910102",
  "644X9JX7KX1MX3FX501860101744X9JX7KX1MX3FX50XO8070004744X9JX7KX1MX3FX50XO8070003G44X9JX",
  "7KX1MX3FX50XO8Y79Z1GZ2IYJ3Z3CZ05YH2YVEYUH0G0002F44X9JX7KX1MX3FX50XO8Y79Z1GZ2IYJ3Z3CZ05",
  "YH2YVE0F0001B44X9JX7KX1MX3FX50XO8Y79Z1GZ2IYJ30B000902021YF634833B32AK22829221312294L23",
  "1C0230CS2211M22900XWmWWWWxZczaiZYWXzWWiYeaymWXm+X//wrWWWWYemWkXJ0YWWWWWWWWWWWWeYaWWWWW",
  "WWWWWaYWWWWWWWWefWWaYWa00XWWWgWWWWWXWWaXYWWWmemWXWXYXWYWWWWWaaamWYnWY40XWWWWWWWWWamWYW",
  "WWWWWWWYWWWWWWWWWWWWWWW00ly///Z/////z/ttzx//+/k//y/zxz/x////ltts//uz/xNZWWWyWWWWWYWeeY",
  "aWWXWnWWZWYaYWaWWWWmeefWWdYWa80056234567"]
@[expose] def ext_full_lucky_late_m7 : List (SigEntry × Nat) :=
  [(("full_backtrack", [i64, i64], []), 168),
   (("full_propagate_ignore_hot", [i64, i64], [i64]), 696),
   (("full_lucky_polar_m7", [i64], [i64]), 120),
   (("full_lucky_scan", [i64, .bool, .bool], [i64]), 1144)]

@[expose] def hints : List x64Isa.Hints := [hint_full_lucky_ord_fid, hint_full_lucky_scan,
    hint_full_lucky_polar_m7, hint_full_lucky_late_m7]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("full_propagate_ignore_hot", [i64, i64], [i64]), 696),
   (("full_analyze_core_m6", [i64], [i64]), 1000),
   (("m6_hdr_dr_update", [i64], []), 72),
   (("full_backtrack", [i64, i64], []), 168)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Lucky
