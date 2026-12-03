module

public import LeanQbe.T.Main
public import LeanQbe.T.Amd64.Isa

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Backbone

open LeanQbe.T LeanQbe.T.Amd64

@[expose] def _regs : Array x64Isa.Reg := #[
  Reg64.rbx, Reg64.rbp, Reg64.rsi, Reg64.r14, Reg64.rdx, Reg64.rdi, Reg64.r9, Reg64.rcx,
  Reg64.rax, Reg64.r12, Reg64.r13, Reg64.r15, Reg64.r8]
@[expose] def _vregs : Array x64Isa.VReg := #[]
@[expose] def _conds : Array x64Isa.Cond := #[]
@[expose] def _locs : Array (Loc x64Isa.Reg x64Isa.VReg x64Isa.Cond) := #[
  (.gpr Reg64.rdx), (.gpr Reg64.rcx), (.gpr Reg64.rsi), (.gpr Reg64.r8), (.flag CondCode.nz),
  (.gpr Reg64.rax), (.flag CondCode.c), (.gpr Reg64.rbp), (.flag CondCode.z), (.gpr Reg64.rbx),
  (.gpr Reg64.rdi), (.gpr Reg64.r9), (.flag CondCode.nc), (.gpr Reg64.r12), (.gpr Reg64.r15),
  (.gpr Reg64.r13), (.flag CondCode.l), (.slot 1 .w64), (.slot 3 .w64), (.gpr Reg64.r14),
  (.slot 6 .w64), (.slot 7 .w64), (.slot 5 .w64), (.slot 2 .w64), (.slot 0 .w64),
  (.slot 4 .w64), (.flag CondCode.g), (.slot 10 .w64), (.slot 8 .w64), (.slot 12 .w64),
  (.slot 11 .w64), (.slot 9 .w64)]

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
  | 3 => (.mulxFast, c1) | 4 => (.decInc, c1) | 6 => (.noFlags, c1)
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

@[expose] def hint_kissat_schedule_backbone_candidates : x64Isa.Hints := _decH #[
  "XD2011121304740506072805061409270A4409050627070A050624046405060928050618290A3805062909",
  "0A05067001A001004C38160A22A9402004C38160A23A95403056C38160A2G5O72A96020401A001014C3816",
  "0A22A5402056C38160A2XP5Y191A601004X86G6X96F6iWuieXmXyWWXmXmueXmXyYL0XWWmWXXWXWWYaWYWWW",
  "XWXWWW00mWfWWmoWoWfYWXYWWmoWoWe00aWWaWWWWaWWWmWWeWWWWaW00+l/b/++h+h/jv/yx/++h+h/lV0000",
  "201"]
@[expose] def ext_kissat_schedule_backbone_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_keep_backbone_candidates : x64Isa.Hints := _decH #[
  "Y3351004520A5401060B14021402030106280804040C330B3A1413020A0A330B3A1413020A0A330B3A1413",
  "020A0A330B3A1413020A0A010A0C163A0332141A0B02020106B00000000375905923B30200359759033B13",
  "03073759059113010037590591130100375905911301024759059XB10400014759059XB10400014759059X",
  "B10400014759059XB10400034759059ZG1040001020021U51YbvmWWahpmahpmahpmahpWWWWfWZyu50XWWmW",
  "YaWXWWWXWWWXWWWXWWWmWmWYWWW00mWeWXYWWmWWWmWWWmWWWmWYgqeWXaWWG0umXWWXnmWXnmWXnmWXnWWWXW",
  "WWie00Z+l/l/zv/+///+///+///+//vedaxyt/+V000010"]
@[expose] def ext_kissat_keep_backbone_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backbone_backtrack : x64Isa.Hints := _decH #[
  "E4B111506132525250623252525062000000015604A52A18B15501000XXpiYZcueL0mWWWWWWa00eWWWmWWY",
  "00naWXYeW00/l//+///xV00000"]
@[expose] def ext_kissat_backbone_backtrack : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backbone_propagate : x64Isa.Hints := _decH #[
  "XO4D0D171511101A131E2B76250205003F0F320202050506311805010106062G0806100606002040460506",
  "15050505010E0E15050505010E0E5001500100BJAJHHI496JFKQLDMB79DL32E2B0201349VEXDF1530100EX",
  "6NJAJHHI496JFKQLDMB79DL3VEXDF15E0100HX6NJAJHHI49VEXDFXJ26JX8OXLPFKQLDMB79DL315HXW01090",
  "4034005NA37631533436735872273B232254348304XC42672551425426632253722400joyuWeWuWYuWkkZX",
  "ljgr90XWYWWWWeXWXWWWWWWWaWWWW00mXWWWWbWrWqaWmWWWYWWWW00eunmWWWmaeWWWWWWeXcaXWWWWW00Zx/",
  "t+lz////r+n+nt+////x////V00086019A3B"]
@[expose] def ext_kissat_backbone_propagate : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backbone_analyze : x64Isa.Hints := _decH #[
  "X1551A1B111307480D4808350612250538200818000005340616263505231600000050010001136H349F1D",
  "BI7OD106XG1107H349F1I7ODBADB157O1007H349F1I7ODBADB157O1074XU049F1DB1341101020050YiueWW",
  "XuaikiXgZu+gL0eWWWeXWWWWWWWWWWWW00aWWmaWoWfWmWaWqXWW00aeWWWWeWaWaWWWmaW00d/p/+/t+x/j+/",
  "/t+tz//V00003019"]
@[expose] def ext_kissat_backbone_analyze : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backbone_round : x64Isa.Hints := _decH #[
  "YT4B15051J111A1317171D64440F05062D0E3Q0G01010605253135211A150301061A2A2A21060801062A4G",
  "08060D16060A1A333116200606200544062006055401011646600501061500010612212121061441003Q25",
  "0602540101161101B088B8H49525ON7LIDJ4P01380400E525OLIN7FK498B8H6RJSHLDJPTBU3P01E0307KX1",
  "PXCE525OLIN7FK498B8H6RJSHLDJX20XBDPTBUY6VXIM0KXWW0000NX1PXCE525OLIN7FK498B8H6RJSHLDJX2",
  "0XBDPTBUY6VXIMX6FY83Y7511NXWW0103KX20XCE8B8H49525ON7LIFK6RJSHLDJPTBUYO1XI5XIMY6V1PKYWW",
  "010E8aM3498B8HaJPLIN7DJ1A80100A8B8H49525ON7aM3aJPLIDJ251A02027b2A49aJPaM3LIN7DJ070000B",
  "b2AaM3498B8Hb40b35aJPLIN7DJ11B0102349aJPaM31530101849aJPaM3b2ALBLIN7DJ2058020X10430200",
  "512316D23319C3C938C3753673B83A404180348041A034AL2357D225612277222882232452261123984622",
  "026124206220261242H22853425B2C44229C12345K225972286122C7222582232416242261220022201424",
  "226104242261922201424226104242261A2276N22531XV6eWn+WiyuYWvsWWWlWXZyWuZuiWZWWjdaWeWkcWW",
  "cjmWYmjdcWWyuWm/rgr50aWWaWWWWeWWWWmWWeWWeXWWWnWWWWWWWWWWWoYWWWWWWWWWWWWYYWWWWW00YWWYXW",
  "WmaWWXWeWYaWWaWqWWemXWWWWYmgmWfXWWWeWWWWWYbWXXXWWWW00cWaaeWWeoWWWbWWWiWeWuaWXWWaXYWWWY",
  "YWWYamWWWaXYWWaeWWWWWW00X/xx/xz/+/t//z/d/xtt/t+t//k/z////w/e//jz///l/////vn/zzz////V00",
  "0D6019A3B"]
@[expose] def ext_kissat_backbone_round : List (SigEntry × Nat) :=
  [(("kissat_backbone_propagate", [i64, i64, .bool], [.bool]), 120),
   (("kissat_backbone_analyze", [i64, i32, i32, i64], [i32]), 24)]

@[expose] def hint_kissat_binary_clauses_backbone : x64Isa.Hints := _decH #[
  "X8443528080818084F241A1101010A05050A2415010144341418141D150D04023C32370618180811069001",
  "E00100249570200065MJ49CHPFLI1A501016MJ49CHPFLIX210600012CH492JE202005CH49PFLIXDP32EO50",
  "3058CH49XTJPFLIXDPXLOY051E801018CH49XTJPFLIXDPXLOY0N1E80100AXKECH49XTJPFLIXDPXLOY0NY1D",
  "17A010L04012005J23185233802038X4634718030832281522815228152281220387232822281E2281I228",
  "1222812228162307122812228112281122810iXmiWXWaYXWXyXcWXcqWWcy30XWWWWaWeWWemWmeaYWWWWWWW",
  "WWWWW80mWXfYWWXWWeWeaYXYWWeWWeWgbeW40mWWWWWWWWWWWWmWWWWWWW00Z//+l/yjv//z//l/ltxzx//l//",
  "l/Zrl/N00056019A3B"]
@[expose] def ext_kissat_binary_clauses_backbone : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_search_propagate", [i64], [i64]), 1016),
   (("kissat_prioritize_binaries", [i64], [.bool]), 56),
   (("kissat_schedule_backbone_candidates", [i64], [i64]), 24),
   (("kissat_keep_backbone_candidates", [i64, i64], []), 8),
   (("kissat_backbone_round", [i64, i64, .bool], [i64]), 280),
   (("kissat_assign_unit", [i64, i32], [.bool]), 280)]

@[expose] def hints : List x64Isa.Hints := [hint_kissat_schedule_backbone_candidates,
    hint_kissat_keep_backbone_candidates, hint_kissat_backbone_backtrack,
    hint_kissat_backbone_propagate, hint_kissat_backbone_analyze, hint_kissat_backbone_round,
    hint_kissat_binary_clauses_backbone]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_search_propagate", [i64], [i64]), 1016),
   (("kissat_prioritize_binaries", [i64], [.bool]), 56),
   (("kissat_assign_unit", [i64, i32], [.bool]), 280)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Backbone
