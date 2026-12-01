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
  (.gpr Reg64.rsi), (.gpr Reg64.rdx), (.gpr Reg64.r8), (.gpr Reg64.rdi), (.flag CondCode.nz),
  (.gpr Reg64.rax), (.flag CondCode.c), (.gpr Reg64.rbp), (.flag CondCode.z), (.gpr Reg64.rbx),
  (.gpr Reg64.r9), (.gpr Reg64.rcx), (.flag CondCode.nc), (.gpr Reg64.r12), (.gpr Reg64.r15),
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
  "XD20111213047405060728050614092A0B4409050627070B05062404640B0609280B06182A05380B062909",
  "050B06604C38160A2259402004C38160A23B95403056C38160A2G5O72B960204015001014C38160A225B40",
  "2056C38160A2XPBY1915601000iWuieXmXyWWXmXmueXmXyYL0XWWmWXXWXWWYaWYWWWXWXWWW00mWfWWmoWoW",
  "fYWXYWWmoWoWe00aWWaWWWWaWWWmWWeWWWWaW00kl/b/++h+h/jv/yx/++h+h/lV0000201"]
@[expose] def ext_kissat_schedule_backbone_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_keep_backbone_candidates : x64Isa.Hints := _decH #[
  "Y33511045003540B060A14001400020B06280804040C320A331412000303320A331412000303320A331412",
  "000303320A3314120003030B030C1633023014130A00000B06B00000000375915922A30200359759132AB3",
  "030737591591B3010037591591B3010037591591B301024759159XBB0400014759159XBB0400014759159X",
  "BB0400014759159XBB0400034759159ZGB040001020021U51YbvmWWahpmahpmahpmahpWWWWfWZyu50XWWmW",
  "YaWXWWWXWWWXWWWXWWWmWmWYWWW00mWeWXYWWmWWWmWWWmWWWmWYgqeWXaWWG0umXWWXnmWXnmWXnmWXnWWWXW",
  "WWie00Z+l/l/zv/+///+///+///+//vedaxyt/+V000010"]
@[expose] def ext_kissat_keep_backbone_candidates : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backbone_backtrack : x64Isa.Hints := _decH #[
  "E4A1B1506122525250622252525062000000015614350AB8A15501000XXpiYZcueL0mWWWWWWa00eWWWmWWY",
  "00naWXYeW00/l//+///xV00000"]
@[expose] def ext_kissat_backbone_backtrack : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backbone_propagate : x64Isa.Hints := _decH #[
  "XO4D0D17151B1113121E2A76250005013F0F3000000505063B18050B0B06062G0806110606012141460506",
  "150505050B0E0E150505050B0E0E5001500100BJ3JHHI496JFKQLDMB79DL22E0B0201349VEXDF1530100EX",
  "6NJ3JHHI496JFKQLDMB79DL2VEXDF15E0100HX6NJ3JHHI49VEXDFXJ06JX8OXLPFKQLDMB79DL215HXW01090",
  "4034005NA37631533436735872273B232254348304XC42672551425426632253722400joyuWeWuWYuWkkZX",
  "ljgr90XWYWWWWeXWXWWWWWWWaWWWW00mXWWWWbWrWqaWmWWWYWWWW00eunmWWWmaeWWWWWWeXcaXWWWWW00Zx/",
  "t+lz////r+n+nt+////x////V00086019A3B"]
@[expose] def ext_kissat_backbone_propagate : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backbone_analyze : x64Isa.Hints := _decH #[
  "X155131A1B1207480D4808350610250538210818010105340616263505221601010150011001036H249FBD",
  "AI7OD116XG1007H249FBI7ODB3DA157O1007H249FBI7ODB3DA157O1074XU149FBDA1240101020050YiueWW",
  "XuaikiXgZu+gL0eWWWeXWWWWWWWWWWWW00aWWmaWoWfWmWaWqXWW00aeWWWWeWaWaWWWmaW00d/p/+/t+x/j+/",
  "/t+tz//V00003019"]
@[expose] def ext_kissat_backbone_analyze : List (SigEntry × Nat) := []

@[expose] def hint_kissat_backbone_round : x64Isa.Hints := _decH #[
  "YT4A15051J1B131217171D64440F05062D0E3Q0G0B0B0605253B352B1315020B061323232B06080B06234G",
  "08060D16060313323B1621060621054406210605540B0B164661050B0615010B06102B2B2B06144B013Q25",
  "0600540B0B161B0BB088A8H49505ON7LIDJ4P1B280400E505OLIN7FK498A8H6RJSHLDJPTBU3P1BE0307KX1",
  "PXCE505OLIN7FK498A8H6RJSHLDJX21XBDPTBUY6VXIM0KXWW0000NX1PXCE505OLIN7FK498A8H6RJSHLDJX2",
  "1XBDPTBUY6VXIMX6FY82Y751BNXWW0103KX21XCE8A8H49505ON7LIFK6RJSHLDJPTBUYOBXI5XIMY6V1PKYWW",
  "010E8aM2498A8HaJPLIN7DJ1380100A8A8H49505ON7aM2aJPLIDJ25BA02027b2349aJPaM2LIN7DJ070000B",
  "b23aM2498A8Hb41b35aJPLIN7DJ1BB0102349aJPaM21530101849aJPaM2b23LALIN7DJ2158020X10430200",
  "512316D23319C3C938C3753673B83A404180348041A034AL2357D225612277222882232452261123984622",
  "026124206220261242H22853425B2C44229C12345K225972286122C7222582232416242261220022201424",
  "226104242261922201424226104242261A2276N22530eWn+WiyuYWvsWWWlWXZyWuZuiWZWWjdaWeWkcWWcjm",
  "WYmjdcWWyuWm/rgr50aWWaWWWWeWWWWmWWeWWeXWWWnWWWWWWWWWWWoYWWWWWWWWWWWWYYWWWWW00YWWYXWWma",
  "WWXWeWYaWWaWqWWemXWWWWYmgmWfXWWWeWWWWWYbWXXXWWWW00cWaaeWWeoWWWbWWWiWeWuaWXWWaXYWWWYYWW",
  "YamWWWaXYWWaeWWWWWW00X/xx/xz/+/t//z/d/xtt/t+t//k/z////w/e//jz///l/////vn/zzz////V000D6",
  "019A3B"]
@[expose] def ext_kissat_backbone_round : List (SigEntry × Nat) :=
  [(("kissat_backbone_propagate", [i64, i64, .bool], [.bool]), 120),
   (("kissat_backbone_analyze", [i64, i32, i32, i64], [i32]), 24)]

@[expose] def hint_kissat_binary_clauses_backbone : x64Isa.Hints := _decH #[
  "X8443528080818084F24131B0B0B0305050324150B0B44341418141D150D04003C3037061818081B069001",
  "E00100249570200065MJ49CNPFLI13501016MJ49CNPFLIX2B0600012CN492JE202005CN49PFLIXDP30EO50",
  "3058CN49XTJPFLIXDPXLOY051E801018CN49XTJPFLIXDPXLOY0H1E80100AXKECN49XTJPFLIXDPXLOY0HY1D",
  "17A010J04012005J23285233802038X46347180308322825228252282522822203872318X0228222282222",
  "8262307122822228212282122820uiZWXWaYXWXyXcWXcqWWcy30YWWWWeYWWemWmeaYWWWWWWWWWWWW80XWWY",
  "oaWWeWeWeaYXYWWeWWeWgbeW40aWWWWWWWWWWWWmWWWWWWW00d//y//uxp//l/l/ltxzx//l//l/Zrl/N00056",
  "019A3B"]
@[expose] def ext_kissat_binary_clauses_backbone : List (SigEntry × Nat) :=
  [(("kissat_backtrack", [i64, i64], []), 216),
   (("kissat_search_propagate", [i64], [i64]), 1000),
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
   (("kissat_search_propagate", [i64], [i64]), 1000),
   (("kissat_prioritize_binaries", [i64], [.bool]), 56),
   (("kissat_assign_unit", [i64, i32], [.bool]), 280)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Backbone
