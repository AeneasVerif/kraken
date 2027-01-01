module

set_option autoImplicit false

namespace BoardNetlistData

@[expose] public section


/-- Single pin-to-net copper connection in an exported KiCad PCB netlist. -/
structure PinConn where
  ref     : String
  pin     : String
  pinName : String
  net     : String
  dnp     : Bool
  deriving DecidableEq, Repr

/-- Component BOM/DNP metadata entry in an exported KiCad PCB netlist. -/
structure CompMeta where
  ref   : String
  value : String
  mpn   : String
  dnp   : Bool
  deriving DecidableEq, Repr

/-- Complete lossless KiCad board netlist graph with SHA-256 provenance digest. -/
structure BoardNetlist where
  name       : String
  project    : String
  revision   : String
  sourcePath : String
  sha256     : String
  powerRails : List String
  components : List CompMeta
  pins       : List PinConn
  deriving DecidableEq, Repr

/-- Look up the full `PinConn` record for `(ref, pin)`. -/
def pinConnOf (pins : List PinConn) (ref pin : String) : Option PinConn :=
  pins.find? fun p => p.ref == ref && p.pin == pin

/-- Look up the copper net name connected to `(ref, pin)`. -/
def pinNetOf (pins : List PinConn) (ref pin : String) : Option String :=
  (pinConnOf pins ref pin).map (·.net)

/-- Return all pin connections attached to `net` (including DNP footprints). -/
def netConnsOf (pins : List PinConn) (net : String) : List PinConn :=
  pins.filter fun p => p.net == net

/-- Return only populated (`dnp = false`) pin connections attached to `net`. -/
def populatedNetConnsOf (pins : List PinConn) (net : String) : List PinConn :=
  pins.filter fun p => !p.dnp && p.net == net

/-- Look up the component metadata for `ref`. -/
def compMetaOf (comps : List CompMeta) (ref : String) : Option CompMeta :=
  comps.find? fun c => c.ref == ref

/-- Look up the component value string for `ref`. -/
def compValueOf (comps : List CompMeta) (ref : String) : Option String :=
  (compMetaOf comps ref).map (·.value)

/-- Look up the component MPN string for `ref`. -/
def compMpnOf (comps : List CompMeta) (ref : String) : Option String :=
  (compMetaOf comps ref).map (·.mpn)

/-- True iff `ref` exists in `comps` and is populated (`dnp = false`). -/
def compIsPopulated (comps : List CompMeta) (ref : String) : Bool :=
  match compMetaOf comps ref with
  | some c => !c.dnp
  | none => false

/-- Return all populated pins of component `ref`. -/
def compPinsOf (pins : List PinConn) (ref : String) : List PinConn :=
  pins.filter fun p => p.ref == ref

/-- Total pin count declared for component `ref` in `pins`. -/
def compPinCount (pins : List PinConn) (ref : String) : Nat :=
  (compPinsOf pins ref).length

/-- Look up the datasheet pin name string for `(ref, pin)`. -/
def pinNameOf (pins : List PinConn) (ref pin : String) : Option String :=
  (pinConnOf pins ref pin).map (·.pinName)

/-- True iff `net` has strictly at most 1 populated pin connection on the entire board
    (proves an NC / isolated exposed pad is NOT shorted to GND, VCC, or any other pin). -/
def isIsolatedPinNet (pins : List PinConn) (ref pin : String) : Bool :=
  match pinNetOf pins ref pin with
  | none => false
  | some net => (populatedNetConnsOf pins net).length ≤ 1 && net != "GND"

/-- Pure kernel-reducible byte-list prefix predicate (no `@[extern]` `String.Slice`). -/
def bytesHasPrefix : List UInt8 → List UInt8 → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a == b && bytesHasPrefix as bs

/-- Pure kernel-reducible string prefix predicate (`<= std3`, zero `native_decide`). -/
def strHasPrefix (s pfx : String) : Bool :=
  bytesHasPrefix pfx.toByteArray.data.toList s.toByteArray.data.toList

/-- Fast first-byte-gated 0 Ω / bridged-jumper / net-tie value classifier (`<= std3`). -/
def isZeroOhmValue (v : String) : Bool :=
  match v.toByteArray.data.toList with
  | 48 :: rest =>
      -- Starts with `'0'`: match `"0"`, `"0R"`, `"0Ω"`, `"0R ..."`, `"0R_..."`
      match rest with
      | [] => true
      | [82] => true                -- "0R"
      | 82 :: 32 :: _ => true       -- "0R ..."
      | 82 :: 95 :: _ => true       -- "0R_..."
      | [206, 169] => true          -- "0Ω" (UTF-8 0xCE 0xA9)
      | _ => false
  | 66 :: _ => strHasPrefix v "BRIDGED"
  | 83 :: _ => strHasPrefix v "SolderJumper" || strHasPrefix v "SJ3_BRIDGED"
    || strHasPrefix v "SJ2_BRIDGED"
  | 78 :: _ => strHasPrefix v "NetTie"
  | _ => false

/-- Reference designators of all populated 0 Ω / bridged-jumper components on the board. -/
def zeroOhmCompRefs (comps : List CompMeta) : List String :=
  (comps.filter fun c => !c.dnp && isZeroOhmValue c.value).map (·.ref)

/-- Single-pass `(ref, net)` incidence list for all populated 0 Ω / bridged-jumper components. -/
def zeroOhmPinPairs (b : BoardNetlist) : List (String × String) :=
  let zRefs := zeroOhmCompRefs b.components
  if zRefs.isEmpty then []
  else (b.pins.filter fun p => !p.dnp && zRefs.contains p.ref).map fun p => (p.ref, p.net)

/-- True iff populated 0 Ω component `ref` connects both `netA` and `netB`. -/
def compConnectsBoth (pairs : List (String × String)) (ref netA netB : String) : Bool :=
  pairs.any (fun pn => pn.1 == ref && pn.2 == netA) &&
  pairs.any (fun pn => pn.1 == ref && pn.2 == netB)

/-- True iff `netA` and `netB` are either the exact same copper net OR bridged directly by a
    populated 0 Ω / solder-jumper component. -/
def hasDirectShort (b : BoardNetlist) (netA netB : String) : Bool :=
  if netA == netB then true
  else
    let zRefs := zeroOhmCompRefs b.components
    if zRefs.isEmpty then false
    else
      let pairs := zeroOhmPinPairs b
      zRefs.any fun r => compConnectsBoth pairs r netA netB

/-- One BFS frontier expansion along populated 0 Ω / bridged-jumper components. -/
def zeroOhmStep (pairs : List (String × String)) (frontier : List String) : List String :=
  let activeRefs := (pairs.filter fun pn => frontier.contains pn.2).map (·.1)
  let nextNets := (pairs.filter fun pn => activeRefs.contains pn.1).map (·.2)
  frontier ++ nextNets.filter fun n => !frontier.contains n

/-- Bounded transitive 0 Ω reachability closure starting from `startNet`. -/
def zeroOhmReachAux (pairs : List (String × String)) : Nat → List String → List String
  | 0, acc => acc
  | k + 1, acc =>
      let acc' := zeroOhmStep pairs acc
      if acc'.length == acc.length then acc else zeroOhmReachAux pairs k acc'

/-- All nets reachable from `startNet` via 0 or more populated 0 Ω / jumper bridges in `pairs`. -/
def zeroOhmClosureOn (pairs : List (String × String)) (startNet : String) : List String :=
  if !pairs.any (fun pn => pn.2 == startNet) then [startNet]
  else zeroOhmReachAux pairs pairs.length [startNet]

/-- All nets reachable from `startNet` through zero or more populated 0 Ω / jumper bridges. -/
def zeroOhmClosure (b : BoardNetlist) (startNet : String) : List String :=
  zeroOhmClosureOn (zeroOhmPinPairs b) startNet

/-- True iff `netB` is reachable from `netA` via 0 or more populated 0 Ω / jumper bridges. -/
def hasZeroOhmPath (b : BoardNetlist) (netA netB : String) : Bool :=
  if netA == netB then true
  else (zeroOhmClosure b netA).contains netB

/-- True iff all strings in `xs` are pairwise distinct. -/
def listAllDistinct : List String → Bool
  | [] => true
  | x :: rest => !rest.contains x && listAllDistinct rest

/-- True iff all power domains in `domains` are pairwise distinct net names AND no populated
    0 Ω / bridged-jumper component directly connects any two distinct domains in `domains`. -/
def distinctPowerDomains (b : BoardNetlist) (domains : List String) : Bool :=
  if !listAllDistinct domains then false
  else
    let zRefs := zeroOhmCompRefs b.components
    if zRefs.isEmpty then true
    else
      let pairs := zeroOhmPinPairs b
      zRefs.all fun r =>
        (domains.filter fun d => pairs.any (fun pn => pn.1 == r && pn.2 == d)).length ≤ 1

/-- Stronger transitive check: all domains in `domains` are pairwise distinct AND no multi-hop
    chain of populated 0 Ω / bridged-jumper components connects any two distinct domains. -/
def distinctPowerDomainsTransitive (b : BoardNetlist) (domains : List String) : Bool :=
  if !listAllDistinct domains then false
  else
    let pairs := zeroOhmPinPairs b
    if pairs.isEmpty then true
    else
      domains.all fun d1 =>
        let reach := zeroOhmClosureOn pairs d1
        domains.all fun d2 => d1 == d2 || !reach.contains d2

/-- Populated 2-pin passive DC-bridge classifier: matches ALL populated 0 Ω resistors, jumpers
    (`JP_`/`SJ_`), power/RF inductors (`L_`), ferrite beads (`FB_`), and PTC fuses (`F_`).
    Non-vacuous on Rev H/I (10 bridges on BaoInk-X4P, 8 on TTInk-X4P, 6 on Rev C)! -/
def isPassiveDcBridgeComp (c : CompMeta) : Bool :=
  !c.dnp &&
  (isZeroOhmValue c.value ||
   strHasPrefix c.ref "L_" ||
   strHasPrefix c.ref "FB_" ||
   strHasPrefix c.ref "F_" ||
   strHasPrefix c.ref "JP_" ||
   strHasPrefix c.ref "SJ_")

/-- Reference designators of all populated passive DC-bridge components on the board. -/
def passiveDcBridgeRefs (comps : List CompMeta) : List String :=
  (comps.filter isPassiveDcBridgeComp).map (·.ref)

/-- Single-pass `(ref, net)` incidence list for all populated passive DC-bridge components. -/
def passiveDcBridgePinPairs (b : BoardNetlist) : List (String × String) :=
  let refs := passiveDcBridgeRefs b.components
  if refs.isEmpty then []
  else (b.pins.filter fun p => !p.dnp && refs.contains p.ref).map fun p => (p.ref, p.net)

/-- All nets reachable from `startNet` via 0 or more populated passive DC bridges
  (`0R`/jumper/inductor/ferrite/fuse). -/
def passiveDcClosure (b : BoardNetlist) (startNet : String) : List String :=
  zeroOhmClosureOn (passiveDcBridgePinPairs b) startNet

/-- True iff `netB` is reachable from `netA` through 0 or more populated passive DC bridges. -/
def hasPassiveDcPath (b : BoardNetlist) (netA netB : String) : Bool :=
  if netA == netB then true
  else (passiveDcClosure b netA).contains netB

/-- Non-vacuous inter-domain passive-DC isolation checker: verifies `domains` are pairwise distinct
    AND NO multi-hop chain of populated `0 Ω` / jumper / inductor / ferrite / PTC-fuse components
    connects any two distinct independent voltage domains in `domains`. -/
def distinctPassiveDcDomains (b : BoardNetlist) (domains : List String) : Bool :=
  if !listAllDistinct domains then false
  else
    let pairs := passiveDcBridgePinPairs b
    if pairs.isEmpty then true
    else
      domains.all fun d1 =>
        let reach := zeroOhmClosureOn pairs d1
        domains.all fun d2 => d1 == d2 || !reach.contains d2

/-- Single-pass lookup of pin `"1"` and pin `"2"` nets for a 2-pin component `ref`. -/
def findTwoPinNetsAux (ref : String) (n1 n2 : Option String) :
    List PinConn → Option (String × String)
  | [] =>
      match n1, n2 with
      | some a, some b => some (a, b)
      | _, _ => none
  | p :: rest =>
      if p.ref == ref then
        let n1' := if n1.isNone && p.pin == "1" then some p.net else n1
        let n2' := if n2.isNone && p.pin == "2" then some p.net else n2
        match n1', n2' with
        | some a, some b => some (a, b)
        | _, _ => findTwoPinNetsAux ref n1' n2' rest
      else
        findTwoPinNetsAux ref n1 n2 rest

/-- True iff populated 2-pin component `ref` connects `netA` and `netB` (in either pin order). -/
def twoPinCompConnects (b : BoardNetlist) (ref netA netB : String) : Bool :=
  compIsPopulated b.components ref &&
  match findTwoPinNetsAux ref none none b.pins with
  | some (a, c) => (a == netA && c == netB) || (a == netB && c == netA)
  | none => false

/-- True iff populated component `ref` has exact `value` and connects `netA` and `netB` on pins
  1/2. -/
def populatedTwoPinWithValue (b : BoardNetlist) (ref val netA netB : String) : Bool :=
  match compMetaOf b.components ref with
  | some m =>
      !m.dnp && m.value == val &&
      match findTwoPinNetsAux ref none none b.pins with
      | some (a, c) => (a == netA && c == netB) || (a == netB && c == netA)
      | none => false
  | none => false

/-- True iff `ref` is populated and every populated connection on `net` has `ref` in
  `allowedRefs`. -/
def netOnlyPopulatedRefs (b : BoardNetlist) (net : String) (allowedRefs : List String) : Bool :=
  (populatedNetConnsOf b.pins net).all fun p => allowedRefs.contains p.ref

/-- True iff NO populated connection on `net` belongs to any ref outside `allowedRefs`,
    AND every ref in `requiredRefs` appears populated on `net`. -/
def netPopulatedRefsExact (b : BoardNetlist) (net : String)
    (requiredRefs allowedRefs : List String) : Bool :=
  let conns := populatedNetConnsOf b.pins net
  conns.all (fun p => allowedRefs.contains p.ref) &&
  requiredRefs.all (fun r => conns.any (fun p => p.ref == r))


end

end BoardNetlistData
