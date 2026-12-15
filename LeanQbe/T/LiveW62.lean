module

public import LeanQbe.T.Live

/-!
# Wave 6.2-A Liveness / Elision Passes (`LiveW62`, untrusted)

In-block `load (.bits 64/32) -> trunc` narrowing (`elideLoadTruncDeps`, `OPT-10b`) and
extended straight-line `shl`/`zext`/`add` -> `lea`/`shiftAlu`/`shiftCmp` dep propagation
(`elideLeaTreeDeps`). Untrusted: verified by `Rega.lowerFn`.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option genInjectivity false
set_option genSizeOf false
set_option genCtorIdx false

namespace LeanQbe.T
namespace Live

open Rega

public section

/-- `true` when `I` supports loading `.bits n` from address variable `av` whose definition was
elided in `defs`. -/
@[expose] def supportsElidedAddrForWidth (I : Isa) (defs : Trie DefFact) (n : Nat) (av : Nat) :
    Bool :=
  let tyN := Ty.bits n
  Option.casesOn (addrDefOf I.gpr.addrCse defs av) false fun df =>
    let f2 : Nat → Nat → Bool := fun _ _ => false
    let f3 : Nat → Nat → Nat → Bool := fun _ _ _ => false
    let fb : Nat → Nat → BitVec 64 → Bool := fun _ _ _ => false
    DefFact.casesOn (motive := fun _ => Bool) df
      (fun _ disp => I.supportsAddrDisp tyN disp) fb
      (fun b i sh disp =>
        Option.casesOn (AddrScale.ofShift? sh) false fun sc =>
          I.supportsAddrIdx tyN sc disp ||
            (I.supportsAddrZextIdx tyN sc disp && (zextAddrSumVar? defs b i sh).isSome))
      (fun _ => true) f3 fb (fun _ _ _ _ => false) (fun _ _ _ _ => false) f3 f3 f3
      (fun _ _ _ => false) (fun _ _ _ _ => false) f3 (fun _ _ _ _ => false)
      f2 f3 fb f2 (fun _ _ => false) (fun _ _ _ _ _ => false)

structure TruncFold where
  ipLoad : Nat
  ipTrunc : Nat
  ldeps : List Nat

end

private def checkTrunc (I : Isa) (defs : Trie DefFact) (elidedVars : Trie Bool)
    (avail : Trie (Nat × Nat × Arg VNat i64 × List Nat)) (ip : Nat) (df? : Option DefFact)
    (acc : List TruncFold) : List TruncFold :=
  Option.casesOn df? acc fun df =>
    let f2 : Nat → Nat → List TruncFold := fun _ _ => acc
    let f3 : Nat → Nat → Nat → List TruncFold := fun _ _ _ => acc
    let fb : Nat → Nat → BitVec 64 → List TruncFold := fun _ _ _ => acc
    DefFact.casesOn (motive := fun _ => List TruncFold) df
      (fun _ _ => acc) fb (fun _ _ _ _ => acc) (fun _ => acc)
      f3 fb (fun _ _ _ _ => acc) (fun _ _ _ _ => acc) f3 f3
      (fun m n v =>
        Option.casesOn (avail.find? v) acc fun q =>
          if Nat.beq q.2.1 m && (Nat.beq n 8 || Nat.beq n 16 || Nat.beq n 32) &&
              natMem n I.frame.bitWidths then
            let hit := ⟨q.1, ip, q.2.2.2⟩ :: acc
            Arg.casesOn q.2.2.1
              (fun av =>
                if elidedVars.getD av false && !supportsElidedAddrForWidth I defs n av then acc
                else hit)
              (fun _ => hit)
          else acc)
      (fun _ _ _ => acc) (fun _ _ _ _ => acc) f3 (fun _ _ _ _ => acc)
      f2 f3 fb f2 (fun _ _ => acc) (fun _ _ _ _ _ => acc)

private partial def walkCore (doScan : Bool) (I : Isa) (useCnt : Trie Nat)
    (addrDeps : Trie (List Nat)) (elideIps : Trie Bool)
    (de : Trie DefFact × Trie Bool)
    (avail : Trie (Nat × Nat × Arg VNat i64 × List Nat))
    (t : Tree) (acc : List TruncFold) : (Trie DefFact × Trie Bool) × List TruncFold :=
  let step2 (t1 t2 : Tree) :=
    let r1 := walkCore doScan I useCnt addrDeps elideIps de .empty t1 acc
    walkCore doScan I useCnt addrDeps elideIps (if doScan then de else r1.1) .empty t2 r1.2
  let reset (k : Tree) := walkCore doScan I useCnt addrDeps elideIps de .empty k acc
  @Tree.casesOn (fun _ => (Trie DefFact × Trie Bool) × List TruncFold) t
    (fun _ ip nv0 _ op k =>
      let df? := recordDefC I.gpr.addrCse de.1 op.code op.args
      let defs' := Option.casesOn df? de.1 fun df => de.1.insert nv0 df
      if elideIps.getD ip false then
        walkCore doScan I useCnt addrDeps elideIps (defs', de.2.insert nv0 true) avail k acc
      else
        walkCore doScan I useCnt addrDeps elideIps (defs', de.2) avail k
          (checkTrunc I defs' de.2 avail ip df? acc))
    (fun _ ip v ty a k =>
      let avail' :=
        if !Nat.beq (useCnt.getD v 0) 1 || elideIps.getD ip false then avail
        else Ty.casesOn (motive := fun _ => Trie (Nat × Nat × Arg VNat i64 × List Nat)) ty avail
          (fun m =>
            if Nat.beq m 64 || Nat.beq m 32 || Nat.beq m 16 then
              avail.insert v (ip, m, a, addrDeps.getD ip (argVarIds a))
            else avail)
          (fun _ => avail) (fun _ _ => avail)
      walkCore doScan I useCnt addrDeps elideIps de avail' k acc)
    (fun _ _ _ _ _ k => reset k)
    (fun _ _ _ _ _ _ _ k => reset k)
    (fun _ _ _ _ t1 e1 => step2 t1 e1)
    (fun _ _ k => walkCore doScan I useCnt addrDeps elideIps de avail k acc)
    (fun _ _ _ _ _ => (de, acc))
    (fun _ _ _ _ => (de, acc))
    (fun _ _ _ _ _ => (de, acc))
    (fun _ => (de, acc))
    (fun _ bs1 k =>
      @TreeBlocks.casesOn (fun _ => (Trie DefFact × Trie Bool) × List TruncFold) bs1
        (reset k)
        (fun _ _ b bs' => step2 b (.group [] bs' k)))

public section

/-- Collect `defs` and `elidedVars` from the pre-elision tree `t0` (where elided `.let_` nodes have
not yet been rewritten to `.skip`) for `elideIps`. -/
def collectElidedAddrDefs (I : Isa) (elideIps : Trie Bool) (defs : Trie DefFact)
    (elidedVars : Trie Bool) (t : Tree) : Trie DefFact × Trie Bool :=
  (walkCore false I .empty .empty elideIps (defs, elidedVars) .empty t []).1

@[expose] def collectElidedAddrDefsB (I : Isa) (elideIps : Trie Bool) (defs : Trie DefFact)
    (elidedVars : Trie Bool) (bs : TreeBlocks) : Trie DefFact × Trie Bool :=
  collectElidedAddrDefs I elideIps defs elidedVars (.group [] bs (.stop 0))

def scanLoadTrunc (I : Isa) (useCnt : Trie Nat) (addrDeps : Trie (List Nat))
    (elideIps : Trie Bool) (defs : Trie DefFact) (elidedVars : Trie Bool)
    (avail : Trie (Nat × Nat × Arg VNat i64 × List Nat))
    (t : Tree) (acc : List TruncFold) : List TruncFold :=
  (walkCore true I useCnt addrDeps elideIps (defs, elidedVars) avail t acc).2

@[expose] def scanLoadTruncB (I : Isa) (useCnt : Trie Nat) (addrDeps : Trie (List Nat))
    (elideIps : Trie Bool) (defs : Trie DefFact) (elidedVars : Trie Bool)
    (bs : TreeBlocks) (acc : List TruncFold) : List TruncFold :=
  scanLoadTrunc I useCnt addrDeps elideIps defs elidedVars .empty (.group [] bs (.stop 0)) acc

/-- Elide straight-line `load (.bits 64/32/16) a` into a single-use `.trunc m n` (`n ∈ {8,16,32}`),
marking the original load `ip` elided and moving its address dependencies to the `trunc` `ip`.
Uses pre-elision `t0` so address definitions already rewritten to `.skip` in `t` remain visible. -/
@[expose] def elideLoadTruncDeps (I : Isa) (t0 t : Tree) (elideIps : Trie Bool)
    (addrDeps : Trie (List Nat)) : Tree × Trie Bool × Trie (List Nat) :=
  if natMem 32 I.frame.bitWidths && I.supportsAddrDisp (.bits 32) 0#64 then
    let useCnt := countRawUses addrDeps t .empty
    let de0 := collectElidedAddrDefs I elideIps .empty .empty t0
    let folds := scanLoadTrunc I useCnt addrDeps elideIps de0.1 de0.2 .empty t []
    List.casesOn folds (t, elideIps, addrDeps) fun _ _ =>
      let p1 := folds.foldl (fun p f =>
        (p.1.insert f.ipLoad true, p.2.insert f.ipTrunc (dedup f.ldeps))) (elideIps, addrDeps)
      (rewriteCmpElide p1.1 t, p1.1, p1.2)
  else (t, elideIps, addrDeps)

end

end Live
end LeanQbe.T
