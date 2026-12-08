module

public import LeanQbe.T.Main
public import LeanQbe.T.MainLemmas
public import LeanQbe.T.Spill
public import LeanQbeTest.T.Common.CertHarness

/-!
# Shared Rega & Isel Test Kit (`RegaTestKit`)

Architecture-neutral helpers, test programs, and analysis utilities shared across
`FlagRaOpt{,Arm64}Test`, `InvertJnz{,Arm64}Test`, and related register allocation /
instruction selection tests without importing either `Kraken.X64` or `Kraken.AArch64`.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.RegaTestKit

open LeanQbe.T

export LeanQbeTest.T.Common.CertHarness
  (hintsOf chk codeOf countDirs hintsOfIsa chkIsa chkIsaWithHints codeOfIsa codeOfIsaWithHints
   toTFlatFn flatParityCheckIsa)

/-! ## 1. Flag fusion test programs (`cmpCases`, `cmpOps`, `cmpFn`) -/

def cmpOps : List CmpOp := [.eq, .ne, .ult, .ule, .ugt, .uge, .slt, .sle, .sgt, .sge]

/-- `cmp co` at width `w`, operand form `form` (`0` reg-reg, `1` reg-imm, `2` imm-reg), feeding
a `jnz` (`jnz? = true`) or a `select`. -/
def cmpFn (co : CmpOp) (w form : Nat) (jnz? : Bool) : Fn :=
  ⟨"cmpCase", [.bits w, .bits w, i64, i64], [i64], fun V _ (x, y, a, b, ()) =>
    let l : Arg V (.bits w) := if form == 2 then .imm 5 else .var x
    let r : Arg V (.bits w) := if form == 1 then .imm 5 else .var y
    .let_ (op2 (.cmp co (.bits w)) l r) fun (c, ()) =>
    if jnz? then .jnz (.var c) (.ret (.var a, ())) (.ret (.var b, ()))
    else .let_ (op3 (.select i64) (.var c) (.var a) (.var b)) fun (s, ()) => .ret (.var s, ())⟩

def cmpCases : List Fn :=
  cmpOps.flatMap fun co => [8, 16, 32, 64].flatMap fun w =>
    [0, 1, 2].flatMap fun form => [false, true].map (cmpFn co w form)

/-! ## 2. Carry-chain and `SpillFlags` test programs -/

/-- `c = cmp co x y` stays live across an `addc` with a dead carry-out, then feeds a `select`. -/
def addcAfter (nm : Sym) (co : CmpOp) : Fn :=
  ⟨nm, [i64, i64, i64, i64], [i64, i64], fun _ _ (x, y, a, b, ()) =>
    .let_ (op2 (.cmp co i64) (.var x) (.var y)) fun (c, ()) =>
    .let_ (op3 (.addc 64) (.var a) (.var b) (.imm false)) fun (s0, _c0, ()) =>
    .let_ (op3 (.select i64) (.var c) (.var s0) (.imm 0)) fun (r, ()) =>
    .ret (.var r, .var s0, ())⟩

/-! ## 3. Per-call splitting test programs & call tree analysis -/

def slowFn : Fn :=
  ⟨"slow", [i64], [i64], fun _ _ (x, ()) =>
    .let_ (op2 (.mul i64) (.var x) (.var x)) fun (r, ()) => .ret (.var r, ())⟩

/-- `sel x y`: the fast path returns `x + y`; the cold path calls `slow x` with `y` live across. -/
def selFn : Fn :=
  ⟨"sel", [i64, i64], [i64], fun _ _ (x, y, ()) =>
    .let_ (op2 (.and i64) (.var x) (.imm 1)) fun (t, ()) =>
    .let_ (op2 (.cmp .eq i64) (.var t) (.imm 0)) fun (c, ()) =>
    .jnz (.var c)
      (.let_ (op2 (.add i64) (.var x) (.var y)) fun (r, ()) => .ret (.var r, ()))
      (.call "slow" (as := [i64]) (bs := [i64]) (.var x, ()) fun (s, ()) =>
        .let_ (op2 (.add i64) (.var s) (.var y)) fun (r, ()) => .ret (.var r, ()))⟩

mutual
def callIps : Live.Tree → List Nat
  | .call _ ip _ _ _ _ _ k => ip :: callIps k
  | .let_ _ _ _ _ _ k | .load _ _ _ _ _ k | .store _ _ _ _ _ k | .skip _ _ k => callIps k
  | .jnz _ _ _ _ t e => callIps t ++ callIps e
  | .group _ bs k => callIpsB bs ++ callIps k
  | _ => []

def callIpsB : Live.TreeBlocks → List Nat
  | .nil => []
  | .cons _ _ b bs => callIps b ++ callIpsB bs
end

def isSlotMove {R V C : Type} : Move R V C → Bool
  | .st .. | .ld .. | .vst .. | .vld .. => true
  | _ => false

/-- `PreStep` ips (below `nip`) that move a value between a register and a stack slot. -/
def slotMoveIps {R V C : Type} (h : Hints R V C) (nip : Nat) : List Nat :=
  (List.range nip).filter fun ip => match h.pre.find? ip with
    | some ps => ps.moves.any isSlotMove
    | none => false

/-! ## 4. InvertJnz loop test programs -/

/-- Loop where then-arm continues the loop and else-arm exits.
`mT > mE` causes `Spill.hints` to record `invertJnz = true`. -/
def hotLoopFn (name : Sym := "hotLoop") : Fn :=
  ⟨name, [i64, i64], [i64], fun _ _ (n, a, ()) =>
    .group (sig := [[i64, i64]])
      (fun (loopLbl, ()) => .cons (ts := [i64, i64]) (fun (i, acc, ()) =>
        .let_ (op2 (.cmp .eq i64) (.var i) (.imm 0)) fun (c, ()) =>
        .jnz (.var c)
          (.let_ (op2 (.add i64) (.var acc) (.var i)) fun (acc', ()) =>
           .let_ (op2 (.sub i64) (.var i) (.imm 1)) fun (i', ()) =>
           .jump loopLbl (.var i', .var acc', ()))
          (.ret (.var acc, ()))) .nil)
      (fun (loopLbl, ()) => .jump loopLbl (.var n, .var a, ()))⟩

/-- Loop where then-arm exits and else-arm continues the loop.
`mE > mT` causes `Spill.hints` to keep `invertJnz = false`. -/
def coldThenFn (name : Sym := "coldThen") : Fn :=
  ⟨name, [i64, i64], [i64], fun _ _ (n, a, ()) =>
    .group (sig := [[i64, i64]])
      (fun (loopLbl, ()) => .cons (ts := [i64, i64]) (fun (i, acc, ()) =>
        .let_ (op2 (.cmp .eq i64) (.var i) (.imm 0)) fun (c, ()) =>
        .jnz (.var c)
          (.ret (.var acc, ()))
          (.let_ (op2 (.add i64) (.var acc) (.var i)) fun (acc', ()) =>
           .let_ (op2 (.sub i64) (.var i) (.imm 1)) fun (i', ()) =>
           .jump loopLbl (.var i', .var acc', ()))) .nil)
      (fun (loopLbl, ()) => .jump loopLbl (.var n, .var a, ()))⟩

/-! ## 5. Register-pressure `adds`/`mix` builders & `TailDup` trampoline fixtures -/

def adds {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} (a : V i64) :
    Nat → (List (V i64) → Expr V L rs) → Expr V L rs
  | 0, body => body []
  | n + 1, body =>
    .let_ (op2 (.add i64) (.var a) (.imm (BitVec.ofNat 64 (n + 1)))) fun (x, ()) =>
      adds a n fun xs => body (x :: xs)

def mix {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    List (V i64) → V i64 → (V i64 → Expr V L rs) → Expr V L rs
  | [], acc, k => k acc
  | x :: xs, acc, k =>
    .let_ (op2 (.xor i64) (.var acc) (.var x)) fun (y, ()) =>
    .let_ (op2 (.add i64) (.var y) (.var x)) fun (z, ()) =>
    .let_ (op2 (.xor i64) (.var z) (.var x)) fun (w, ()) => mix xs w k

def heavyMix {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (xs : List (V i64)) (acc : V i64) : Nat → (V i64 → Expr V L rs) → Expr V L rs
  | 0, k => k acc
  | r + 1, k => mix xs acc fun acc' => heavyMix xs acc' r k

@[expose] def tdLoopLatchFn (name : Sym := "td_loop_latch") : Fn :=
  ⟨name, [i64], [i64], fun _ _ (n, ()) =>
    .group (sig := [[i64, i64], [i64, i64, i64]])
      (fun (latch, join, ()) =>
        .cons (fun (i, acc, ()) =>
          .let_ (op2 (.ne i64) (.var i) (.imm 0)) fun (c, ()) =>
          .jnz (.var c)
            (.let_ (op2 (.and i64) (.var i) (.imm 1)) fun (m1, ()) =>
             .let_ (op2 (.ne i64) (.var m1) (.imm 0)) fun (odd, ()) =>
             .jnz (.var odd)
               (.jump join (.var i, .var acc, .var i, ()))
               (.jump join (.var i, .var acc, .imm 1, ())))
            (.ret (.var acc, ())))
        (.cons (fun (i, acc, delta, ()) =>
          .let_ (op2 (.add i64) (.var acc) (.var delta)) fun (acc', ()) =>
          .let_ (op2 (.sub i64) (.var i) (.imm 1)) fun (i', ()) =>
          .jump latch (.var i', .var acc', ()))
        .nil))
      (fun (latch, _, ()) => .jump latch (.var n, .imm 0, ()))⟩

@[expose] def tdRetJoinFn (name : Sym := "td_ret_join") : Fn :=
  ⟨name, [.bool, i64, i64], [i64], fun _ _ (c, x, y, ()) =>
    .group (sig := [[i64]])
      (fun _ =>
        .cons (fun (v, ()) =>
          .let_ (op2 (.add i64) (.var v) (.imm 10)) fun (v1, ()) =>
          .let_ (op2 (.xor i64) (.var v1) (.imm 3)) fun (v2, ()) =>
          .ret (.var v2, ())) .nil)
      (fun (exitJoin, ()) =>
        .jnz (.var c)
          (.let_ (op2 (.add i64) (.var x) (.imm 1)) fun (a, ()) =>
           .jump exitJoin (.var a, ()))
          (.let_ (op2 (.sub i64) (.var y) (.imm 1)) fun (b, ()) =>
           .jump exitJoin (.var b, ())))⟩

@[expose] def tdChainFn (name : Sym := "td_chain") : Fn :=
  ⟨name, [.bool, i64], [i64], fun _ _ (c, n, ()) =>
    .group (sig := [[i64], [i64], [i64]])
      (fun (latch, b1, b2, ()) =>
        .cons (fun (i, ()) =>
          .let_ (op2 (.ne i64) (.var i) (.imm 0)) fun (nz, ()) =>
          .jnz (.var nz)
            (.jnz (.var c) (.jump b1 (.var i, ())) (.jump b2 (.var i, ())))
            (.ret (.var i, ())))
        (.cons (fun (x, ()) =>
          .let_ (op2 (.sub i64) (.var x) (.imm 1)) fun (x', ()) =>
          .jump b2 (.var x', ()))
        (.cons (fun (y, ()) =>
          .let_ (op2 (.and i64) (.var y) (.imm 0xff)) fun (y', ()) =>
          .jump latch (.var y', ()))
        .nil)))
      (fun (latch, _, _, ()) => .jump latch (.var n, ()))⟩

def immSpilledParamZextFn (name : Sym := "immSpilledParamZextSpill") : Fn :=
  ⟨name, [i64, i32], [i64], fun _ _ (p, n, ()) =>
    let ts := [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i32]
    .load i64 (.var p) fun x0 =>
    .let_ (op2 (.add i64) (.var x0) (.imm (1 : BitVec 64))) fun (x1, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (2 : BitVec 64))) fun (x2, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (3 : BitVec 64))) fun (x3, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (4 : BitVec 64))) fun (x4, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (5 : BitVec 64))) fun (x5, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (6 : BitVec 64))) fun (x6, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (7 : BitVec 64))) fun (x7, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (8 : BitVec 64))) fun (x8, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (9 : BitVec 64))) fun (x9, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (10 : BitVec 64))) fun (x10, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (11 : BitVec 64))) fun (x11, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (12 : BitVec 64))) fun (x12, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (13 : BitVec 64))) fun (x13, ()) =>
    .let_ (op2 (.add i64) (.var x0) (.imm (14 : BitVec 64))) fun (x14, ()) =>
    .group (sig := [ts, [i32]])
      (fun (_, exit, ()) =>
        .cons (fun (y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, idx, ()) =>
          .let_ (op1 (.zext 32 64) (.var idx)) fun (idx64, ()) =>
          .let_ (op2 (.add i64) (.var y0) (.var idx64)) fun (acc0, ()) =>
          .let_ (op2 (.add i64) (.var acc0) (.var y1)) fun (acc1, ()) =>
          .let_ (op2 (.add i64) (.var acc1) (.var y2)) fun (acc2, ()) =>
          .let_ (op2 (.add i64) (.var acc2) (.var y3)) fun (acc3, ()) =>
          .let_ (op2 (.add i64) (.var acc3) (.var y4)) fun (acc4, ()) =>
          .let_ (op2 (.add i64) (.var acc4) (.var y5)) fun (acc5, ()) =>
          .let_ (op2 (.add i64) (.var acc5) (.var y6)) fun (acc6, ()) =>
          .let_ (op2 (.add i64) (.var acc6) (.var y7)) fun (acc7, ()) =>
          .let_ (op2 (.add i64) (.var acc7) (.var y8)) fun (acc8, ()) =>
          .let_ (op2 (.add i64) (.var acc8) (.var y9)) fun (acc9, ()) =>
          .let_ (op2 (.add i64) (.var acc9) (.var y10)) fun (acc10, ()) =>
          .let_ (op2 (.add i64) (.var acc10) (.var y11)) fun (acc11, ()) =>
          .let_ (op2 (.add i64) (.var acc11) (.var y12)) fun (acc12, ()) =>
          .let_ (op2 (.add i64) (.var acc12) (.var y13)) fun (acc13, ()) =>
          .let_ (op2 (.add i64) (.var acc13) (.var y14)) fun (acc14, ()) =>
          .let_ (op2 (.cmp .ult i64) (.var acc14) (.imm (100 : BitVec 64))) fun (b, ()) =>
          .jnz (.var b) (.jump exit (.var idx, ())) (.jump exit (.imm (0 : BitVec 32), ())))
        (.cons (fun (r32, ()) =>
          .let_ (op1 (.zext 32 64) (.var r32)) fun (r64, ()) =>
          .let_ (op2 (.add i64) (.var x1) (.var r64)) fun (out, ()) =>
          .ret (.var out, ())) .nil))
      (fun (hdr, _, ()) =>
        .let_ (op2 (.cmp .ult i32) (.var n) (.imm (5 : BitVec 32))) fun (cond0, ()) =>
        .jnz (.var cond0)
          (.jump hdr (.var x0, .var x1, .var x2, .var x3, .var x4, .var x5, .var x6, .var x7,
            .var x8, .var x9, .var x10, .var x11, .var x12, .var x13, .var x14,
            .imm (3 : BitVec 32), ()))
          (.jump hdr (.var x0, .var x1, .var x2, .var x3, .var x4, .var x5, .var x6, .var x7,
            .var x8, .var x9, .var x10, .var x11, .var x12, .var x13, .var x14,
            .var n, ())))⟩

end LeanQbeTest.T.RegaTestKit
