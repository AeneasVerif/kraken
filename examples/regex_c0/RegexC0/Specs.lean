module

public import RegexC0.Model
public import RegexC0.Program
public import RegexC0.Ctx
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.MemLemmas
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# `RegexC0.Specs`: the contracts of the C0 functions of `c/rxm.c0`

Every function takes one pointer `c` to the context struct `RxCtx` (`c/rx.h`), whose fields hold
the counters and the buffer pointers. Every contract owns the context (`Eq (cx.At c)`), the arena
at `cx.ar` (words `ws`) and the hash-consing table at `cx.ht` (words `hts`), plus whatever buffers
the function uses (at `cx.tb`, `cx.dc`, `cx.fs`, `cx.vs`), and frames the rest of memory with
`R`. A call may grow the arena (`Grows`) and set the `oom` flag. When `oom`
stays clear the result is correct: a node whose term is equivalent (`RE.Equiv`) to the intended
one (`rx_node` gives syntactic equality). The returned node is always in the arena, so callers
stay memory-safe even after `oom` is set.

Arguments are `u64` words; `a.toNat` etc. are node ids.
-/

set_option autoImplicit false

namespace RegexC0

open LeanQbe.T RegexSpec

@[expose] public section

/-- The context and arena footprint with an extra frame `R`. -/
abbrev ctxMem (c : BitVec 64) (cx : RxCtx) (ws hts : List (BitVec 64)) (R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  Eq (cx.At c) ⋆ array64 cx.ar ws ⋆ array64 cx.ht hts ⋆ R

/-- `rx_node(c, tag, a, b)`: the hash-consed node `(tag, a, b)`, for `2 ≤ tag ≤ 7`.
For `cat`/`alt`/`inter` both children, for `compl`/`star` the child `a`, must be nodes. -/
def nodeSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨c, tag, a, b, ⟨⟩⟩ m Q _ =>
    ∃ (cx : RxCtx) (ws hts : List (BitVec 64)) (R : Mem 64 → Prop),
      Inv cx ws hts ∧ 2 ≤ tag.toNat ∧ tag.toNat ≤ 7 ∧
      ((tag.toNat = 3 ∨ tag.toNat = 4 ∨ tag.toNat = 5) → a.toNat < nOf cx ∧ b.toNat < nOf cx) ∧
      ((tag.toNat = 6 ∨ tag.toNat = 7) → a.toNat < nOf cx) ∧
      ctxMem c cx ws hts R m ∧
      ∀ (k : BitVec 64) (cx' : RxCtx) (ws' hts' : List (BitVec 64)) (m' : Mem 64),
        Inv cx' ws' hts' → Grows cx ws cx' ws' → k.toNat < nOf cx' →
        (oomOf cx' = 0 → den ws' k.toNat = nodeRE tag.toNat a.toNat b.toNat (den ws)) →
        ctxMem c cx' ws' hts' R m' → Q (k, ()) m'

/-- The contracts of the smart constructors on two nodes: `sem ws a b` is what the result denotes
when `oom` stays clear. -/
def ctorSpec2 (sem : List (BitVec 64) → BitVec 64 → BitVec 64 → RE) : Spec [i64, i64, i64] [i64] :=
  fun ⟨c, a, b, ⟨⟩⟩ m Q _ =>
    ∃ (cx : RxCtx) (ws hts : List (BitVec 64)) (R : Mem 64 → Prop),
      Inv cx ws hts ∧ a.toNat < nOf cx ∧ b.toNat < nOf cx ∧ ctxMem c cx ws hts R m ∧
      ∀ (k : BitVec 64) (cx' : RxCtx) (ws' hts' : List (BitVec 64)) (m' : Mem 64),
        Inv cx' ws' hts' → Grows cx ws cx' ws' → k.toNat < nOf cx' →
        (oomOf cx' = 0 → (den ws' k.toNat).Equiv (sem ws a b)) →
        ctxMem c cx' ws' hts' R m' → Q (k, ()) m'

/-- `rx_cat(c, a, b)`: a node for `a · b`. -/
def catSpec : Spec [i64, i64, i64] [i64] :=
  ctorSpec2 fun ws a b => .cat (den ws a.toNat) (den ws b.toNat)

/-- The contracts on one node. -/
def ctorSpec1 (sem : List (BitVec 64) → BitVec 64 → RE) : Spec [i64, i64] [i64] :=
  fun ⟨c, a, ⟨⟩⟩ m Q _ =>
    ∃ (cx : RxCtx) (ws hts : List (BitVec 64)) (R : Mem 64 → Prop),
      Inv cx ws hts ∧ a.toNat < nOf cx ∧ ctxMem c cx ws hts R m ∧
      ∀ (k : BitVec 64) (cx' : RxCtx) (ws' hts' : List (BitVec 64)) (m' : Mem 64),
        Inv cx' ws' hts' → Grows cx ws cx' ws' → k.toNat < nOf cx' →
        (oomOf cx' = 0 → (den ws' k.toNat).Equiv (sem ws a)) →
        ctxMem c cx' ws' hts' R m' → Q (k, ()) m'

/-- `rx_compl(c, a)`: a node for `~a`. -/
def complSpec : Spec [i64, i64] [i64] := ctorSpec1 fun ws a => .compl (den ws a.toNat)

/-- `rx_star(c, a)`: a node for `a*`. -/
def starSpec : Spec [i64, i64] [i64] := ctorSpec1 fun ws a => .star (den ws a.toNat)

/-- `rx_ac(c, op, a, b)`: a node for `a | b` (`op = 4`) or `a & b` (`op = 5`); uses the merge
buffer at `cx.tb` (`tcap` words). -/
def acSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨c, op, a, b, ⟨⟩⟩ m Q _ =>
    ∃ (cx : RxCtx) (ws hts tbs : List (BitVec 64)) (R : Mem 64 → Prop),
      Inv cx ws hts ∧ tbs.length = tcapOf cx ∧ (op.toNat = 4 ∨ op.toNat = 5) ∧
      a.toNat < nOf cx ∧ b.toNat < nOf cx ∧
      ctxMem c cx ws hts (array64 cx.tb tbs ⋆ R) m ∧
      ∀ (k : BitVec 64) (cx' : RxCtx) (ws' hts' tbs' : List (BitVec 64)) (m' : Mem 64),
        Inv cx' ws' hts' → Grows cx ws cx' ws' → tbs'.length = tbs.length → k.toNat < nOf cx' →
        (oomOf cx' = 0 → (den ws' k.toNat).Equiv (nodeRE op.toNat a.toNat b.toNat (den ws))) →
        ctxMem c cx' ws' hts' (array64 cx'.tb tbs' ⋆ R) m' → Q (k, ()) m'

/-- The contracts of `rx_catd(c, u, b)` and `rx_interd(c, u, v)`, which use the merge buffer. -/
def ctorSpecTb2 (sem : List (BitVec 64) → BitVec 64 → BitVec 64 → RE) :
    Spec [i64, i64, i64] [i64] :=
  fun ⟨c, a, b, ⟨⟩⟩ m Q _ =>
    ∃ (cx : RxCtx) (ws hts tbs : List (BitVec 64)) (R : Mem 64 → Prop),
      Inv cx ws hts ∧ tbs.length = tcapOf cx ∧ a.toNat < nOf cx ∧ b.toNat < nOf cx ∧
      ctxMem c cx ws hts (array64 cx.tb tbs ⋆ R) m ∧
      ∀ (k : BitVec 64) (cx' : RxCtx) (ws' hts' tbs' : List (BitVec 64)) (m' : Mem 64),
        Inv cx' ws' hts' → Grows cx ws cx' ws' → tbs'.length = tbs.length → k.toNat < nOf cx' →
        (oomOf cx' = 0 → (den ws' k.toNat).Equiv (sem ws a b)) →
        ctxMem c cx' ws' hts' (array64 cx'.tb tbs' ⋆ R) m' → Q (k, ()) m'

/-- `rx_catd(c, u, b)`: a node for `u · b`, distributed over the union elements of `u`. -/
def catdSpec : Spec [i64, i64, i64] [i64] :=
  ctorSpecTb2 fun ws u b => .cat (den ws u.toNat) (den ws b.toNat)

/-- `rx_interd(c, u, v)`: a node for `u & v`, distributed over the union elements of `u`, `v`. -/
def interdSpec : Spec [i64, i64, i64] [i64] :=
  ctorSpecTb2 fun ws u v => .inter (den ws u.toNat) (den ws v.toNat)

/-- `rx_deriv(c, s, p)`: a node for the derivative of `s` by the code point `p`. Uses the merge
buffer, the derivative cache at `cx.dc` (`3 * (cmask + 1)` words, `CacheOk`), the frame stack at
`cx.fs` (`2 * kcap` words) and the value stack at `cx.vs` (`kcap` words). -/
def derivSpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨c, s, p, ⟨⟩⟩ m Q _ =>
    ∃ (cx : RxCtx) (ws hts tbs dcs fss vss : List (BitVec 64)) (R : Mem 64 → Prop),
      Inv cx ws hts ∧ tbs.length = tcapOf cx ∧ dcs.length = 3 * (cmaskOf cx + 1) ∧
      fss.length = 2 * kcapOf cx ∧ vss.length = kcapOf cx ∧ CacheOk ws (nOf cx) dcs ∧
      s.toNat < nOf cx ∧
      ctxMem c cx ws hts
        (array64 cx.tb tbs ⋆ array64 cx.dc dcs ⋆ array64 cx.fs fss ⋆ array64 cx.vs vss ⋆ R) m ∧
      ∀ (k : BitVec 64) (cx' : RxCtx) (ws' hts' tbs' dcs' fss' vss' : List (BitVec 64))
        (m' : Mem 64),
        Inv cx' ws' hts' → Grows cx ws cx' ws' → tbs'.length = tbs.length →
        dcs'.length = dcs.length → fss'.length = fss.length → vss'.length = vss.length →
        CacheOk ws' (nOf cx') dcs' → k.toNat < nOf cx' →
        (oomOf cx' = 0 → (den ws' k.toNat).Equiv ((den ws s.toNat).deriv p.toNat)) →
        ctxMem c cx' ws' hts'
          (array64 cx'.tb tbs' ⋆ array64 cx'.dc dcs' ⋆ array64 cx'.fs fss' ⋆
            array64 cx'.vs vss' ⋆ R) m' →
        Q (k, ()) m'

/-- `rx_load(c, in, r, im)`: build the `r` input records of `in` (three words each) in the arena,
using `im` (at least `r` words) to map records to nodes; uses the merge buffer. Unless the input
is malformed (result `~0`), the result is a node for `inRE xs (r - 1)`. -/
def loadSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨c, inp, r, im, ⟨⟩⟩ m Q _ =>
    ∃ (cx : RxCtx) (ws hts tbs xs ims : List (BitVec 64)) (R : Mem 64 → Prop),
      Inv cx ws hts ∧ tbs.length = tcapOf cx ∧ 3 * r.toNat ≤ xs.length ∧ r.toNat ≤ ims.length ∧
      xs.length < 2 ^ 60 ∧ ims.length < 2 ^ 60 ∧
      ctxMem c cx ws hts (array64 cx.tb tbs ⋆ array64 inp xs ⋆ array64 im ims ⋆ R) m ∧
      ∀ (k : BitVec 64) (cx' : RxCtx) (ws' hts' tbs' ims' : List (BitVec 64)) (m' : Mem 64),
        Inv cx' ws' hts' → Grows cx ws cx' ws' → tbs'.length = tbs.length →
        ims'.length = ims.length →
        (k ≠ 0xFFFFFFFFFFFFFFFF#64 → k.toNat < nOf cx' ∧
          (oomOf cx' = 0 → (den ws' k.toNat).Equiv (inRE xs (r.toNat - 1)))) →
        ctxMem c cx' ws' hts' (array64 cx'.tb tbs' ⋆ array64 inp xs ⋆ array64 im ims' ⋆ R) m' →
        Q (k, ()) m'

/-- What a return code of `rx_match` means for the input bytes `ib` (header of six words, then
records) and the string bytes `sb` (one code point per word): `1` means the string is in the
language of the last record, `0` that it is not. -/
def matchSem (ib sb : List UInt8) (rc : BitVec 64) : Prop :=
  ∀ (xs cs : List (BitVec 64)), bytes64 xs = ib → bytes64 cs = sb →
    ∀ w : List Char, w.map Char.toNat = cs.map BitVec.toNat →
      (rc = 1#64 → (inRE (xs.drop 6) (wd xs 0 - 1)).lang w) ∧
      (rc = 0#64 → ¬ (inRE (xs.drop 6) (wd xs 0 - 1)).lang w)

/-- `rx_match(in, inlen, str, strlen, work, worklen)` on byte buffers; `work` is zeroed. -/
def matchSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨inp, inlen, str, strlen, work, worklen, ⟨⟩⟩ mem Q _ =>
    ∃ (ib sb wb : List UInt8) (R : Mem 64 → Prop),
      (bytes inp ib ⋆ bytes str sb ⋆ bytes work wb ⋆ R) mem ∧ (∀ x ∈ wb, x = 0) ∧
      inlen.toNat = ib.length ∧ strlen.toNat = sb.length ∧ worklen.toNat = wb.length ∧
      ib.length < 2 ^ 60 ∧ sb.length < 2 ^ 60 ∧ wb.length < 2 ^ 60 ∧
      ∀ (rc : BitVec 64) (mem' : Mem 64), matchSem ib sb rc → Q (rc, ()) mem'

end

end RegexC0
