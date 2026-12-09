module

public import PolyNorm.Bytes
public import PolyNorm.Elab
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# `PolyNorm.Program`: a polynomial normalizer in C0, and its contracts

`poly_norm(a, alen, b, blen, work, worklen)` writes a normal form of `a - b` to the first half
of `work`, on the W16 wire format of `PolyDenote.Wire`; the lengths are in bytes and the second
half of `work` is its table. It adds the records of `a` and subtracts those of `b` into a table
with one record per monomial word (`poly_accum`, linear search by `poly_find`), then copies the
records with a nonzero coefficient to the output (`poly_compact`). It returns the number of
output records, or `~0` if a length is malformed, `work` is too small, or a coefficient
overflows `i64`.

The output has one record per monomial word and none with coefficient `0`, in order of first
occurrence. The contracts below do not state that: they state that the output denotes `a - b`.
Monomial words are compared as words, so two spellings of one monomial (`x * y` and `y * x`) are
not combined.

The contracts (`findSpec`, `accumSpec`, `compactSpec`, `normWordsSpec`, `normSpec`) say what the
functions do to memory and to the coefficient of every monomial word. They mention no ring.
-/

set_option autoImplicit false

namespace PolyNorm

open LeanQbe.T LeanQbe.T.Frontend.C0 PolyDenote
open Std.ExtHashMap

@[expose] public section

poly_c0! poly "
u64 poly_find(u64 *tab, u64 m, u64 mon) {
  u64 j = 0ULL;
  while (j < m) {
    if (tab[2ULL * j] == mon) { return j; }
    j = j + 1ULL;
  }
  return m;
}

u64 poly_accum(u64 *in, u64 n, u64 *tab, u64 m, u64 neg) {
  u64 i = 0ULL;
  u64 mask = 0ULL - neg;
  while (i < n) {
    u64 mon = in[2ULL * i];
    u64 k0 = in[2ULL * i + 1ULL];
    if ((k0 & mask) == 0x8000000000000000ULL) { return 0xFFFFFFFFFFFFFFFFULL; }
    u64 k = (k0 ^ mask) - mask;
    u64 j = poly_find(tab, m, mon);
    if (j < m) {
      u64 a = tab[2ULL * j + 1ULL];
      u64 s = a + k;
      if ((((a ^ s) & (k ^ s)) >> 63ULL) != 0ULL) { return 0xFFFFFFFFFFFFFFFFULL; }
      tab[2ULL * j + 1ULL] = s;
      i = i + 1ULL;
      continue;
    }
    tab[2ULL * m] = mon;
    tab[2ULL * m + 1ULL] = k;
    m = m + 1ULL;
    i = i + 1ULL;
  }
  return m;
}

u64 poly_compact(u64 *tab, u64 m, u64 *out) {
  u64 w = 0ULL;
  u64 j = 0ULL;
  while (j < m) {
    u64 c = tab[2ULL * j + 1ULL];
    if (c != 0ULL) {
      out[2ULL * w] = tab[2ULL * j];
      out[2ULL * w + 1ULL] = c;
      w = w + 1ULL;
      j = j + 1ULL;
      continue;
    }
    j = j + 1ULL;
  }
  return w;
}

u64 poly_norm_words(u64 *a, u64 na, u64 *b, u64 nb, u64 *tab, u64 tcap, u64 *out, u64 ocap) {
  u64 cap = na + nb;
  if (tcap < cap) { return 0xFFFFFFFFFFFFFFFFULL; }
  if (ocap < cap) { return 0xFFFFFFFFFFFFFFFFULL; }
  u64 m = poly_accum(a, na, tab, 0ULL, 0ULL);
  if (m == 0xFFFFFFFFFFFFFFFFULL) { return 0xFFFFFFFFFFFFFFFFULL; }
  u64 m2 = poly_accum(b, nb, tab, m, 1ULL);
  if (m2 == 0xFFFFFFFFFFFFFFFFULL) { return 0xFFFFFFFFFFFFFFFFULL; }
  return poly_compact(tab, m2, out);
}

u64 poly_norm(u64 *a, u64 alen, u64 *b, u64 blen, u64 *work, u64 worklen) {
  if ((alen & 15ULL) != 0ULL) { return 0xFFFFFFFFFFFFFFFFULL; }
  if ((blen & 15ULL) != 0ULL) { return 0xFFFFFFFFFFFFFFFFULL; }
  if ((worklen & 31ULL) != 0ULL) { return 0xFFFFFFFFFFFFFFFFULL; }
  u64 cap = worklen >> 5ULL;
  return poly_norm_words(a, alen >> 4ULL, b, blen >> 4ULL, work + 2ULL * cap, cap, work, cap);
}
"

/-- `poly_find(tab, m, mon)` returns `j ≤ m`; if `j < m`, record `j` of the table has monomial
word `mon`. Memory is unchanged. -/
def findSpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨tab, m, mon, ⟨⟩⟩ mem Q _ =>
    ∃ (ws : List (BitVec 64)) (R : Mem 64 → Prop),
      (array64 tab ws ⋆ R) mem ∧ 2 * m.toNat ≤ ws.length ∧ ws.length < 2 ^ 60 ∧
      ∀ j : BitVec 64, j.toNat ≤ m.toNat →
        (j.toNat < m.toNat → ws.getD (2 * j.toNat) 0#64 = mon) → Q (j, ()) mem

/-- `poly_accum(in, n, tab, m, neg)` adds `sgn neg` times the `n` records of `in` to the table
(`m` records). Unless it returns `~0`, it returns the new record count `r`, and every monomial
word has coefficient `table + sgn neg * in` in the new table. -/
def accumSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨inp, n, tab, m, neg, ⟨⟩⟩ mem Q _ =>
    ∃ (xs ws : List (BitVec 64)) (R : Mem 64 → Prop),
      (array64 inp xs ⋆ array64 tab ws ⋆ R) mem ∧ xs.length = 2 * n.toNat ∧
      2 * (m.toNat + n.toNat) ≤ ws.length ∧ ws.length < 2 ^ 60 ∧ (neg = 0 ∨ neg = 1) ∧
      ∀ (r : BitVec 64) (ws' : List (BitVec 64)) (mem' : Mem 64),
        ws'.length = ws.length → (array64 inp xs ⋆ array64 tab ws' ⋆ R) mem' →
        (r ≠ 18446744073709551615#64 → r.toNat ≤ m.toNat + n.toNat ∧
          ∀ q, (toLC (recsW ws' r.toNat)).coeff q =
            (toLC (recsW ws m.toNat)).coeff q + sgn neg * (toLC (recsW xs n.toNat)).coeff q) →
        Q (r, ()) mem'

/-- `poly_compact(tab, m, out)` copies the records of the table with a nonzero coefficient to
`out` and returns their number `w`; no coefficient changes. -/
def compactSpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨tab, m, out, ⟨⟩⟩ mem Q _ =>
    ∃ (ws os : List (BitVec 64)) (R : Mem 64 → Prop),
      (array64 tab ws ⋆ array64 out os ⋆ R) mem ∧ 2 * m.toNat ≤ ws.length ∧
      2 * m.toNat ≤ os.length ∧ ws.length < 2 ^ 60 ∧ os.length < 2 ^ 60 ∧
      ∀ (w : BitVec 64) (os' : List (BitVec 64)) (mem' : Mem 64),
        os'.length = os.length → (array64 tab ws ⋆ array64 out os' ⋆ R) mem' →
        w.toNat ≤ m.toNat →
        (∀ q, (toLC (recsW os' w.toNat)).coeff q = (toLC (recsW ws m.toNat)).coeff q) →
        Q (w, ()) mem'

/-- `poly_norm_words(a, na, b, nb, tab, tcap, out, ocap)` writes a normal form of `a - b` to
`out`. Unless it returns `~0`, it returns the number `r` of output records, and
`PolyEq out a b`. -/
def normWordsSpec : Spec [i64, i64, i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨a, na, b, nb, tab, tcap, out, ocap, ⟨⟩⟩ mem Q _ =>
    ∃ (xs ys ts os : List (BitVec 64)) (R : Mem 64 → Prop),
      (array64 a xs ⋆ array64 b ys ⋆ array64 tab ts ⋆ array64 out os ⋆ R) mem ∧
      xs.length = 2 * na.toNat ∧ ys.length = 2 * nb.toNat ∧ ts.length = 2 * tcap.toNat ∧
      os.length = 2 * ocap.toNat ∧ na.toNat < 2 ^ 58 ∧ nb.toNat < 2 ^ 58 ∧
      tcap.toNat < 2 ^ 59 ∧ ocap.toNat < 2 ^ 59 ∧
      ∀ (r : BitVec 64) (ts' os' : List (BitVec 64)) (mem' : Mem 64),
        ts'.length = ts.length → os'.length = os.length →
        (array64 a xs ⋆ array64 b ys ⋆ array64 tab ts' ⋆ array64 out os' ⋆ R) mem' →
        (r ≠ 18446744073709551615#64 → 2 * r.toNat ≤ os.length ∧
          PolyEq (toLC (recsW os' r.toNat)) (toLC (recsW xs na.toNat))
            (toLC (recsW ys nb.toNat))) →
        Q (r, ()) mem'

/-- `poly_norm` on byte buffers. Unless it returns `~0`, it returns the number `r` of output
records, and `PolyEq out a b` for the records of the three byte strings; the output `ob'` is the
first half of `work`. -/
def normSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨a, alen, b, blen, work, worklen, ⟨⟩⟩ mem Q _ =>
    ∃ (ab bb wb : List UInt8) (R : Mem 64 → Prop),
      (bytes a ab ⋆ bytes b bb ⋆ bytes work wb ⋆ R) mem ∧
      alen.toNat = ab.length ∧ blen.toNat = bb.length ∧ worklen.toNat = wb.length ∧
      ab.length < 2 ^ 60 ∧ bb.length < 2 ^ 60 ∧ wb.length < 2 ^ 60 ∧
      ∀ (r : BitVec 64) (ob' : List UInt8) (F : Mem 64 → Prop) (mem' : Mem 64),
        ob'.length = wb.length / 2 → (bytes work ob' ⋆ F) mem' →
        (r ≠ 18446744073709551615#64 → 16 * r.toNat ≤ ob'.length ∧
          PolyEq (lcB ob' r.toNat) (lcB ab (ab.length / 16)) (lcB bb (bb.length / 16))) →
        Q (r, ()) mem'

end

end PolyNorm
