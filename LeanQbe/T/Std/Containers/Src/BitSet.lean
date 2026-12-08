/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Std.Alloc.Src.HeaderElab

/-!
# `C0BitSet`: Verified Dynamic-Capacity BitSet in Extended C0 (`Std/Containers/Src/BitSet.lean`)

Caller-backed compact 64-bit word bitset (`C0BitSet`, 24 bytes, naturally aligned) with:
- SWAR popcount (`c0_swar_popcnt64`) — pure integer ALU instructions, 100% dual-arch
  (`x86-64` and `AArch64` `.byteSem`, avoiding `.popcnt` which is absent from `Arm64.Isel`)
- Bit operations: `init`, `clear`, `test`, `set`, `clr`, `count`, `next_set` (via `c0_ctz64`),
  `union`, `inter`
- Bytecode/harness drivers `c0_bitset_exec` (4-arg `NativeProc`) and `c0_bitset_fi6` (6-arg
  `FastInterp` `Verified6` entrypoint).

Strictly data-pure (`0` public `*Proof*`/`*Spec*`/`*Lemmas*`/`Amd64`/`Arm64`/`Kraken` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.Containers.Src.BitSet

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Std.Alloc.Src

@[expose] public section

c0_header! "c0_std_bitset.h" "
#define C0_BITSET_NONE 0xFFFFFFFFFFFFFFFFULL

typedef struct {
  u64 words;
  u64 nbits;
  u64 nwords;
} C0BitSet;

_Static_assert(sizeof(C0BitSet) == 24, \"C0BitSet must be 24 bytes\");
_Static_assert(offsetof(C0BitSet, words) == 0, \"C0BitSet.words offset\");
_Static_assert(offsetof(C0BitSet, nbits) == 8, \"C0BitSet.nbits offset\");
_Static_assert(offsetof(C0BitSet, nwords) == 16, \"C0BitSet.nwords offset\");
"

c0_alloc_c0! c0BitSet "
#include \"c0.h\"
#include \"c0_std_bitset.h\"

u64 c0_swar_popcnt64(u64 x) {
  u64 x1 = x - ((x >> 1ULL) & 0x5555555555555555ULL);
  u64 x2 = (x1 & 0x3333333333333333ULL) + ((x1 >> 2ULL) & 0x3333333333333333ULL);
  u64 x3 = (x2 + (x2 >> 4ULL)) & 0x0f0f0f0f0f0f0f0fULL;
  return (x3 * 0x0101010101010101ULL) >> 56ULL;
}

void c0_bitset_clear(C0BitSet* bs) {
  u64 nw = bs->nwords;
  u64* words = (u64*)(bs->words);
  u64 i = 0ULL;
  while (i < nw) {
    words[i] = 0ULL;
    i = i + 1ULL;
  }
}

u64 c0_bitset_init(C0BitSet* bs, u64* words, u64 nbits) {
  u64 nw = 0ULL;
  if (nbits > 0ULL) {
    nw = ((nbits - 1ULL) >> 6ULL) + 1ULL;
  }
  bs->words = (u64)words;
  bs->nbits = nbits;
  bs->nwords = nw;
  c0_bitset_clear(bs);
  return nw;
}

u64 c0_bitset_test(C0BitSet* bs, u64 idx) {
  if (idx >= bs->nbits) {
    return 0ULL;
  }
  u64* words = (u64*)(bs->words);
  u64 w = words[idx >> 6ULL];
  return (w >> (idx & 63ULL)) & 1ULL;
}

u64 c0_bitset_set(C0BitSet* bs, u64 idx) {
  if (idx >= bs->nbits) {
    return 0ULL;
  }
  u64 wi = idx >> 6ULL;
  u64 sh = idx & 63ULL;
  u64 mask = 1ULL << sh;
  u64* words = (u64*)(bs->words);
  u64 w = words[wi];
  u64 prev = (w >> sh) & 1ULL;
  words[wi] = w | mask;
  return prev;
}

u64 c0_bitset_clr(C0BitSet* bs, u64 idx) {
  if (idx >= bs->nbits) {
    return 0ULL;
  }
  u64 wi = idx >> 6ULL;
  u64 sh = idx & 63ULL;
  u64 mask = 1ULL << sh;
  u64* words = (u64*)(bs->words);
  u64 w = words[wi];
  u64 prev = (w >> sh) & 1ULL;
  words[wi] = w & (~mask);
  return prev;
}

u64 c0_bitset_count(C0BitSet* bs) {
  u64 nw = bs->nwords;
  u64* words = (u64*)(bs->words);
  u64 acc = 0ULL;
  u64 i = 0ULL;
  while (i < nw) {
    acc = acc + c0_swar_popcnt64(words[i]);
    i = i + 1ULL;
  }
  return acc;
}

u64 c0_bitset_next_set(C0BitSet* bs, u64 start) {
  u64 nbits = bs->nbits;
  if (start >= nbits) {
    return C0_BITSET_NONE;
  }
  u64 nw = bs->nwords;
  u64* words = (u64*)(bs->words);
  u64 wi = start >> 6ULL;
  u64 sh = start & 63ULL;
  u64 w0 = (words[wi] >> sh) << sh;
  if (w0 != 0ULL) {
    u64 cand = (wi << 6ULL) + c0_ctz64(w0);
    if (cand < nbits) {
      return cand;
    }
    return C0_BITSET_NONE;
  }
  wi = wi + 1ULL;
  while (wi < nw) {
    u64 w = words[wi];
    if (w != 0ULL) {
      u64 cand2 = (wi << 6ULL) + c0_ctz64(w);
      if (cand2 < nbits) {
        return cand2;
      }
      return C0_BITSET_NONE;
    }
    wi = wi + 1ULL;
  }
  return C0_BITSET_NONE;
}

u64 c0_bitset_union(C0BitSet* dst, C0BitSet* src) {
  if (dst->nbits != src->nbits) {
    return 0ULL;
  }
  u64 nw = dst->nwords;
  u64* dw = (u64*)(dst->words);
  u64* sw = (u64*)(src->words);
  u64 i = 0ULL;
  while (i < nw) {
    dw[i] = dw[i] | sw[i];
    i = i + 1ULL;
  }
  return 1ULL;
}

u64 c0_bitset_inter(C0BitSet* dst, C0BitSet* src) {
  if (dst->nbits != src->nbits) {
    return 0ULL;
  }
  u64 nw = dst->nwords;
  u64* dw = (u64*)(dst->words);
  u64* sw = (u64*)(src->words);
  u64 i = 0ULL;
  while (i < nw) {
    dw[i] = dw[i] & sw[i];
    i = i + 1ULL;
  }
  return 1ULL;
}

u64 c0_bitset_exec(u64 ops, u64 ops_len, u64 work, u64 work_cap) {
  if (work_cap < 128ULL) {
    if (work != 0ULL && work_cap >= 16ULL) {
      ((u64*)work)[0] = 0ULL;
      ((u64*)work)[1] = 0ULL;
    }
    return 0ULL;
  }
  C0BitSet* bs1 = (C0BitSet*)(work + 16ULL);
  C0BitSet* bs2 = (C0BitSet*)(work + 40ULL);
  u64* w1 = (u64*)(work + 64ULL);
  u64* w2 = (u64*)(work + 96ULL);
  c0_bitset_init(bs1, w1, 256ULL);
  c0_bitset_init(bs2, w2, 256ULL);
  u64 nops = ops_len >> 4ULL;
  u64* op_words = (u64*)ops;
  u64 acc = 0ULL;
  u64 oi = 0ULL;
  while (oi < nops) {
    u64 base = oi << 1ULL;
    u64 code = op_words[base];
    u64 arg = op_words[base + 1ULL];
    u64 res = 0ULL;
    if (code == 0ULL) {
      res = c0_bitset_set(bs1, arg);
    } else if (code == 1ULL) {
      res = c0_bitset_clr(bs1, arg);
    } else if (code == 2ULL) {
      res = c0_bitset_test(bs1, arg);
    } else if (code == 3ULL) {
      res = c0_bitset_count(bs1);
    } else if (code == 4ULL) {
      res = c0_bitset_next_set(bs1, arg);
    } else if (code == 5ULL) {
      res = c0_bitset_set(bs2, arg);
    } else if (code == 6ULL) {
      res = c0_bitset_union(bs1, bs2);
    } else if (code == 7ULL) {
      res = c0_bitset_inter(bs1, bs2);
    } else if (code == 8ULL) {
      c0_bitset_clear(bs1);
      res = 1ULL;
    } else {
      u64 nb = arg & 255ULL;
      res = c0_bitset_init(bs1, w1, nb);
      c0_bitset_init(bs2, w2, nb);
    }
    acc = (acc * 1315423911ULL) ^ (res + (oi * 17ULL) + 1ULL);
    oi = oi + 1ULL;
  }
  u64 cnt = c0_bitset_count(bs1);
  ((u64*)work)[0] = acc;
  ((u64*)work)[1] = cnt;
  return acc;
}

u64 c0_bitset_fi6(u64 p1, u64 l1, u64 p2, u64 l2, u64 po, u64 outlen) {
  u64 acc = c0_bitset_exec(p1, l1, p2, l2);
  if (outlen >= 16ULL) {
    if (l2 >= 16ULL) {
      ((u64*)po)[0] = ((u64*)p2)[0];
      ((u64*)po)[1] = ((u64*)p2)[1];
    } else {
      ((u64*)po)[0] = 0ULL;
      ((u64*)po)[1] = 0ULL;
    }
  }
  return acc;
}
"

def c0BitSetMod : Module :=
  { fns := c0BitSet_fns }

theorem c0BitSetMod_exits : c0BitSetMod.exits = [] := rfl

theorem c0BitSetMod_fns_wf : ∀ fn ∈ c0BitSetMod.fns, fn.Wf := by
  intro fn hfn
  simp only [c0BitSetMod, c0BitSet_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
  rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c0_swar_popcnt64_wf
  · exact c0_bitset_clear_wf
  · exact c0_bitset_init_wf
  · exact c0_bitset_test_wf
  · exact c0_bitset_set_wf
  · exact c0_bitset_clr_wf
  · exact c0_bitset_count_wf
  · exact c0_bitset_next_set_wf
  · exact c0_bitset_union_wf
  · exact c0_bitset_inter_wf
  · exact c0_bitset_exec_wf
  · exact c0_bitset_fi6_wf

theorem c0BitSetMod_checkAcyclic : c0BitSetMod.checkAcyclic = true := by
  c0_alloc_kernel_rfl

end

end LeanQbe.T.Std.Containers.Src.BitSet
