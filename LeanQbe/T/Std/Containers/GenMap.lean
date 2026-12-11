/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Containers.GenVec

/-!
# Typed `C0++` Hash Map, Hash Set & Undo Trail Meta-Generators (`Std.Containers.GenMap`)

Generates zero-template, UBSan-clean `C0++` associative and backtracking containers:
1. `FxMap_<K, V>`: open-addressed Robin-Hood hash map with backward-shift deletion (0
   tombstones, 0 sentinel keys, deterministic 64-bit FxHash/SplitMix avalanche, power-of-2 mask)
   over caller-provided slot buffers OR `C0Alloc` (`C0Heap *`) page-buddy reallocation.
2. `FxSet_<K>`: open-addressed Robin-Hood hash set over caller-provided slot buffers OR `C0Alloc`.
3. `UndoTrail_<T>`: LIFO undo-log + checkpoint/rollback stack (`checkpoint`, `pop_if_above`,
   `rollback_scope`, `rollback_to_level`, `truncate`) for backtrackable E-graphs and LIRA solvers.

All generated methods obey C0 ABI limits (`<= 5` args), acyclic callees-first order, `0`
recursion, and bounded loops (`steps < cap`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.Containers

@[expose] public section

/-! ## 1. Configuration Structures & Layout Helpers -/

/-- Configuration for emitting a typed open-addressed Robin-Hood `FxMap_<K, V>`. -/
structure FxMapConfig where
  name : String
  keyTy : String
  valTy : String
  keyBytes : Option Nat := none
  valBytes : Option Nat := none
  valIsScalar : Option Bool := none
  slotName? : Option String := none
  withC0Alloc : Bool := false
  withRaiiGuard : Bool := false
  ns? : Option String := none
  emitAllocPreamble : Bool := true
  deriving Repr, BEq, Inhabited

/-- Configuration for emitting a typed open-addressed Robin-Hood `FxSet_<K>`. -/
structure FxSetConfig where
  name : String
  keyTy : String
  keyBytes : Option Nat := none
  slotName? : Option String := none
  withC0Alloc : Bool := false
  withRaiiGuard : Bool := false
  ns? : Option String := none
  emitAllocPreamble : Bool := true
  deriving Repr, BEq, Inhabited

/-- Configuration for emitting a typed LIFO `UndoTrail_<T>` checkpoint/rollback stack. -/
structure UndoTrailConfig where
  name : String
  elemTy : String
  elemBytes : Option Nat := none
  elemIsScalar : Option Bool := none
  withC0Alloc : Bool := false
  withRaiiGuard : Bool := false
  ns? : Option String := none
  emitAllocPreamble : Bool := true
  deriving Repr, BEq, Inhabited

def FxMapConfig.slotName (cfg : FxMapConfig) : String :=
  cfg.slotName?.getD s!"{cfg.name}_Slot"

def FxSetConfig.slotName (cfg : FxSetConfig) : String :=
  cfg.slotName?.getD s!"{cfg.name}_Slot"

def FxMapConfig.resolvedKeyBytes (cfg : FxMapConfig) : Nat :=
  cfg.keyBytes.getD (inferC0ElemLayout cfg.keyTy).1

def FxMapConfig.resolvedValBytes (cfg : FxMapConfig) : Nat :=
  cfg.valBytes.getD (inferC0ElemLayout cfg.valTy).1

def FxMapConfig.resolvedValIsScalar (cfg : FxMapConfig) : Bool :=
  cfg.valIsScalar.getD (inferC0ElemLayout cfg.valTy).2

def FxSetConfig.resolvedKeyBytes (cfg : FxSetConfig) : Nat :=
  cfg.keyBytes.getD (inferC0ElemLayout cfg.keyTy).1

def UndoTrailConfig.resolvedElemBytes (cfg : UndoTrailConfig) : Nat :=
  cfg.elemBytes.getD (inferC0ElemLayout cfg.elemTy).1

def UndoTrailConfig.resolvedIsScalar (cfg : UndoTrailConfig) : Bool :=
  cfg.elemIsScalar.getD (inferC0ElemLayout cfg.elemTy).2

def alignOfBytes (b : Nat) : Nat :=
  if b >= 8 then 8 else if b >= 4 then 4 else if b >= 2 then 2 else 1

def alignUpBytes (off al : Nat) : Nat :=
  if al <= 1 then off else ((off + al - 1) / al) * al

def isKnownC0ScalarOrPtr (tyStr : String) : Bool :=
  let t := tyStr.trimAscii.toString
  t.endsWith "*" ||
  t ∈ ["bool", "_Bool", "u8", "i8", "uint8_t", "int8_t",
       "u16", "i16", "uint16_t", "int16_t",
       "u32", "i32", "uint32_t", "int32_t",
       "u64", "i64", "uint64_t", "int64_t", "size_t", "uintptr_t", "intptr_t"]

def FxMapConfig.slotLayout (cfg : FxMapConfig) : List String × Nat :=
  let kb := cfg.resolvedKeyBytes
  let vb := cfg.resolvedValBytes
  let ka := alignOfBytes kb
  let va := alignOfBytes vb
  let al := Nat.max 4 (Nat.max ka va)
  let (f0, b0, f1, b1, a1) :=
    if ka >= va then
      (s!"  {cfg.keyTy} key;", kb, s!"  {cfg.valTy} val;", vb, va)
    else
      (s!"  {cfg.valTy} val;", vb, s!"  {cfg.keyTy} key;", kb, ka)
  let off1 := alignUpBytes b0 a1
  let offPsl := alignUpBytes (off1 + b1) 4
  let slotBytes := alignUpBytes (offPsl + 4) al
  ([f0, f1, "  u32 psl;"], slotBytes)

def FxSetConfig.slotLayout (cfg : FxSetConfig) : List String × Nat :=
  let kb := cfg.resolvedKeyBytes
  let al := Nat.max 4 (alignOfBytes kb)
  let offPsl := alignUpBytes kb 4
  let slotBytes := alignUpBytes (offPsl + 4) al
  ([s!"  {cfg.keyTy} key;", "  u32 psl;"], slotBytes)

def emitFxHashBody (keyTy : String) : List String :=
  let toU64 :=
    if keyTy.trimAscii.toString.endsWith "*" then "reinterpret_cast<u64>(k)"
    else "static_cast<u64>(k)"
  [ s!"  static inline u64 hash_key({keyTy} k) \{"
  , s!"    u64 x = {toU64};"
  , "    x = (x ^ (x >> 30ULL)) * 0xbf58476d1ce4e5b9ULL;"
  , "    x = (x ^ (x >> 27ULL)) * 0x94d049bb133111ebULL;"
  , "    x = x ^ (x >> 31ULL);"
  , "    return x;"
  , "  }" ]

def emitPow2Helpers : List String :=
  [ "  static inline u32 pow2_floor(u32 n) {"
  , "    if (n == 0u) {"
  , "      return 0u;"
  , "    }"
  , "    return 1u << (31u - c0_clz32(n));"
  , "  }"
  , ""
  , "  static inline u32 cap_for_load(u32 min_entries) {"
  , "    u64 need = (static_cast<u64>(min_entries) * 4ULL + 2ULL) / 3ULL;"
  , "    if (need < 4ULL) {"
  , "      need = 4ULL;"
  , "    }"
  , "    if (need > 0x80000000ULL) {"
  , "      return 0u;"
  , "    }"
  , "    u64 p = 4ULL;"
  , "    while (p < need) {"
  , "      p = p * 2ULL;"
  , "    }"
  , "    return static_cast<u32>(p);"
  , "  }" ]

def emitHeapFreePtrCheck (ptrExpr : String) : List String :=
  emitBuddyFreePtr "h" ptrExpr

/-- Shared Robin-Hood `insert_into` emitter for `FxMap` (`valTy? = some V`) and `FxSet` (`none`). -/
def emitFxTableInsertInto (Slot K : String) (valTy? : Option String) : List String :=
  let (retTy, failR, foundR, insR) := match valTy? with
    | some _ => ("bool", "false", "true", "true")
    | none => ("u32", "0u", "2u", "1u")
  let sig := match valTy? with
    | some V =>
      s!"  static {retTy} insert_into({Slot} * tbl, u32 tbl_cap, " ++
      s!"u32 * len_ptr, {K} key, {V} val) \{"
    | none => s!"  static {retTy} insert_into({Slot} * tbl, u32 tbl_cap, u32 * len_ptr, {K} key) \{"
  let optVal (l : List String) := if valTy?.isSome then l else []
  [ sig
  , "    if (tbl == nullptr || tbl_cap == 0u || len_ptr == nullptr) {"
  , s!"      return {failR};"
  , "    }"
  , "    u32 mask = tbl_cap - 1u;"
  , "    u32 cur_len = *len_ptr;"
  , "    u64 next_len64 = static_cast<u64>(cur_len) + 1ULL;"
  , "    bool has_room = (next_len64 < static_cast<u64>(tbl_cap)) &&"
  , "      (next_len64 * 4ULL <= static_cast<u64>(tbl_cap) * 3ULL);"
  , "    u32 idx = static_cast<u32>(hash_key(key)) & mask;"
  , s!"    {K} cur_k = key;"
  ] ++ (match valTy? with | some V => [s!"    {V} cur_v = val;"] | none => []) ++
  [ "    u32 cur_psl = 1u;"
  , "    u32 steps = 0u;"
  , "    if (!has_room) {"
  , "      while (steps < tbl_cap) {"
  , "        u32 p = tbl[idx].psl;"
  , "        if (p == 0u || cur_psl > p) {"
  , s!"          return {failR};"
  , "        }"
  , "        if (p == cur_psl && tbl[idx].key == cur_k) {"
  ] ++ optVal ["          tbl[idx].val = cur_v;"] ++
  [ s!"          return {foundR};"
  , "        }"
  , "        idx = (idx + 1u) & mask;"
  , "        cur_psl = cur_psl + 1u;"
  , "        steps = steps + 1u;"
  , "      }"
  , s!"      return {failR};"
  , "    }"
  , "    while (steps < tbl_cap) {"
  , "      u32 p = tbl[idx].psl;"
  , "      if (p == 0u) {"
  , "        tbl[idx].key = cur_k;"
  ] ++ optVal ["        tbl[idx].val = cur_v;"] ++
  [ "        tbl[idx].psl = cur_psl;"
  , "        *len_ptr = cur_len + 1u;"
  , s!"        return {insR};"
  , "      }"
  , "      if (p == cur_psl && tbl[idx].key == cur_k) {"
  ] ++ optVal ["        tbl[idx].val = cur_v;"] ++
  [ s!"        return {foundR};"
  , "      }"
  , "      if (p < cur_psl) {"
  , s!"        {K} tmp_k = tbl[idx].key;"
  ] ++ (match valTy? with | some V => [s!"        {V} tmp_v = tbl[idx].val;"] | none => []) ++
  [ "        tbl[idx].key = cur_k;"
  ] ++ optVal ["        tbl[idx].val = cur_v;"] ++
  [ "        tbl[idx].psl = cur_psl;"
  , "        cur_k = tmp_k;"
  ] ++ optVal ["        cur_v = tmp_v;"] ++
  [ "        cur_psl = p;"
  , "      }"
  , "      idx = (idx + 1u) & mask;"
  , "      cur_psl = cur_psl + 1u;"
  , "      steps = steps + 1u;"
  , "    }"
  , s!"    return {failR};"
  , "  }" ]

/-- Shared `C0Alloc` rehash/init/reserve/insert/free heap methods for `FxMap` & `FxSet`. -/
def emitFxTableHeapMethods (Slot K : String) (valTy? : Option String) : List String :=
  let reinsertCond :=
    if valTy?.isSome then
      "        if (!insert_into(slots, cap, &len, old_slots[i].key, old_slots[i].val)) {"
    else "        if (insert_into(slots, cap, &len, old_slots[i].key) == 0u) {"
  let insertHeapLines := match valTy? with
    | some V =>
      [ s!"  bool insert_heap(C0Heap * h, {K} key, {V} val) \{"
      , "    if (insert_into(slots, cap, &len, key, val)) {"
      , "      return true;"
      , "    }"
      , "    u32 next_cap = (cap < 4u) ? 16u : ((cap <= 0x40000000u) ? (cap * 2u) : 0u);"
      , "    if (next_cap == 0u || !rehash_heap(h, next_cap)) {"
      , "      return false;"
      , "    }"
      , "    return insert_into(slots, cap, &len, key, val);"
      , "  }" ]
    | none =>
      [ s!"  u32 insert_heap_status(C0Heap * h, {K} key) \{"
      , "    u32 rc = insert_into(slots, cap, &len, key);"
      , "    if (rc != 0u) {"
      , "      return rc;"
      , "    }"
      , "    u32 next_cap = (cap < 4u) ? 16u : ((cap <= 0x40000000u) ? (cap * 2u) : 0u);"
      , "    if (next_cap == 0u || !rehash_heap(h, next_cap)) {"
      , "      return 0u;"
      , "    }"
      , "    return insert_into(slots, cap, &len, key);"
      , "  }"
      , ""
      , s!"  bool insert_heap(C0Heap * h, {K} key) \{"
      , "    return insert_heap_status(h, key) != 0u;"
      , "  }" ]
  let rehashReq :=
    [ "    u32 req_cap = cap_for_load(min_entries);"
    , "    if (req_cap == 0u) {"
    , "      return false;"
    , "    }"
    , "    return rehash_heap(h, req_cap);" ]
  [ "  bool rehash_heap(C0Heap * h, u32 min_cap) {"
  , "    if (h == nullptr) {"
  , "      return false;"
  , "    }"
  , "    u32 req_cap = pow2_floor(min_cap);"
  , "    if (req_cap < 4u) {"
  , "      req_cap = 4u;"
  , "    }"
  , "    u64 next_len64 = static_cast<u64>(len) + 1ULL;"
  , "    if (static_cast<u64>(req_cap) * 3ULL < next_len64 * 4ULL) {"
  , "      return false;"
  , "    }"
  , s!"    u64 slot_bytes = static_cast<u64>(sizeof({Slot}));"
  , "    if (slot_bytes == 0ULL) {"
  , "      return false;"
  , "    }"
  , "    if (static_cast<u64>(req_cap) > (0xFFFFFFFFFFFFFFFFULL / slot_bytes)) {"
  , "      return false;"
  , "    }"
  , "    u64 need_bytes = static_cast<u64>(req_cap) * slot_bytes;"
  ] ++ emitBuddyOrderAlloc "need_bytes" ++
  [ "    u64 raw_cap64 = blk_bytes / slot_bytes;"
  , "    if (raw_cap64 > 0x80000000ULL) {"
  , "      raw_cap64 = 0x80000000ULL;"
  , "    }"
  , "    u32 new_cap = pow2_floor(static_cast<u32>(raw_cap64));"
  , "    if (new_cap < req_cap) {"
  , "      c0_buddy_free(h, pidx, ord);"
  , "      return false;"
  , "    }"
  , s!"    {Slot} * new_slots = reinterpret_cast<{Slot} *>(blk_addr);"
  , "    for (u32 i = 0u; i < new_cap; i = i + 1u) {"
  , "      new_slots[i].psl = 0u;"
  , "    }"
  , "    u32 old_len = len;"
  , "    u32 old_cap = cap;"
  , s!"    {Slot} * old_slots = slots;"
  , "    slots = new_slots;"
  , "    len = 0u;"
  , "    cap = new_cap;"
  , "    for (u32 i = 0u; i < old_cap; i = i + 1u) {"
  , "      if (old_slots[i].psl != 0u) {"
  , reinsertCond
  , "          slots = old_slots;"
  , "          len = old_len;"
  , "          cap = old_cap;"
  , "          c0_buddy_free(h, pidx, ord);"
  , "          return false;"
  , "        }"
  , "      }"
  , "    }"
  ] ++ emitHeapFreePtrCheck "old_slots" ++
  [ "    return true;"
  , "  }"
  , ""
  , "  bool init_heap(C0Heap * h, u32 min_entries) {"
  ] ++ emitPtrResetStmts "slots" ++ rehashReq ++
  [ "  }"
  , ""
  , "  bool reserve_heap(C0Heap * h, u32 min_entries) {"
  , "    if (static_cast<u64>(min_entries) * 4ULL <= static_cast<u64>(cap) * 3ULL && cap >= 4u) {"
  , "      return true;"
  , "    }"
  ] ++ rehashReq ++
  [ "  }"
  , ""
  ] ++ insertHeapLines ++
  [ ""
  , "  void free_heap(C0Heap * h) {"
  ] ++ emitHeapFreePtrCheck "slots" ++ emitPtrResetStmts "slots" ++
  [ "  }" ]

/-- Shared Robin-Hood table struct/guard emitter for `FxMap` & `FxSet`. -/
def genFxTableCpp0 (nm sn K : String) (slotFlds : List String) (slotBytes : Nat)
    (emitStaticAssert withC0Alloc withRaiiGuard emitAllocPreamble : Bool)
    (ns? : Option String) (insertIntoLines extraOpsLines heapLines : List String)
    (guardVar ctorArg : String) : String :=
  let assertLines :=
    if emitStaticAssert then
      [ s!"static_assert(sizeof({sn}) == {slotBytes}ULL, \"{sn} LP64 size mismatch\");" ]
    else []
  let bodyLines : List String :=
    [ s!"struct {sn} \{" ] ++ slotFlds ++
    [ "};" ] ++ assertLines ++
    [ ""
    , s!"struct {nm} \{"
    , s!"  {sn} * slots;"
    , "  u32 len;"
    , "  u32 cap;"
    , ""
    ] ++ emitFxHashBody K ++ [""] ++ emitPow2Helpers ++ [""] ++ insertIntoLines ++
    [ ""
    , s!"  void init({sn} * buf, u32 init_cap) \{"
    , "    u32 pcap = pow2_floor(init_cap);"
    , "    if (buf == nullptr || pcap < 2u) {"
    ] ++ (emitPtrResetStmts "slots").map ("  " ++ ·) ++
    [ "      return;"
    , "    }"
    , "    slots = buf;"
    , "    len = 0u;"
    , "    cap = pcap;"
    , "    for (u32 i = 0u; i < pcap; i = i + 1u) {"
    , "      slots[i].psl = 0u;"
    , "    }"
    , "  }"
    , ""
    , "  void init_empty() {"
    ] ++ emitPtrResetStmts "slots" ++
    [ "  }"
    , ""
    , "  u32 size() const { return len; }"
    , "  u32 capacity() const { return cap; }"
    , "  bool empty() const { return len == 0u; }"
    , ""
    , "  void clear() {"
    , "    for (u32 i = 0u; i < cap; i = i + 1u) {"
    , "      slots[i].psl = 0u;"
    , "    }"
    , "    len = 0u;"
    , "  }"
    , ""
    , "  void free() {"
    ] ++ emitPtrResetStmts "slots" ++
    [ "  }"
    , ""
    , "  bool reserve(u32 min_entries) const {"
    , "    return cap >= 2u &&"
    , "      static_cast<u64>(min_entries) < static_cast<u64>(cap) &&"
    , "      static_cast<u64>(min_entries) * 4ULL <= static_cast<u64>(cap) * 3ULL;"
    , "  }"
    , ""
    , s!"  u32 find_slot({K} key) const \{"
    , "    if (slots == nullptr || cap == 0u || len == 0u) {"
    , "      return cap;"
    , "    }"
    , "    u32 mask = cap - 1u;"
    , "    u32 idx = static_cast<u32>(hash_key(key)) & mask;"
    , "    u32 dist = 1u;"
    , "    u32 steps = 0u;"
    , "    while (steps < cap) {"
    , "      u32 p = slots[idx].psl;"
    , "      if (p == 0u || dist > p) {"
    , "        return cap;"
    , "      }"
    , "      if (p == dist && slots[idx].key == key) {"
    , "        return idx;"
    , "      }"
    , "      idx = (idx + 1u) & mask;"
    , "      dist = dist + 1u;"
    , "      steps = steps + 1u;"
    , "    }"
    , "    return cap;"
    , "  }"
    , ""
    , s!"  bool contains({K} key) const \{"
    , "    return find_slot(key) < cap;"
    , "  }"
    , ""
    ] ++ extraOpsLines ++
    (if withC0Alloc then [""] ++ heapLines else []) ++
    [ "};" ]
  let guardLines :=
    if withC0Alloc && withRaiiGuard then
      emitRaiiGuardClass nm guardVar ctorArg ["slots"] (emitPtrResetFlds "slots")
    else []
  wrapCpp0Container withC0Alloc emitAllocPreamble ns? (bodyLines ++ guardLines)

/-- Shared Robin-Hood backward-shift `remove(key)` emitter for `FxMap` & `FxSet`. -/
def emitFxTableRemove (K : String) (withVal : Bool) : List String :=
  [ s!"  bool remove({K} key) \{"
  , "    u32 found = find_slot(key);"
  , "    if (found >= cap) {"
  , "      return false;"
  , "    }"
  , "    u32 mask = cap - 1u;"
  , "    u32 cur = found;"
  , "    u32 steps = 0u;"
  , "    while (steps < cap) {"
  , "      u32 nxt = (cur + 1u) & mask;"
  , "      u32 np = slots[nxt].psl;"
  , "      if (np <= 1u) {"
  , "        slots[cur].psl = 0u;"
  , "        break;"
  , "      }"
  , "      slots[cur].key = slots[nxt].key;"
  ] ++ (if withVal then ["      slots[cur].val = slots[nxt].val;"] else []) ++
  [ "      slots[cur].psl = np - 1u;"
  , "      cur = nxt;"
  , "      steps = steps + 1u;"
  , "    }"
  , "    len = len - 1u;"
  , "    return true;"
  , "  }" ]

/-! ## 2. `FxMap_<K, V>` C++0 Source Generator -/

def emitFxMapInsertInto (Slot K V : String) : List String :=
  emitFxTableInsertInto Slot K (some V)

def emitFxMapHeapMethods (Slot K V : String) : List String :=
  emitFxTableHeapMethods Slot K (some V)

/-- Generate C++0 source defining `struct <cfg.name>_Slot` and `struct <cfg.name>`. -/
def genFxMapCpp0 (cfg : FxMapConfig) : String :=
  let sn := cfg.slotName
  let K := cfg.keyTy
  let V := cfg.valTy
  let (slotFlds, slotBytes) := cfg.slotLayout
  let valQuery :=
    if cfg.resolvedValIsScalar then
      [ s!"  optional<{V}> get({K} key) const \{"
      , "    u32 idx = find_slot(key);"
      , "    if (idx >= cap) {"
      , "      return std::nullopt;"
      , "    }"
      , s!"    return optional<{V}>::some(slots[idx].val);"
      , "  }" ]
    else []
  let mapOps := valQuery ++
    emitPtrLookupPair V s!"get_ptr({K} key)" s!"cget_ptr({K} key)"
      ["    u32 idx = find_slot(key);"] "idx" "cap" "&slots[idx].val" ++
    [ ""
    , s!"  bool insert({K} key, {V} val) \{"
    , "    return insert_into(slots, cap, &len, key, val);"
    , "  }"
    , "" ] ++ emitFxTableRemove K true
  genFxTableCpp0 cfg.name sn K slotFlds slotBytes
    (cfg.keyBytes.isNone && cfg.valBytes.isNone && isKnownC0ScalarOrPtr K && isKnownC0ScalarOrPtr V)
    cfg.withC0Alloc cfg.withRaiiGuard cfg.emitAllocPreamble cfg.ns?
    (emitFxMapInsertInto sn K V) mapOps (emitFxMapHeapMethods sn K V) "m_map" "m"

/-! ## 3. `FxSet_<K>` C++0 Source Generator -/

def emitFxSetInsertInto (Slot K : String) : List String :=
  emitFxTableInsertInto Slot K none

def emitFxSetHeapMethods (Slot K : String) : List String :=
  emitFxTableHeapMethods Slot K none

/-- Generate C++0 source defining `struct <cfg.name>_Slot` and `struct <cfg.name>`. -/
def genFxSetCpp0 (cfg : FxSetConfig) : String :=
  let sn := cfg.slotName
  let K := cfg.keyTy
  let (slotFlds, slotBytes) := cfg.slotLayout
  let setOps :=
    [ s!"  u32 insert_status({K} key) \{"
    , "    return insert_into(slots, cap, &len, key);"
    , "  }"
    , ""
    , s!"  bool insert({K} key) \{"
    , "    return insert_into(slots, cap, &len, key) != 0u;"
    , "  }"
    , "" ] ++ emitFxTableRemove K false
  genFxTableCpp0 cfg.name sn K slotFlds slotBytes
    (cfg.keyBytes.isNone && isKnownC0ScalarOrPtr K)
    cfg.withC0Alloc cfg.withRaiiGuard cfg.emitAllocPreamble cfg.ns?
    (emitFxSetInsertInto sn K) setOps (emitFxSetHeapMethods sn K) "m_set" "s"

/-! ## 4. `UndoTrail_<T>` C++0 Source Generator -/

def emitUndoResetFlds : List String :=
  emitPtrResetFlds "data" ++ ["marks = nullptr", "marks_len = 0u", "marks_cap = 0u"]

def emitUndoResetStmts : List String :=
  emitUndoResetFlds.map (s!"    {·};")

def emitUndoTrailAllocHelpers (T : String) (elemB : Nat) (isSc : Bool) : List String :=
  emitBuddyReserveMethod "reserve_data_heap" T "data" "cap" "len" "new_data" elemB isSc false ++
  [""] ++
  emitBuddyReserveMethod "reserve_marks_heap" "u32" "marks" "marks_cap" "marks_len" "new_marks"
    4 true false ++
  [ ""
  , "  void free_heap(C0Heap * h) {"
  ] ++ emitHeapFreePtrCheck "data" ++ emitHeapFreePtrCheck "marks" ++ emitUndoResetStmts ++
  [ "  }"
  , ""
  , "  bool init_heap(C0Heap * h, u32 min_data_cap, u32 min_marks_cap) {"
  ] ++ emitUndoResetStmts ++
  [ "    u32 d_req = (min_data_cap == 0u) ? 1u : min_data_cap;"
  , "    if (!reserve_data_heap(h, d_req)) {"
  , "      return false;"
  , "    }"
  , "    if (min_marks_cap > 0u && !reserve_marks_heap(h, min_marks_cap)) {"
  , "      free_heap(h);"
  , "      return false;"
  , "    }"
  , "    return true;"
  , "  }"
  , ""
  , "  bool checkpoint_heap(C0Heap * h) {"
  , "    if (marks_len >= marks_cap) {"
  , "      if (marks_len == 0xFFFFFFFFu || !reserve_marks_heap(h, marks_len + 1u)) {"
  , "        return false;"
  , "      }"
  , "    }"
  , "    marks[marks_len] = len;"
  , "    marks_len = marks_len + 1u;"
  , "    return true;"
  , "  }"
  , "" ] ++ emitLinearPushHeap T "reserve_data_heap" isSc true

/-- Generate C++0 source defining `struct <cfg.name>` LIFO undo trail + checkpoint stack. -/
def genUndoTrailCpp0 (cfg : UndoTrailConfig) : String :=
  let nm := cfg.name
  let T := cfg.elemTy
  let elemB := cfg.resolvedElemBytes
  let isSc := cfg.resolvedIsScalar
  let coreLines : List String :=
    [ s!"struct {nm} \{"
    , s!"  {T} * data;"
    , "  u32 len;"
    , "  u32 cap;"
    , "  u32 * marks;"
    , "  u32 marks_len;"
    , "  u32 marks_cap;"
    , ""
    , s!"  void init({T} * data_buf, u32 data_cap, u32 * marks_buf, u32 marks_cap_in) \{"
    , "    data = data_buf;"
    , "    len = 0u;"
    , "    cap = data_cap;"
    , "    marks = marks_buf;"
    , "    marks_len = 0u;"
    , "    marks_cap = marks_cap_in;"
    , "  }"
    , ""
    , s!"  void init_buf({T} * data_buf, u32 data_cap) \{"
    , "    data = data_buf;"
    , "    len = 0u;"
    , "    cap = data_cap;"
    , "    marks = nullptr;"
    , "    marks_len = 0u;"
    , "    marks_cap = 0u;"
    , "  }"
    , ""
    , "  u32 size() const { return len; }"
    , "  u32 capacity() const { return cap; }"
    , "  bool empty() const { return len == 0u; }"
    , "  u32 mark() const { return len; }"
    , "  u32 level() const { return marks_len; }"
    , ""
    , "  void clear() {"
    , "    len = 0u;"
    , "    marks_len = 0u;"
    , "  }"
    , ""
    , "  void free() {"
    ] ++ emitUndoResetStmts ++
    [ "  }"
    , ""
    ] ++ emitLinearElemOps T isSc true ++
    [ ""
    , "  bool truncate(u32 new_len) {"
    , "    if (new_len > len) {"
    , "      return false;"
    , "    }"
    , "    len = new_len;"
    , "    return true;"
    , "  }"
    , ""
    , "  bool checkpoint() {"
    , "    if (marks == nullptr || marks_len >= marks_cap) {"
    , "      return false;"
    , "    }"
    , "    marks[marks_len] = len;"
    , "    marks_len = marks_len + 1u;"
    , "    return true;"
    , "  }"
    , ""
    , "  optional<u32> pop_checkpoint() {"
    , "    if (marks_len == 0u) {"
    , "      return std::nullopt;"
    , "    }"
    , "    marks_len = marks_len - 1u;"
    , "    return optional<u32>::some(marks[marks_len]);"
    , "  }"
    , ""
    , "  bool rollback_scope() {"
    , "    if (marks_len == 0u) {"
    , "      return false;"
    , "    }"
    , "    marks_len = marks_len - 1u;"
    , "    u32 saved = marks[marks_len];"
    , "    if (saved <= len) {"
    , "      len = saved;"
    , "    }"
    , "    return true;"
    , "  }"
    , ""
    , "  optional<u32> pop_to_level(u32 target_lvl) {"
    , "    if (target_lvl >= marks_len) {"
    , "      return std::nullopt;"
    , "    }"
    , "    u32 saved = marks[target_lvl];"
    , "    marks_len = target_lvl;"
    , "    return optional<u32>::some(saved);"
    , "  }"
    , ""
    , "  bool rollback_to_level(u32 target_lvl) {"
    , "    if (target_lvl >= marks_len) {"
    , "      return false;"
    , "    }"
    , "    u32 saved = marks[target_lvl];"
    , "    marks_len = target_lvl;"
    , "    if (saved <= len) {"
    , "      len = saved;"
    , "    }"
    , "    return true;"
    , "  }"
    ] ++
    (if cfg.withC0Alloc then [""] ++ emitUndoTrailAllocHelpers T elemB isSc else []) ++
    [ "};" ]
  let guardLines :=
    if cfg.withC0Alloc && cfg.withRaiiGuard then
      emitRaiiGuardClass nm "m_trail" "t" ["data", "marks"] emitUndoResetFlds
    else []
  wrapCpp0Container cfg.withC0Alloc cfg.emitAllocPreamble cfg.ns? (coreLines ++ guardLines)

end

end LeanQbe.T.Std.Containers
