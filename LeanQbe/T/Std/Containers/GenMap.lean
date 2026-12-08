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

/-! ## 2. `FxMap_<K, V>` C++0 Source Generator -/

def emitFxMapInsertInto (Slot K V : String) : List String :=
  [ s!"  static bool insert_into({Slot} * tbl, u32 tbl_cap, u32 * len_ptr, {K} key, {V} val) \{"
  , "    if (tbl == nullptr || tbl_cap == 0u || len_ptr == nullptr) {"
  , "      return false;"
  , "    }"
  , "    u32 mask = tbl_cap - 1u;"
  , "    u32 cur_len = *len_ptr;"
  , "    u64 next_len64 = static_cast<u64>(cur_len) + 1ULL;"
  , "    bool has_room = (next_len64 < static_cast<u64>(tbl_cap)) &&"
  , "      (next_len64 * 4ULL <= static_cast<u64>(tbl_cap) * 3ULL);"
  , "    u32 idx = static_cast<u32>(hash_key(key)) & mask;"
  , s!"    {K} cur_k = key;"
  , s!"    {V} cur_v = val;"
  , "    u32 cur_psl = 1u;"
  , "    u32 steps = 0u;"
  , "    if (!has_room) {"
  , "      while (steps < tbl_cap) {"
  , "        u32 p = tbl[idx].psl;"
  , "        if (p == 0u || cur_psl > p) {"
  , "          return false;"
  , "        }"
  , "        if (p == cur_psl && tbl[idx].key == cur_k) {"
  , "          tbl[idx].val = cur_v;"
  , "          return true;"
  , "        }"
  , "        idx = (idx + 1u) & mask;"
  , "        cur_psl = cur_psl + 1u;"
  , "        steps = steps + 1u;"
  , "      }"
  , "      return false;"
  , "    }"
  , "    while (steps < tbl_cap) {"
  , "      u32 p = tbl[idx].psl;"
  , "      if (p == 0u) {"
  , "        tbl[idx].key = cur_k;"
  , "        tbl[idx].val = cur_v;"
  , "        tbl[idx].psl = cur_psl;"
  , "        *len_ptr = cur_len + 1u;"
  , "        return true;"
  , "      }"
  , "      if (p == cur_psl && tbl[idx].key == cur_k) {"
  , "        tbl[idx].val = cur_v;"
  , "        return true;"
  , "      }"
  , "      if (p < cur_psl) {"
  , s!"        {K} tmp_k = tbl[idx].key;"
  , s!"        {V} tmp_v = tbl[idx].val;"
  , "        tbl[idx].key = cur_k;"
  , "        tbl[idx].val = cur_v;"
  , "        tbl[idx].psl = cur_psl;"
  , "        cur_k = tmp_k;"
  , "        cur_v = tmp_v;"
  , "        cur_psl = p;"
  , "      }"
  , "      idx = (idx + 1u) & mask;"
  , "      cur_psl = cur_psl + 1u;"
  , "      steps = steps + 1u;"
  , "    }"
  , "    return false;"
  , "  }" ]

def emitFxMapHeapMethods (Slot K V : String) : List String :=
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
  , "    u32 ord = 0u;"
  , "    while (ord < C0_NUM_ORDERS && (C0_PAGE_SIZE << static_cast<u64>(ord)) < need_bytes) {"
  , "      ord = ord + 1u;"
  , "    }"
  , "    if (ord >= C0_NUM_ORDERS) {"
  , "      return false;"
  , "    }"
  , "    u32 pidx = c0_buddy_alloc(h, ord);"
  , "    if (pidx == C0_NIL_PAGE) {"
  , "      return false;"
  , "    }"
  , "    u64 blk_addr = h->data_base + (static_cast<u64>(pidx) << C0_PAGE_SHIFT);"
  , "    u64 blk_bytes = C0_PAGE_SIZE << static_cast<u64>(ord);"
  , "    u64 raw_cap64 = blk_bytes / slot_bytes;"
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
  , "        if (!insert_into(slots, cap, &len, old_slots[i].key, old_slots[i].val)) {"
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
  , "    slots = nullptr;"
  , "    len = 0u;"
  , "    cap = 0u;"
  , "    u32 req_cap = cap_for_load(min_entries);"
  , "    if (req_cap == 0u) {"
  , "      return false;"
  , "    }"
  , "    return rehash_heap(h, req_cap);"
  , "  }"
  , ""
  , "  bool reserve_heap(C0Heap * h, u32 min_entries) {"
  , "    if (static_cast<u64>(min_entries) * 4ULL <= static_cast<u64>(cap) * 3ULL && cap >= 4u) {"
  , "      return true;"
  , "    }"
  , "    u32 req_cap = cap_for_load(min_entries);"
  , "    if (req_cap == 0u) {"
  , "      return false;"
  , "    }"
  , "    return rehash_heap(h, req_cap);"
  , "  }"
  , ""
  , s!"  bool insert_heap(C0Heap * h, {K} key, {V} val) \{"
  , "    if (insert_into(slots, cap, &len, key, val)) {"
  , "      return true;"
  , "    }"
  , "    u32 next_cap = (cap < 4u) ? 16u : ((cap <= 0x40000000u) ? (cap * 2u) : 0u);"
  , "    if (next_cap == 0u || !rehash_heap(h, next_cap)) {"
  , "      return false;"
  , "    }"
  , "    return insert_into(slots, cap, &len, key, val);"
  , "  }"
  , ""
  , "  void free_heap(C0Heap * h) {"
  ] ++ emitHeapFreePtrCheck "slots" ++
  [ "    slots = nullptr;"
  , "    len = 0u;"
  , "    cap = 0u;"
  , "  }" ]

/-- Generate C++0 source defining `struct <cfg.name>_Slot` and `struct <cfg.name>`. -/
def genFxMapCpp0 (cfg : FxMapConfig) : String :=
  let nm := cfg.name
  let sn := cfg.slotName
  let K := cfg.keyTy
  let V := cfg.valTy
  let (slotFlds, slotBytes) := cfg.slotLayout
  let hdr :=
    if cfg.withC0Alloc && cfg.emitAllocPreamble then c0AllocBuddyPreamble
    else ""
  let nsOpen := match cfg.ns? with | some ns => [s!"namespace {ns} \{"] | none => []
  let nsClose := match cfg.ns? with | some ns => [s!"} // namespace {ns}"] | none => []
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
  let emitStaticAssert :=
    cfg.keyBytes.isNone && cfg.valBytes.isNone &&
    isKnownC0ScalarOrPtr K && isKnownC0ScalarOrPtr V
  let assertLines : List String :=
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
    ] ++ emitFxHashBody K ++ [""] ++ emitPow2Helpers ++ [""] ++ emitFxMapInsertInto sn K V ++
    [ ""
    , s!"  void init({sn} * buf, u32 init_cap) \{"
    , "    u32 pcap = pow2_floor(init_cap);"
    , "    if (buf == nullptr || pcap < 2u) {"
    , "      slots = nullptr;"
    , "      len = 0u;"
    , "      cap = 0u;"
    , "      return;"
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
    , "    slots = nullptr;"
    , "    len = 0u;"
    , "    cap = 0u;"
    , "  }"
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
    , "    slots = nullptr;"
    , "    len = 0u;"
    , "    cap = 0u;"
    , "  }"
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
    ] ++ valQuery ++
    [ ""
    , s!"  {V} * get_ptr({K} key) \{"
    , "    u32 idx = find_slot(key);"
    , "    if (idx >= cap) {"
    , "      return nullptr;"
    , "    }"
    , "    return &slots[idx].val;"
    , "  }"
    , ""
    , s!"  const {V} * cget_ptr({K} key) const \{"
    , "    u32 idx = find_slot(key);"
    , "    if (idx >= cap) {"
    , "      return nullptr;"
    , "    }"
    , "    return &slots[idx].val;"
    , "  }"
    , ""
    , s!"  bool insert({K} key, {V} val) \{"
    , "    return insert_into(slots, cap, &len, key, val);"
    , "  }"
    , ""
    , s!"  bool remove({K} key) \{"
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
    , "      slots[cur].val = slots[nxt].val;"
    , "      slots[cur].psl = np - 1u;"
    , "      cur = nxt;"
    , "      steps = steps + 1u;"
    , "    }"
    , "    len = len - 1u;"
    , "    return true;"
    , "  }"
    ] ++
    (if cfg.withC0Alloc then [""] ++ emitFxMapHeapMethods sn K V else []) ++
    [ "};" ]
  let guardLines : List String :=
    if cfg.withC0Alloc && cfg.withRaiiGuard then
      [ ""
      , s!"class {nm}_Guard \{"
      , s!"  {nm} * m_map;"
      , "  C0Heap * m_heap;"
      , "public:"
      , s!"  {nm}_Guard({nm} * m, C0Heap * h) : m_map(m), m_heap(h) \{}"
      , "  ~" ++ nm ++ "_Guard() {"
      ] ++
      [ "    if (m_map != nullptr) {" ] ++
      emitBuddyFreePtr "m_heap" "m_map->slots" ++
      [ "      m_map->slots = nullptr;"
      , "      m_map->len = 0u;"
      , "      m_map->cap = 0u;"
      , "    }"
      , "  }"
      , "};" ]
    else []
  hdr ++ String.intercalate "\n" (nsOpen ++ bodyLines ++ guardLines ++ nsClose) ++ "\n"

/-! ## 3. `FxSet_<K>` C++0 Source Generator -/

def emitFxSetInsertInto (Slot K : String) : List String :=
  [ s!"  static u32 insert_into({Slot} * tbl, u32 tbl_cap, u32 * len_ptr, {K} key) \{"
  , "    if (tbl == nullptr || tbl_cap == 0u || len_ptr == nullptr) {"
  , "      return 0u;"
  , "    }"
  , "    u32 mask = tbl_cap - 1u;"
  , "    u32 cur_len = *len_ptr;"
  , "    u64 next_len64 = static_cast<u64>(cur_len) + 1ULL;"
  , "    bool has_room = (next_len64 < static_cast<u64>(tbl_cap)) &&"
  , "      (next_len64 * 4ULL <= static_cast<u64>(tbl_cap) * 3ULL);"
  , "    u32 idx = static_cast<u32>(hash_key(key)) & mask;"
  , s!"    {K} cur_k = key;"
  , "    u32 cur_psl = 1u;"
  , "    u32 steps = 0u;"
  , "    if (!has_room) {"
  , "      while (steps < tbl_cap) {"
  , "        u32 p = tbl[idx].psl;"
  , "        if (p == 0u || cur_psl > p) {"
  , "          return 0u;"
  , "        }"
  , "        if (p == cur_psl && tbl[idx].key == cur_k) {"
  , "          return 2u;"
  , "        }"
  , "        idx = (idx + 1u) & mask;"
  , "        cur_psl = cur_psl + 1u;"
  , "        steps = steps + 1u;"
  , "      }"
  , "      return 0u;"
  , "    }"
  , "    while (steps < tbl_cap) {"
  , "      u32 p = tbl[idx].psl;"
  , "      if (p == 0u) {"
  , "        tbl[idx].key = cur_k;"
  , "        tbl[idx].psl = cur_psl;"
  , "        *len_ptr = cur_len + 1u;"
  , "        return 1u;"
  , "      }"
  , "      if (p == cur_psl && tbl[idx].key == cur_k) {"
  , "        return 2u;"
  , "      }"
  , "      if (p < cur_psl) {"
  , s!"        {K} tmp_k = tbl[idx].key;"
  , "        tbl[idx].key = cur_k;"
  , "        tbl[idx].psl = cur_psl;"
  , "        cur_k = tmp_k;"
  , "        cur_psl = p;"
  , "      }"
  , "      idx = (idx + 1u) & mask;"
  , "      cur_psl = cur_psl + 1u;"
  , "      steps = steps + 1u;"
  , "    }"
  , "    return 0u;"
  , "  }" ]

def emitFxSetHeapMethods (Slot K : String) : List String :=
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
  , "    u32 ord = 0u;"
  , "    while (ord < C0_NUM_ORDERS && (C0_PAGE_SIZE << static_cast<u64>(ord)) < need_bytes) {"
  , "      ord = ord + 1u;"
  , "    }"
  , "    if (ord >= C0_NUM_ORDERS) {"
  , "      return false;"
  , "    }"
  , "    u32 pidx = c0_buddy_alloc(h, ord);"
  , "    if (pidx == C0_NIL_PAGE) {"
  , "      return false;"
  , "    }"
  , "    u64 blk_addr = h->data_base + (static_cast<u64>(pidx) << C0_PAGE_SHIFT);"
  , "    u64 blk_bytes = C0_PAGE_SIZE << static_cast<u64>(ord);"
  , "    u64 raw_cap64 = blk_bytes / slot_bytes;"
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
  , "        if (insert_into(slots, cap, &len, old_slots[i].key) == 0u) {"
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
  , "    slots = nullptr;"
  , "    len = 0u;"
  , "    cap = 0u;"
  , "    u32 req_cap = cap_for_load(min_entries);"
  , "    if (req_cap == 0u) {"
  , "      return false;"
  , "    }"
  , "    return rehash_heap(h, req_cap);"
  , "  }"
  , ""
  , "  bool reserve_heap(C0Heap * h, u32 min_entries) {"
  , "    if (static_cast<u64>(min_entries) * 4ULL <= static_cast<u64>(cap) * 3ULL && cap >= 4u) {"
  , "      return true;"
  , "    }"
  , "    u32 req_cap = cap_for_load(min_entries);"
  , "    if (req_cap == 0u) {"
  , "      return false;"
  , "    }"
  , "    return rehash_heap(h, req_cap);"
  , "  }"
  , ""
  , s!"  u32 insert_heap_status(C0Heap * h, {K} key) \{"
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
  , "  }"
  , ""
  , "  void free_heap(C0Heap * h) {"
  ] ++ emitHeapFreePtrCheck "slots" ++
  [ "    slots = nullptr;"
  , "    len = 0u;"
  , "    cap = 0u;"
  , "  }" ]

/-- Generate C++0 source defining `struct <cfg.name>_Slot` and `struct <cfg.name>`. -/
def genFxSetCpp0 (cfg : FxSetConfig) : String :=
  let nm := cfg.name
  let sn := cfg.slotName
  let K := cfg.keyTy
  let (slotFlds, slotBytes) := cfg.slotLayout
  let hdr :=
    if cfg.withC0Alloc && cfg.emitAllocPreamble then c0AllocBuddyPreamble
    else ""
  let nsOpen := match cfg.ns? with | some ns => [s!"namespace {ns} \{"] | none => []
  let nsClose := match cfg.ns? with | some ns => [s!"} // namespace {ns}"] | none => []
  let emitStaticAssert := cfg.keyBytes.isNone && isKnownC0ScalarOrPtr K
  let assertLines : List String :=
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
    ] ++ emitFxHashBody K ++ [""] ++ emitPow2Helpers ++ [""] ++ emitFxSetInsertInto sn K ++
    [ ""
    , s!"  void init({sn} * buf, u32 init_cap) \{"
    , "    u32 pcap = pow2_floor(init_cap);"
    , "    if (buf == nullptr || pcap < 2u) {"
    , "      slots = nullptr;"
    , "      len = 0u;"
    , "      cap = 0u;"
    , "      return;"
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
    , "    slots = nullptr;"
    , "    len = 0u;"
    , "    cap = 0u;"
    , "  }"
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
    , "    slots = nullptr;"
    , "    len = 0u;"
    , "    cap = 0u;"
    , "  }"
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
    , s!"  u32 insert_status({K} key) \{"
    , "    return insert_into(slots, cap, &len, key);"
    , "  }"
    , ""
    , s!"  bool insert({K} key) \{"
    , "    return insert_into(slots, cap, &len, key) != 0u;"
    , "  }"
    , ""
    , s!"  bool remove({K} key) \{"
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
    , "      slots[cur].psl = np - 1u;"
    , "      cur = nxt;"
    , "      steps = steps + 1u;"
    , "    }"
    , "    len = len - 1u;"
    , "    return true;"
    , "  }"
    ] ++
    (if cfg.withC0Alloc then [""] ++ emitFxSetHeapMethods sn K else []) ++
    [ "};" ]
  let guardLines : List String :=
    if cfg.withC0Alloc && cfg.withRaiiGuard then
      [ ""
      , s!"class {nm}_Guard \{"
      , s!"  {nm} * m_set;"
      , "  C0Heap * m_heap;"
      , "public:"
      , s!"  {nm}_Guard({nm} * s, C0Heap * h) : m_set(s), m_heap(h) \{}"
      , "  ~" ++ nm ++ "_Guard() {"
      ] ++
      [ "    if (m_set != nullptr) {" ] ++
      emitBuddyFreePtr "m_heap" "m_set->slots" ++
      [ "      m_set->slots = nullptr;"
      , "      m_set->len = 0u;"
      , "      m_set->cap = 0u;"
      , "    }"
      , "  }"
      , "};" ]
    else []
  hdr ++ String.intercalate "\n" (nsOpen ++ bodyLines ++ guardLines ++ nsClose) ++ "\n"

/-! ## 4. `UndoTrail_<T>` C++0 Source Generator -/

def emitUndoTrailAllocHelpers (T : String) (elemB : Nat) (isSc : Bool) : List String :=
  let copyData :=
    if isSc then
      [ "    for (u32 i = 0u; i < len; i = i + 1u) {"
      , "      new_data[i] = data[i];"
      , "    }" ]
    else
      [ "    u8 * dst_b = reinterpret_cast<u8 *>(new_data);"
      , "    const u8 * src_b = reinterpret_cast<const u8 *>(data);"
      , s!"    u64 copy_bytes = static_cast<u64>(len) * {elemB}ULL;"
      , "    for (u64 i = 0ULL; i < copy_bytes; i = i + 1ULL) {"
      , "      dst_b[i] = src_b[i];"
      , "    }" ]
  [ "  bool reserve_data_heap(C0Heap * h, u32 need) {"
  , "    if (need <= cap) {"
  , "      return true;"
  , "    }"
  , "    if (h == nullptr) {"
  , "      return false;"
  , "    }"
  , "    u64 target = (cap == 0u) ? 16ULL : static_cast<u64>(cap);"
  , "    u64 need64 = static_cast<u64>(need);"
  , "    while (target < need64) {"
  , "      if (target > 0x7FFFFFFFULL) {"
  , "        target = need64;"
  , "        break;"
  , "      }"
  , "      target = target * 2ULL;"
  , "    }"
  , s!"    u64 need_bytes = target * {elemB}ULL;"
  , "    u32 ord = 0u;"
  , "    while (ord < C0_NUM_ORDERS && (C0_PAGE_SIZE << static_cast<u64>(ord)) < need_bytes) {"
  , "      ord = ord + 1u;"
  , "    }"
  , "    if (ord >= C0_NUM_ORDERS) {"
  , "      return false;"
  , "    }"
  , "    u32 pidx = c0_buddy_alloc(h, ord);"
  , "    if (pidx == C0_NIL_PAGE) {"
  , "      return false;"
  , "    }"
  , "    u64 blk_addr = h->data_base + (static_cast<u64>(pidx) << C0_PAGE_SHIFT);"
  , "    u64 blk_bytes = C0_PAGE_SIZE << static_cast<u64>(ord);"
  , s!"    u64 new_cap64 = blk_bytes / {elemB}ULL;"
  , "    if (new_cap64 > 0xFFFFFFFFULL) {"
  , "      new_cap64 = 0xFFFFFFFFULL;"
  , "    }"
  , s!"    {T} * new_data = reinterpret_cast<{T} *>(blk_addr);"
  ] ++ copyData ++ emitHeapFreePtrCheck "data" ++
  [ "    data = new_data;"
  , "    cap = static_cast<u32>(new_cap64);"
  , "    return true;"
  , "  }"
  , ""
  , "  bool reserve_marks_heap(C0Heap * h, u32 need) {"
  , "    if (need <= marks_cap) {"
  , "      return true;"
  , "    }"
  , "    if (h == nullptr) {"
  , "      return false;"
  , "    }"
  , "    u64 target = (marks_cap == 0u) ? 16ULL : static_cast<u64>(marks_cap);"
  , "    u64 need64 = static_cast<u64>(need);"
  , "    while (target < need64) {"
  , "      if (target > 0x7FFFFFFFULL) {"
  , "        target = need64;"
  , "        break;"
  , "      }"
  , "      target = target * 2ULL;"
  , "    }"
  , "    u64 need_bytes = target * 4ULL;"
  , "    u32 ord = 0u;"
  , "    while (ord < C0_NUM_ORDERS && (C0_PAGE_SIZE << static_cast<u64>(ord)) < need_bytes) {"
  , "      ord = ord + 1u;"
  , "    }"
  , "    if (ord >= C0_NUM_ORDERS) {"
  , "      return false;"
  , "    }"
  , "    u32 pidx = c0_buddy_alloc(h, ord);"
  , "    if (pidx == C0_NIL_PAGE) {"
  , "      return false;"
  , "    }"
  , "    u64 blk_addr = h->data_base + (static_cast<u64>(pidx) << C0_PAGE_SHIFT);"
  , "    u64 blk_bytes = C0_PAGE_SIZE << static_cast<u64>(ord);"
  , "    u64 new_cap64 = blk_bytes / 4ULL;"
  , "    if (new_cap64 > 0xFFFFFFFFULL) {"
  , "      new_cap64 = 0xFFFFFFFFULL;"
  , "    }"
  , "    u32 * new_marks = reinterpret_cast<u32 *>(blk_addr);"
  , "    for (u32 i = 0u; i < marks_len; i = i + 1u) {"
  , "      new_marks[i] = marks[i];"
  , "    }"
  ] ++ emitHeapFreePtrCheck "marks" ++
  [ "    marks = new_marks;"
  , "    marks_cap = static_cast<u32>(new_cap64);"
  , "    return true;"
  , "  }"
  , ""
  , "  void free_heap(C0Heap * h) {"
  ] ++ emitHeapFreePtrCheck "data" ++ emitHeapFreePtrCheck "marks" ++
  [ "    data = nullptr;"
  , "    len = 0u;"
  , "    cap = 0u;"
  , "    marks = nullptr;"
  , "    marks_len = 0u;"
  , "    marks_cap = 0u;"
  , "  }"
  , ""
  , "  bool init_heap(C0Heap * h, u32 min_data_cap, u32 min_marks_cap) {"
  , "    data = nullptr;"
  , "    len = 0u;"
  , "    cap = 0u;"
  , "    marks = nullptr;"
  , "    marks_len = 0u;"
  , "    marks_cap = 0u;"
  , "    u32 d_req = (min_data_cap == 0u) ? 1u : min_data_cap;"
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
  ] ++
  (if isSc then
    [ ""
    , s!"  bool push_heap(C0Heap * h, {T} val) \{"
    , "    if (len >= cap) {"
    , "      if (len == 0xFFFFFFFFu || !reserve_data_heap(h, len + 1u)) {"
    , "        return false;"
    , "      }"
    , "    }"
    , "    data[len] = val;"
    , "    len = len + 1u;"
    , "    return true;"
    , "  }" ]
  else
    [ ""
    , s!"  {T} * push_slot_heap(C0Heap * h) \{"
    , "    if (len >= cap) {"
    , "      if (len == 0xFFFFFFFFu || !reserve_data_heap(h, len + 1u)) {"
    , "        return nullptr;"
    , "      }"
    , "    }"
    , "    u32 idx = len;"
    , "    len = len + 1u;"
    , "    return &data[idx];"
    , "  }" ])

/-- Generate C++0 source defining `struct <cfg.name>` LIFO undo trail + checkpoint stack. -/
def genUndoTrailCpp0 (cfg : UndoTrailConfig) : String :=
  let nm := cfg.name
  let T := cfg.elemTy
  let elemB := cfg.resolvedElemBytes
  let isSc := cfg.resolvedIsScalar
  let hdr :=
    if cfg.withC0Alloc && cfg.emitAllocPreamble then c0AllocBuddyPreamble
    else ""
  let nsOpen := match cfg.ns? with | some ns => [s!"namespace {ns} \{"] | none => []
  let nsClose := match cfg.ns? with | some ns => [s!"} // namespace {ns}"] | none => []
  let elemOps :=
    if isSc then
      [ s!"  bool push({T} val) \{"
      , "    if (len >= cap) {"
      , "      return false;"
      , "    }"
      , "    data[len] = val;"
      , "    len = len + 1u;"
      , "    return true;"
      , "  }"
      , ""
      , s!"  optional<{T}> pop() \{"
      , "    if (len == 0u) {"
      , "      return std::nullopt;"
      , "    }"
      , "    len = len - 1u;"
      , s!"    return optional<{T}>::some(data[len]);"
      , "  }"
      , ""
      , s!"  optional<{T}> pop_if_above(u32 saved_mark) \{"
      , "    if (len <= saved_mark) {"
      , "      return std::nullopt;"
      , "    }"
      , "    len = len - 1u;"
      , s!"    return optional<{T}>::some(data[len]);"
      , "  }"
      , ""
      , s!"  optional<{T}> get(u32 idx) const \{"
      , "    if (idx >= len) {"
      , "      return std::nullopt;"
      , "    }"
      , s!"    return optional<{T}>::some(data[idx]);"
      , "  }" ]
    else
      [ s!"  {T} * push_slot() \{"
      , "    if (len >= cap) {"
      , "      return nullptr;"
      , "    }"
      , "    u32 idx = len;"
      , "    len = len + 1u;"
      , "    return &data[idx];"
      , "  }"
      , ""
      , s!"  {T} * pop_ptr() \{"
      , "    if (len == 0u) {"
      , "      return nullptr;"
      , "    }"
      , "    len = len - 1u;"
      , "    return &data[len];"
      , "  }"
      , ""
      , s!"  {T} * pop_ptr_if_above(u32 saved_mark) \{"
      , "    if (len <= saved_mark) {"
      , "      return nullptr;"
      , "    }"
      , "    len = len - 1u;"
      , "    return &data[len];"
      , "  }" ]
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
    , "    data = nullptr;"
    , "    len = 0u;"
    , "    cap = 0u;"
    , "    marks = nullptr;"
    , "    marks_len = 0u;"
    , "    marks_cap = 0u;"
    , "  }"
    , ""
    ] ++ elemOps ++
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
  let guardLines : List String :=
    if cfg.withC0Alloc && cfg.withRaiiGuard then
      [ ""
      , s!"class {nm}_Guard \{"
      , s!"  {nm} * m_trail;"
      , "  C0Heap * m_heap;"
      , "public:"
      , s!"  {nm}_Guard({nm} * t, C0Heap * h) : m_trail(t), m_heap(h) \{}"
      , "  ~" ++ nm ++ "_Guard() {"
      ] ++
      [ "    if (m_trail != nullptr) {" ] ++
      emitBuddyFreePtr "m_heap" "m_trail->data" ++
      emitBuddyFreePtr "m_heap" "m_trail->marks" ++
      [ "      m_trail->data = nullptr;"
      , "      m_trail->len = 0u;"
      , "      m_trail->cap = 0u;"
      , "      m_trail->marks = nullptr;"
      , "      m_trail->marks_len = 0u;"
      , "      m_trail->marks_cap = 0u;"
      , "    }"
      , "  }"
      , "};" ]
    else []
  hdr ++ String.intercalate "\n" (nsOpen ++ coreLines ++ guardLines ++ nsClose) ++ "\n"

end

end LeanQbe.T.Std.Containers
