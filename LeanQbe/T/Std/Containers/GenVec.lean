/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.MemLemmas
public import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# Typed `C0++` Growable Vector Meta-Generator & `FrameCalc` Spec (`Std.Containers.GenVec`)

Generates zero-template, UBSan-clean `C0++` `Vec_<T>` structs (`T * data; u32 len; u32 cap;`)
supporting BOTH caller-provided flat buffers (`init`, `push`, `pop`, `get`, `set`, `reserve`,
`clear`, `free`, `as_span`) AND `C0Alloc` page-buddy backing (`init_heap`, `push_heap`,
`reserve_heap`, `free_heap`, optional RAII `<Name>_Guard`), plus generic `FrameCalc` `VecStateAt`
separation-logic list/array lemmas (`<= std3`, `0` sorry).

All generated functions have `<= 4` arguments, acyclic callees-first order, `0` recursion,
and trap-free bounds-checked paths (`bool` / `optional<T>`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.Containers

open _root_.Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC

@[expose] public section

/-! ## 1. Configuration & Element Size Inference -/

/-- Infer byte size and scalar/regHandle eligibility for standard C0/C0++ scalar types. -/
def inferC0ElemLayout (tyStr : String) : Nat × Bool :=
  let t := tyStr.trimAscii.toString
  if t.endsWith "*" then (8, true)
  else match t with
  | "bool" | "_Bool" | "u8" | "i8" | "uint8_t" | "int8_t" => (1, true)
  | "u16" | "i16" | "uint16_t" | "int16_t" => (2, true)
  | "u32" | "i32" | "uint32_t" | "int32_t" => (4, true)
  | "u64" | "i64" | "uint64_t" | "int64_t" | "size_t" | "uintptr_t" | "intptr_t" => (8, true)
  | _ => (8, true)

/-- Configuration for emitting a typed `C0++` `Vec_<T>` container. -/
structure VecConfig where
  /-- Generated C++0 struct name (e.g. `"Vec_u32"`). -/
  name : String
  /-- Element type in C++0 syntax (e.g. `"u32"`, `"u64"`, `"NodeRec"`). -/
  elemTy : String
  /-- Element byte stride (defaults via `inferC0ElemLayout`). -/
  elemBytes : Option Nat := none
  /-- True iff element fits in 1 scalar/pointer/`<= 8B` regHandle register (`optional<T>`). -/
  elemIsScalar : Option Bool := none
  /-- Emit `C0Alloc` (`C0Heap *`) dynamic growth and deallocation methods. -/
  withC0Alloc : Bool := false
  /-- Emit RAII `<name>_Guard` calling `free_heap` on scope exit (requires `withC0Alloc`). -/
  withRaiiGuard : Bool := false
  /-- Optional C++0 namespace wrapper (`namespace <ns> { ... }`). -/
  ns? : Option String := none
  /-- Emit shared `C0Alloc` header include & `extern "C"` buddy prototypes when `withC0Alloc`. -/
  emitAllocPreamble : Bool := true
  deriving Repr, BEq, Inhabited

def VecConfig.resolvedElemBytes (cfg : VecConfig) : Nat :=
  cfg.elemBytes.getD (inferC0ElemLayout cfg.elemTy).1

def VecConfig.resolvedIsScalar (cfg : VecConfig) : Bool :=
  cfg.elemIsScalar.getD (inferC0ElemLayout cfg.elemTy).2

/-! ## 2. `C0Alloc` Buddy Preamble Emitter -/

/-- Guarded `C0Alloc` header & `extern "C"` `c0_buddy_alloc`/`c0_buddy_free` prototypes. -/
def c0AllocBuddyPreamble : String :=
  "#ifndef C0STD_ALLOC_BUDDY_DECLS\n" ++
  "#define C0STD_ALLOC_BUDDY_DECLS\n" ++
  "#include \"c0_alloc_internal.h\"\n" ++
  "extern \"C\" {\n" ++
  "  u32 c0_buddy_alloc(C0Heap * h, u32 ord);\n" ++
  "  void c0_buddy_free(C0Heap * h, u32 pidx, u32 ord);\n" ++
  "}\n" ++
  "#endif\n"

/-! ## 3. `Vec_<T>` C++0 Source Generator -/

/-- Emit a C++0 block returning a buddy-allocated `C0_PAGE_LARGE` buffer to `C0Heap *`. -/
def emitBuddyFreePtr (heapExpr ptrExpr : String) : List String :=
  [ s!"    if ({heapExpr} != nullptr && {ptrExpr} != nullptr) \{"
  , s!"      u64 old_addr = reinterpret_cast<u64>({ptrExpr});"
  , s!"      if (old_addr >= {heapExpr}->data_base && old_addr < {heapExpr}->data_end) \{"
  , s!"        u64 rel = old_addr - {heapExpr}->data_base;"
  , "        if ((rel & C0_PAGE_MASK) == 0ULL) {"
  , "          u32 old_pidx = static_cast<u32>(rel >> C0_PAGE_SHIFT);"
  , s!"          C0PageMeta * meta = reinterpret_cast<C0PageMeta *>({heapExpr}->meta_ptr);"
  , s!"          if (old_pidx < {heapExpr}->num_pages &&"
  , "              meta[old_pidx].state == static_cast<u8>(C0_PAGE_LARGE)) {"
  , "            u32 old_ord = static_cast<u32>(meta[old_pidx].sc_or_ord);"
  , s!"            c0_buddy_free({heapExpr}, old_pidx, old_ord);"
  , "          }"
  , "        }"
  , "      }"
  , "    }" ]

def emitVecAllocHelpers (T : String) (elemB : Nat) (isSc : Bool) : List String :=
  let copyBlock :=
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
  let freeOld := emitBuddyFreePtr "h" "data"
  [ "  bool reserve_heap(C0Heap * h, u32 need) {"
  , "    if (need <= cap) {"
  , "      return true;"
  , "    }"
  , "    if (h == nullptr) {"
  , "      return false;"
  , "    }"
  , "    u64 target = (cap == 0u) ? 16ULL : static_cast<u64>(cap);"
  , "    if (target > 0xFFFFFFFFULL) {"
  , "      target = 0xFFFFFFFFULL;"
  , "    }"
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
  ] ++ copyBlock ++ freeOld ++
  [ "    data = new_data;"
  , "    cap = static_cast<u32>(new_cap64);"
  , "    return true;"
  , "  }"
  , ""
  , "  bool init_heap(C0Heap * h, u32 min_cap) {"
  , "    data = nullptr;"
  , "    len = 0u;"
  , "    cap = 0u;"
  , "    u32 req = (min_cap == 0u) ? 1u : min_cap;"
  , "    return reserve_heap(h, req);"
  , "  }"
  , ""
  , "  void free_heap(C0Heap * h) {"
  ] ++ emitBuddyFreePtr "h" "data" ++
  [ "    data = nullptr;"
  , "    len = 0u;"
  , "    cap = 0u;"
  , "  }"
  ] ++
  (if isSc then
    [ ""
    , s!"  bool push_heap(C0Heap * h, {T} val) \{"
    , "    if (len >= cap) {"
    , "      if (len == 0xFFFFFFFFu) {"
    , "        return false;"
    , "      }"
    , "      if (!reserve_heap(h, len + 1u)) {"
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
    , "      if (len == 0xFFFFFFFFu) {"
    , "        return nullptr;"
    , "      }"
    , "      if (!reserve_heap(h, len + 1u)) {"
    , "        return nullptr;"
    , "      }"
    , "    }"
    , "    u32 idx = len;"
    , "    len = len + 1u;"
    , "    return &data[idx];"
    , "  }" ])

def emitVecAccessors (T : String) (isSc : Bool) : List String :=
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
    , s!"  optional<{T}> get(u32 idx) const \{"
    , "    if (idx >= len) {"
    , "      return std::nullopt;"
    , "    }"
    , s!"    return optional<{T}>::some(data[idx]);"
    , "  }"
    , ""
    , s!"  bool set(u32 idx, {T} val) \{"
    , "    if (idx >= len) {"
    , "      return false;"
    , "    }"
    , "    data[idx] = val;"
    , "    return true;"
    , "  }"
    , ""
    , s!"  {T} get_unchecked(u32 idx) const \{"
    , "    return data[idx];"
    , "  }"
    , ""
    , s!"  void set_unchecked(u32 idx, {T} val) \{"
    , "    data[idx] = val;"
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
    , "  }" ]

/-- Generate C++0 source defining `struct <cfg.name>` (and optional `<cfg.name>_Guard`). -/
def genVecCpp0 (cfg : VecConfig) : String :=
  let nm := cfg.name
  let T := cfg.elemTy
  let elemB := cfg.resolvedElemBytes
  let isSc := cfg.resolvedIsScalar
  let hdr :=
    if cfg.withC0Alloc && cfg.emitAllocPreamble then c0AllocBuddyPreamble
    else ""
  let nsOpen := match cfg.ns? with | some ns => [s!"namespace {ns} \{"] | none => []
  let nsClose := match cfg.ns? with | some ns => [s!"} // namespace {ns}"] | none => []
  let coreLines : List String :=
    [ s!"struct {nm} \{"
    , s!"  {T} * data;"
    , "  u32 len;"
    , "  u32 cap;"
    , ""
    , s!"  void init({T} * buf, u32 init_cap) \{"
    , "    data = buf;"
    , "    len = 0u;"
    , "    cap = init_cap;"
    , "  }"
    , ""
    , "  void init_empty() {"
    , "    data = nullptr;"
    , "    len = 0u;"
    , "    cap = 0u;"
    , "  }"
    , ""
    , "  u32 size() const { return len; }"
    , "  u32 capacity() const { return cap; }"
    , "  bool empty() const { return len == 0u; }"
    , "  void clear() { len = 0u; }"
    , "  bool reserve(u32 need) const { return need <= cap; }"
    , ""
    , "  void free() {"
    , "    data = nullptr;"
    , "    len = 0u;"
    , "    cap = 0u;"
    , "  }"
    , ""
    ] ++ emitVecAccessors T isSc ++
    [ ""
    , s!"  {T} * ptr_at(u32 idx) \{"
    , "    if (idx >= len) {"
    , "      return nullptr;"
    , "    }"
    , "    return &data[idx];"
    , "  }"
    , ""
    , s!"  const {T} * cptr_at(u32 idx) const \{"
    , "    if (idx >= len) {"
    , "      return nullptr;"
    , "    }"
    , "    return &data[idx];"
    , "  }"
    , ""
    , s!"  span<{T}> as_span() \{"
    , s!"    return span<{T}>(data, static_cast<u64>(len));"
    , "  }"
    , ""
    , s!"  span<const {T}> as_const_span() const \{"
    , s!"    return span<const {T}>(data, static_cast<u64>(len));"
    , "  }"
    ] ++
    (if cfg.withC0Alloc then [""] ++ emitVecAllocHelpers T elemB isSc else []) ++
    [ "};" ]
  let guardLines : List String :=
    if cfg.withC0Alloc && cfg.withRaiiGuard then
      [ ""
      , s!"class {nm}_Guard \{"
      , s!"  {nm} * m_vec;"
      , "  C0Heap * m_heap;"
      , "public:"
      , s!"  {nm}_Guard({nm} * v, C0Heap * h) : m_vec(v), m_heap(h) \{}"
      , s!"  ~{nm}_Guard() \{"
      ] ++
      [ "    if (m_vec != nullptr) {" ] ++
      emitBuddyFreePtr "m_heap" "m_vec->data" ++
      [ "      m_vec->data = nullptr;"
      , "      m_vec->len = 0u;"
      , "      m_vec->cap = 0u;"
      , "    }"
      , "  }"
      , "};" ]
    else []
  hdr ++ String.intercalate "\n" (nsOpen ++ coreLines ++ guardLines ++ nsClose) ++ "\n"

/-! ## 4. Generic `FrameCalc` `VecStateAt` Spatial Representation & Spec Helpers -/

/-- Canonical 16-byte raw `(data, len, cap)` header bytes matching every `Vec_<T>` struct. -/
def vecHdrBytes (data : BitVec 64) (len cap : BitVec 32) : List UInt8 :=
  Int.toBytes 8 data.toInt ++ Int.toBytes 4 len.toInt ++ Int.toBytes 4 cap.toInt

/-- Raw spatial predicate for a 16-byte `Vec_<T>` header at `pVec`. -/
def rawVecHdrAt (pVec data : BitVec 64) (len cap : BitVec 32) : Mem 64 → Prop :=
  bytes pVec (vecHdrBytes data len cap)

/-- Generic separation-logic predicate `VecStateAt t hdrAt pVec data cap xs slack`:
owns the 16-byte `Vec` header (`len = xs.length`) and the contiguous `cap`-element buffer
`xs ++ slack` at `data`, where `xs` is the logical active vector and `slack` is spare capacity. -/
def VecStateAt (t : Ty)
    (hdrAt : BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 → Mem 64 → Prop)
    (pVec data : BitVec 64) (cap : BitVec 32)
    (xs slack : List (Val t)) : Mem 64 → Prop :=
  hdrAt pVec data (BitVec.ofNat 32 xs.length) cap ⋆ array (t := t) data (xs ++ slack)

end

public section

theorem vecHdrBytes_length (data : BitVec 64) (len cap : BitVec 32) :
    (vecHdrBytes data len cap).length = 16 := by
  simp [vecHdrBytes, Int.toBytes_length]

theorem vec_init_eq {t : Ty}
    (hdrAt : BitVec 64 → BitVec 64 → BitVec 32 → BitVec 32 → Mem 64 → Prop)
    (pVec buf : BitVec 64) (cap : BitVec 32) (initBuf : List (Val t)) :
    VecStateAt t hdrAt pVec buf cap [] initBuf =
      (hdrAt pVec buf 0#32 cap ⋆ array (t := t) buf initBuf) := by
  simp [VecStateAt]

theorem vec_push_list_set {α : Type _} (xs slack' : List α) (old val : α) :
    (xs ++ (old :: slack')).set xs.length val = (xs ++ [val]) ++ slack' := by
  rw [List.append_assoc, List.singleton_append]
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.length_cons, List.cons_append, List.set_cons_succ]
    exact congrArg (x :: ·) ih

theorem vec_pop_list_append {α : Type _} (init slack : List α) (last : α) :
    (init ++ [last]) ++ slack = init ++ (last :: slack) := by
  simp [List.append_assoc]

theorem vec_get_list_elem {α : Type _} (xs slack : List α) {i : Nat} (hi : i < xs.length) :
    (xs ++ slack)[i]'(Nat.lt_of_lt_of_le hi (by simp)) = xs[i] :=
  List.getElem_append_left hi

theorem vec_set_list_append {α : Type _} (xs slack : List α) {i : Nat} (val : α)
    (hi : i < xs.length) :
    (xs ++ slack).set i val = xs.set i val ++ slack := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      simp only [List.cons_append, List.set_cons_succ]
      exact congrArg (x :: ·) (ih (by simp at hi; omega))

theorem vec_clear_list {α : Type _} (xs slack : List α) :
    ([] : List α) ++ (xs ++ slack) = xs ++ slack :=
  rfl

theorem vec_take_active {α : Type _} (xs slack : List α) :
    (xs ++ slack).take xs.length = xs :=
  List.take_left' rfl

theorem vec_drop_slack {α : Type _} (xs slack : List α) :
    (xs ++ slack).drop xs.length = slack :=
  List.drop_left' rfl

theorem vec_split_slack {α : Type _} {slack : List α} (h : 0 < slack.length) :
    ∃ old slack', slack = old :: slack' := by
  cases slack with
  | nil => simp at h
  | cons old slack' => exact ⟨old, slack', rfl⟩

theorem vec_split_last {α : Type _} {xs : List α} (h : 0 < xs.length) :
    ∃ init last, xs = init ++ [last] ∧ init.length = xs.length - 1 := by
  induction xs with
  | nil => simp at h
  | cons x rest ih =>
    cases rest with
    | nil => exact ⟨[], x, rfl, rfl⟩
    | cons y ys =>
      rcases ih (by simp) with ⟨init, last, hrest, hlen⟩
      refine ⟨x :: init, last, ?_, ?_⟩
      · simp [hrest]
      · simp [hlen]

theorem vec_length_add_slack {α : Type _} (xs slack : List α) {cap : Nat}
    (hcap : xs.length + slack.length = cap) (hlt : xs.length < cap) :
    0 < slack.length := by
  omega

theorem vec_index_lt_buf {α : Type _} (xs slack : List α) {i : Nat}
    (hi : i < xs.length) : i < (xs ++ slack).length := by
  simp only [List.length_append]
  omega

end

end LeanQbe.T.Std.Containers
