/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.Upstream.Mem.Basic

set_option autoImplicit false

namespace MiniRust

open Specr

@[expose] public section

/-- Protection status of a Tree Borrows node (`spec/mem/tree_borrows/tree.md`). -/
inductive Protected where
  | Strong
  | Weak
  | No
  deriving Repr, BEq, DecidableEq, Ord, Inhabited

namespace Protected

@[inline] def yes : Protected → Bool
  | .No => false
  | _ => true

end Protected

/-- Perspective of a node relative to an accessed node (`spec/mem/tree_borrows/tree.md`). -/
inductive NodeRelation where
  | Local
  | Foreign
  deriving Repr, BEq, DecidableEq, Ord, Inhabited

/-- Kind of memory access in Tree Borrows (`spec/mem/tree_borrows/tree.md`). -/
inductive AccessKind where
  | Read
  | Write
  deriving Repr, BEq, DecidableEq, Ord, Inhabited

/-- Unprotected state machine for Tree Borrows
(`spec/mem/tree_borrows/state_machine_unprotected.md`). -/
inductive PermissionUnprot where
  | Cell
  | Reserved
  | ReservedIm
  | Unique
  | Frozen
  | Disabled
  deriving Repr, BEq, DecidableEq, Ord, Inhabited

namespace PermissionUnprot

def localRead : PermissionUnprot → ResultPanicM PermissionUnprot
  | .Disabled => throwUb "Tree Borrows: local read of Disabled reference"
  | perm => pure perm

def localWrite : PermissionUnprot → ResultPanicM PermissionUnprot
  | .Frozen => throwUb "Tree Borrows: local write of Frozen reference"
  | .Disabled => throwUb "Tree Borrows: local write of Disabled reference"
  | .Cell => pure .Cell
  | _ => pure .Unique

def foreignRead : PermissionUnprot → ResultPanicM PermissionUnprot
  | .Reserved => pure .Reserved
  | .Unique => pure .Frozen
  | perm => pure perm

def foreignWrite : PermissionUnprot → ResultPanicM PermissionUnprot
  | .Cell => pure .Cell
  | .ReservedIm => pure .ReservedIm
  | _ => pure .Disabled

def transition (self : PermissionUnprot) (access_kind : AccessKind)
    (node_relation : NodeRelation) : ResultPanicM PermissionUnprot :=
  match node_relation, access_kind with
  | .Local, .Read => self.localRead
  | .Local, .Write => self.localWrite
  | .Foreign, .Read => self.foreignRead
  | .Foreign, .Write => self.foreignWrite

@[inline] def preventsDeallocation (_ : PermissionUnprot) : Bool := false

@[inline] def initAccess : PermissionUnprot → Option AccessKind
  | .Cell => none
  | _ => some .Read

end PermissionUnprot

/-- Protected state machine for Tree Borrows
(`spec/mem/tree_borrows/state_machine_protected.md`). -/
inductive PermissionProt where
  | Cell
  | Reserved (had_local_read : Bool) (had_foreign_read : Bool)
  | Unique
  | Frozen (had_local_read : Bool)
  | Disabled
  deriving Repr, BEq, DecidableEq, Ord, Inhabited

namespace PermissionProt

def localRead : PermissionProt → ResultPanicM PermissionProt
  | .Cell => pure .Cell
  | .Reserved _ had_foreign_read => pure (.Reserved true had_foreign_read)
  | .Unique => pure .Unique
  | .Frozen _ => pure (.Frozen true)
  | .Disabled => throwUb "Tree Borrows: local read of protected Disabled reference"

def localWrite : PermissionProt → ResultPanicM PermissionProt
  | .Cell => pure .Cell
  | .Unique => pure .Unique
  | .Reserved _ false => pure .Unique
  | .Reserved _ true =>
    throwUb "Tree Borrows: local write to protected Reserved reference that had a foreign read"
  | .Frozen _ => throwUb "Tree Borrows: local write to protected Frozen reference"
  | .Disabled => throwUb "Tree Borrows: local write to protected Disabled reference"

def foreignRead : PermissionProt → ResultPanicM PermissionProt
  | .Cell => pure .Cell
  | .Unique => throwUb "Tree Borrows: foreign read of protected Unique reference"
  | .Reserved had_local_read _ => pure (.Reserved had_local_read true)
  | .Frozen had_local_read => pure (.Frozen had_local_read)
  | .Disabled => pure .Disabled

def foreignWrite (self : PermissionProt) : ResultPanicM PermissionProt :=
  match self with
  | .Cell => pure .Cell
  | .Frozen true =>
    throwUb "Tree Borrows: foreign write of protected Frozen reference which had a local read"
  | .Reserved true _ =>
    throwUb "Tree Borrows: foreign write of protected Reserved reference which had a local read"
  | .Unique => throwUb "Tree Borrows: foreign read of protected Unique reference"
  | .Frozen false | .Reserved false _ => pure .Disabled
  | .Disabled => pure .Disabled

def transition (self : PermissionProt) (access_kind : AccessKind)
    (node_relation : NodeRelation) : ResultPanicM PermissionProt :=
  match node_relation, access_kind with
  | .Local, .Read => self.localRead
  | .Local, .Write => self.localWrite
  | .Foreign, .Read => self.foreignRead
  | .Foreign, .Write => self.foreignWrite

@[inline] def initAccess : PermissionProt → Option AccessKind
  | .Cell => none
  | .Unique => some .Write
  | _ => some .Read

def unprotect : PermissionProt → PermissionUnprot × Option AccessKind
  | .Unique => (.Unique, some .Write)
  | .Reserved true _ => (.Reserved, some .Read)
  | .Reserved false _ => (.Reserved, none)
  | .Frozen true => (.Frozen, some .Read)
  | .Frozen false => (.Frozen, none)
  | .Disabled => (.Disabled, none)
  | .Cell => (.Cell, none)

def preventsDeallocation : PermissionProt → Bool
  | .Unique => true
  | .Reserved had_local_read _ | .Frozen had_local_read => had_local_read
  | .Disabled => false
  | .Cell => false

end PermissionProt

/-- Combined Tree Borrows per-byte permission state
(`spec/mem/tree_borrows/state_machine.md`). -/
inductive Permission where
  | Unprot : PermissionUnprot → Permission
  | Prot : PermissionProt → Permission
  deriving Repr, BEq, DecidableEq, Ord, Inhabited

namespace Permission

def transition (self : Permission) (access_kind : AccessKind)
    (node_relation : NodeRelation) : ResultPanicM Permission :=
  match self with
  | .Unprot p => .Unprot <$> p.transition access_kind node_relation
  | .Prot p => .Prot <$> p.transition access_kind node_relation

def unprotect : Permission → PanicM (Permission × Option AccessKind)
  | .Unprot _ => specPanic "Permission.unprotect called on unprotected permission"
  | .Prot p =>
    let (new_perm, access) := p.unprotect
    pure (.Unprot new_perm, access)

@[inline] def preventsDeallocation : Permission → Bool
  | .Unprot p => p.preventsDeallocation
  | .Prot p => p.preventsDeallocation

@[inline] def matchesProtector (self : Permission) («protected» : Protected) : Bool :=
  if «protected».yes then
    match self with | .Prot _ => true | _ => false
  else
    match self with | .Unprot _ => true | _ => false

@[inline] def initAccess : Permission → Option AccessKind
  | .Unprot p => p.initAccess
  | .Prot p => p.initAccess

end Permission

/-- Child index in a Tree Borrows borrow tree (`spec/mem/tree_borrows/memory.md`). -/
abbrev ChildId := Int

/-- Path from the root of an allocation's borrow tree to a node. -/
abbrev Path := SpecList ChildId

/-- Provenance carried by pointers under Tree Borrows: allocation ID plus tree path. -/
abbrev TreeBorrowsProvenance := BasicProvenance Path

/-- Node of a Tree Borrows borrow tree (`spec/mem/tree_borrows/tree.md`). -/
inductive Node where
  | mk (children : List Node) (permissions : List Permission) («protected» : Protected)
  deriving Repr, Inhabited

namespace Node

@[inline] def children : Node → List Node | .mk c _ _ => c
@[inline] def permissions : Node → List Permission | .mk _ p _ => p
@[inline] def «protected» : Node → Protected | .mk _ _ pr => pr

@[inline] def isLeaf (self : Node) : Bool :=
  self.children.isEmpty

/-- Perform state transition on `perms` across `[offset_in_alloc, offset_in_alloc + size)`. -/
def transitionPermissions (perms : List Permission) (node_relation : NodeRelation)
    (access_kind : AccessKind) (offset_in_alloc : Offset) (size : Size) :
    ResultPanicM (List Permission) := do
  let mut out := perms
  let offset_start := offset_in_alloc.bytes
  for i in [0:size.bytesNat] do
    let off := offset_start + Int.ofNat i
    let (_, out') ← SpecList.mutateAtM out off fun perm => do
      let perm' ← perm.transition access_kind node_relation
      return ((), perm')
    out := out'
  return out

def transition (self : Node) (node_relation : NodeRelation) (access_kind : AccessKind)
    (offset_in_alloc : Offset) (size : Size) : ResultPanicM Node := do
  let perms' ←
    transitionPermissions self.permissions node_relation access_kind offset_in_alloc size
  return .mk self.children perms' self.«protected»

mutual
  /-- Recursively transition `self` and all its descendants during a memory access. -/
  def access : Node → Option Path → AccessKind → Offset → Size → ResultPanicM Node
    | .mk children permissions «protected», path, access_kind, offset_in_alloc, size => do
      let node_relation := if path.isSome then NodeRelation.Local else NodeRelation.Foreign
      let perms' ← transitionPermissions permissions node_relation access_kind offset_in_alloc size
      let children' ← accessChildren children 0 path access_kind offset_in_alloc size
      return .mk children' perms' «protected»

  def accessChildren : List Node → Int → Option Path → AccessKind → Offset → Size →
      ResultPanicM (List Node)
    | [], _, _, _, _, _ => pure []
    | c :: cs, childId, path, access_kind, offset_in_alloc, size => do
      let sub_path := match path with
        | some (head :: tail) => if head == childId then some tail else none
        | _ => none
      let c' ← access c sub_path access_kind offset_in_alloc size
      let cs' ← accessChildren cs (childId + 1) path access_kind offset_in_alloc size
      return c' :: cs'
end

/-- Mutate the target descendant addressed by `path` using `f`. -/
def accessNode {O : Type} (path : Path) (self : Node) (f : Node → PanicM (O × Node)) :
    PanicM (O × Node) :=
  match path, self with
  | [], node => f node
  | sub_root_id :: sub_path, .mk children permissions «protected» => do
    if children.isEmpty then
      specPanic "Node::access_node: invalid node path"
    let child ← SpecList.indexAtM children sub_root_id
    let (out, child') ← accessNode sub_path child f
    let children' ← SpecList.setM children sub_root_id child'
    return (out, .mk children' permissions «protected»)
termination_by path.length

/-- Attach `child` under `parent_path` and return the path to `child` together with the updated
tree. -/
def addNode (self : Node) (parent_path : Path) (child : Node) : PanicM (Path × Node) := do
  let (child_idx, root') ← accessNode parent_path self fun node => do
    let child_idx := SpecList.len node.children
    let children' := SpecList.push node.children child
    return (child_idx, .mk children' node.permissions node.«protected»)
  let child_path := SpecList.push parent_path child_idx
  return (child_path, root')

mutual
  /-- Release protector at `path` and emit implicit protector-end accesses across foreign/ancestor
  nodes. -/
  def releaseProtector : Node → Option Path → SpecList (Option AccessKind) → ResultPanicM Node
    | .mk children permissions «protected», path, accesses => do
      let node_relation := if path.isSome then NodeRelation.Local else NodeRelation.Foreign
      if path == some [] then
        return .mk children permissions .No
      let mut perms' := permissions
      let mut offset : Int := 0
      for accessOpt in accesses do
        if let some acc := accessOpt then
          let (_, nextPerms) ← SpecList.mutateAtM perms' offset fun perm => do
            let perm' ← perm.transition acc node_relation
            return ((), perm')
          perms' := nextPerms
        offset := offset + 1
      let children' ← releaseProtectorChildren children 0 path accesses
      return .mk children' perms' «protected»

  def releaseProtectorChildren : List Node → Int → Option Path →
      SpecList (Option AccessKind) → ResultPanicM (List Node)
    | [], _, _, _ => pure []
    | c :: cs, childId, path, accesses => do
      let sub_path := match path with
        | some (head :: tail) => if head == childId then some tail else none
        | _ => none
      let c' ← releaseProtector c sub_path accesses
      let cs' ← releaseProtectorChildren cs (childId + 1) path accesses
      return c' :: cs'
end

mutual
  /-- Check whether `self` or any descendant holds an active strong protector preventing
  deallocation. -/
  def containsStrongProtectorPreventingDeallocation : Node → Bool
    | .mk children permissions «protected» =>
      («protected» == .Strong && permissions.any Permission.preventsDeallocation)
      || anyChildStrongProtector children

  def anyChildStrongProtector : List Node → Bool
    | [] => false
    | c :: cs =>
      containsStrongProtectorPreventingDeallocation c || anyChildStrongProtector cs
end

end Node

/-- Global parameters controlling Tree Borrows (`spec/mem/tree_borrows/memory.md`). -/
structure TreeBorrowsParams where
  implicit_writes : Bool := false
  deriving Repr, BEq, DecidableEq, Ord, Inhabited

/-- Permissions assigned when creating a child tag on reborrow
(`spec/mem/tree_borrows/reborrow_settings.md`). -/
structure ReborrowSettings where
  inside : SpecList Permission
  outside : Permission
  «protected» : Protected
  deriving Repr, Inhabited

/-- Convert `UnsafeCell` intervals within `size` into a per-byte freeze mask
(`true` iff outside all cells). -/
def cellsToFreezeMask (cells : SpecList (Offset × Size)) (size : Size) :
    PanicM (SpecList Bool) := do
  let padded_front := (Size.ZERO, Size.ZERO) :: cells
  let padded_back := cells ++ [(size, Size.ZERO)]
  let mut mask : List Bool := []
  for (current, next) in padded_front.zip padded_back do
    let cellPart ← SpecList.fromElemM false current.2.bytes
    mask := mask ++ cellPart
    let no_cell_size := next.1.bytes - (current.1 + current.2).bytes
    let noCellPart ← SpecList.fromElemM true no_cell_size
    mask := mask ++ noCellPart
  assertM (SpecList.len mask == size.bytes) "cells_to_freeze_mask: mask length mismatch"
  return mask

/-- Compute the per-byte freeze mask of a pointee
(`spec/mem/tree_borrows/reborrow_settings.md`). -/
def UnsafeCellStrategy.freezeMask {Prov : Type}
    (self : UnsafeCellStrategy) (layout : LayoutStrategy)
    (ptr_metadata : Option (PointerMeta Prov))
    (vtable_lookup : ThinPointer Prov → PanicM VTable) : PanicM (SpecList Bool) :=
  match self, layout, ptr_metadata with
  | .Sized cells, .Sized size _, _ =>
    cellsToFreezeMask cells size
  | .Slice element_cells, .Slice size _, some (.ElementCount count) => do
    let element_mask ← cellsToFreezeMask element_cells size
    if count ≤ 0 then
      return []
    else
      let mut mask : List Bool := []
      for _ in [0:count.toNat] do
        mask := mask ++ element_mask
      return mask
  | .TraitObject, .TraitObject _, some (.VTablePointer ptr) => do
    let vtable ← vtable_lookup ptr
    cellsToFreezeMask vtable.cells vtable.size
  | .Tuple head_cells tail_cells, .Tuple head tail, _ => do
    let head_mask ← cellsToFreezeMask head_cells head.«end»
    let tail_mask ← UnsafeCellStrategy.freezeMask tail_cells tail ptr_metadata vtable_lookup
    return head_mask ++ tail_mask
  | _, _, _ => specPanic "Invalid LayoutStrategy and PointerMeta combination"

namespace ReborrowSettings

/-- Compute reborrow permissions for `ptr` at type `ptr_type`, or `none` if no reborrow
happens. -/
def new (ptr : Pointer TreeBorrowsProvenance) (ptr_type : PtrType)
    (fn_entry : Bool) (params : TreeBorrowsParams) (fn_implicit_writes : Bool)
    (vtable_lookup : ThinPointer TreeBorrowsProvenance → PanicM VTable) :
    PanicM (Option ReborrowSettings) := do
  let some pointee_info := ptr_type.safePointee
    | return none
  match ptr_type with
  | .Ref .Mutable pointee | .Box pointee =>
    if !pointee.unpin then
      return none
  | _ => pure ()

  let «protected» : Protected :=
    if fn_entry then
      match ptr_type with
      | .Box _ => .Weak
      | _ => .Strong
    else
      .No

  let implicit_writes_enabled := «protected».yes && params.implicit_writes && fn_implicit_writes

  let perm (inside freeze : Bool) : PanicM Permission :=
    let mk_perm (unprot : PermissionUnprot) (prot : PermissionProt) : Permission :=
      if «protected».yes then .Prot prot else .Unprot unprot
    match ptr_type with
    | .Ref .Immutable _ =>
      if freeze then
        pure (mk_perm .Frozen (.Frozen false))
      else
        pure (mk_perm .Cell .Cell)
    | .Ref .Mutable _ | .Box _ => do
      if implicit_writes_enabled && inside then
        assertM «protected».yes "implicit_writes_enabled implies protected"
        return .Prot .Unique
      else
        return mk_perm
          (if freeze then .Reserved else .ReservedIm)
          (.Reserved false false)
    | .Raw _ | .FnPtr | .VTablePtr _ =>
      specPanic
        ("safe_pointee() returns None for Raw, FnPtr, and VTablePtr; " ++
         "should have returned early on function entry")

  let mask ← pointee_info.unsafe_cells.freezeMask pointee_info.layout ptr.metadata vtable_lookup
  let inside ← mask.mapM (fun freeze => perm true freeze)
  let outside ← perm false pointee_info.freeze
  return some { inside := inside, outside := outside, «protected» := «protected» }

end ReborrowSettings

/-- Per-allocation borrow tree stored in `BasicMemory` (`spec/mem/tree_borrows/memory.md`). -/
structure TreeBorrowsAllocationExtra where
  root : Node
  deriving Repr, Inhabited

/-- Per-frame protector list stored in `StackFrame.extra` (`spec/mem/tree_borrows/memory.md`). -/
structure TreeBorrowsFrameExtra where
  protectors : SpecList TreeBorrowsProvenance
  deriving Repr, Inhabited

namespace TreeBorrowsFrameExtra

def new : TreeBorrowsFrameExtra :=
  { protectors := SpecList.empty }

end TreeBorrowsFrameExtra

/-- Tree Borrows memory model parameterized by `Target T` (`spec/mem/tree_borrows/memory.md`). -/
structure TreeBorrowsMemory (T : Type) where
  params : TreeBorrowsParams
  mem : BasicMemory T Path TreeBorrowsAllocationExtra
  deriving Repr, Inhabited

end

namespace TreeBorrowsMemory

@[expose] public section

def new {T : Type} (params : TreeBorrowsParams) : TreeBorrowsMemory T :=
  { params := params, mem := BasicMemory.new }

def reborrow {T : Type}
    (self : TreeBorrowsMemory T) (ptr : ThinPointer TreeBorrowsProvenance)
    (settings : ReborrowSettings) (frame_extra : TreeBorrowsFrameExtra) :
    ResultPanicM
      (ThinPointer TreeBorrowsProvenance × TreeBorrowsMemory T × TreeBorrowsFrameExtra) := do
  let pointee_size ← liftM ((Size.fromBytes (SpecList.len settings.inside)).unwrapM
    "TreeBorrowsMemory.reborrow: negative pointee size")
  let _ ← self.mem.checkPtr ptr pointee_size
  let some (alloc_id, parent_path) := ptr.provenance
    | do
      liftM (assertM pointee_size.isZero
        "TreeBorrowsMemory.reborrow: nonzero pointee without provenance")
      return (ptr, self, frame_extra)
  let (child_path, allocations') ←
    SpecList.mutateAtM self.mem.allocations alloc_id.id fun allocation => do
      let alloc_size := allocation.size
      let offset ← liftM ((Size.fromBytes (ptr.addr - allocation.addr)).unwrapM
        "TreeBorrowsMemory.reborrow: negative offset")
      let mut permissions ← liftM (SpecList.fromElemM settings.outside alloc_size.bytes)
      if settings.inside.length > 0 then
        permissions ←
          liftM (SpecList.writeSubsliceAtIndexM permissions offset.bytes settings.inside)
      let child_node := Node.mk [] permissions settings.«protected»
      liftM (assertM
        (child_node.permissions.all (fun x => x.matchesProtector child_node.«protected»))
        "TreeBorrowsMemory.reborrow: node protector invariant violated")
      let (child_path, root1) ← liftM (allocation.extra.root.addNode parent_path child_node)
      let mut rootCur := root1
      let mut idx : Int := 0
      for perm in settings.inside do
        if let some access := perm.initAccess then
          let idxSize ← liftM ((Size.fromBytes idx).unwrapM
            "TreeBorrowsMemory.reborrow: negative init access index")
          rootCur ←
            rootCur.access (some child_path) access (offset + idxSize) (Size.fromBytesConst 1)
        idx := idx + 1
      return (child_path, { allocation with extra := { root := rootCur } })
  let frame_extra' :=
    if settings.«protected».yes then
      { protectors := SpecList.push frame_extra.protectors (alloc_id, child_path) }
    else
      frame_extra
  let mem' : TreeBorrowsMemory T := { self with mem := { allocations := allocations' } }
  return ({ ptr with provenance := some (alloc_id, child_path) }, mem', frame_extra')

def releaseProtector {T : Type}
    (self : TreeBorrowsMemory T) (provenance : TreeBorrowsProvenance) :
    ResultPanicM (TreeBorrowsMemory T) := do
  let (alloc_id, path) := provenance
  let ((), allocations') ←
    SpecList.mutateAtM self.mem.allocations alloc_id.id fun allocation => do
      let (protector_accesses, root1) ←
        liftM <| Node.accessNode path allocation.extra.root fun node => do
          assertM node.«protected».yes "release_protector: node is not protected"
          let list_of_perms_and_accesses ← node.permissions.mapM Permission.unprotect
          let perms' := list_of_perms_and_accesses.map Prod.fst
          let accesses := list_of_perms_and_accesses.map Prod.snd
          return (accesses, Node.mk node.children perms' node.«protected»)
      let allocation1 := { allocation with extra := { root := root1 } }
      if !allocation1.live then
        return ((), allocation1)
      let root2 ← root1.releaseProtector (some path) protector_accesses
      return ((), { allocation1 with extra := { root := root2 } })
  return { self with mem := { allocations := allocations' } }

def allocate {T : Type} [Target T] (self : TreeBorrowsMemory T)
    (kind : AllocationKind) (size : Size) (align : Align) :
    NdResultM TreeBorrowsProvenance (ThinPointer TreeBorrowsProvenance × TreeBorrowsMemory T) := do
  let perms := List.replicate size.bytesNat (Permission.Unprot .Unique)
  let root := Node.mk [] perms .No
  let path : Path := []
  let extra : TreeBorrowsAllocationExtra := { root := root }
  let (ptr, mem') ← self.mem.allocate kind size align path extra
  return (ptr, { self with mem := mem' })

def deallocate {T : Type} (self : TreeBorrowsMemory T)
    (ptr : ThinPointer TreeBorrowsProvenance) (kind : AllocationKind)
    (size : Size) (align : Align) :
    ResultPanicM (TreeBorrowsMemory T) := do
  let mem' ← self.mem.deallocate ptr kind size align fun extra path => do
    let root1 ← extra.root.access (some path) .Write Size.ZERO size
    if root1.containsStrongProtectorPreventingDeallocation then
      throwUb "Tree Borrows: deallocating strongly protected allocation"
    return { root := root1 }
  return { self with mem := mem' }

def load {T : Type} (self : TreeBorrowsMemory T)
    (ptr : ThinPointer TreeBorrowsProvenance) (len : Size) (align : Align) :
    ResultPanicM (SpecList (AbstractByte TreeBorrowsProvenance) × TreeBorrowsMemory T) := do
  let (bytes, mem') ← self.mem.load ptr len align fun extra path offset => do
    let root1 ← extra.root.access (some path) .Read offset len
    return { root := root1 }
  return (bytes, { self with mem := mem' })

def store {T : Type} (self : TreeBorrowsMemory T)
    (ptr : ThinPointer TreeBorrowsProvenance)
    (bytes : SpecList (AbstractByte TreeBorrowsProvenance)) (align : Align) :
    ResultPanicM (TreeBorrowsMemory T) := do
  let size ← liftM ((Size.fromBytes (SpecList.len bytes)).unwrapM
    "TreeBorrowsMemory.store: negative bytes length")
  let mem' ← self.mem.store ptr bytes align fun extra path offset => do
    let root1 ← extra.root.access (some path) .Write offset size
    return { root := root1 }
  return { self with mem := mem' }

def isDereferenceable {T : Type} (self : TreeBorrowsMemory T)
    (ptr : ThinPointer TreeBorrowsProvenance) (len : Size) : PanicM Bool :=
  self.mem.isDereferenceable ptr len

def dereferenceable {T : Type} (self : TreeBorrowsMemory T)
    (ptr : ThinPointer TreeBorrowsProvenance) (len : Size) : ResultPanicM Unit := do
  let _ ← self.mem.checkPtr ptr len
  pure ()

end

public section

theorem isOk_dereferenceable {T : Type} (self : TreeBorrowsMemory T)
    (ptr : ThinPointer TreeBorrowsProvenance) (len : Size) :
    ResultPanicM.isOk (self.dereferenceable ptr len) =
      self.isDereferenceable ptr len :=
  BasicMemory.isOk_dereferenceable self.mem ptr len

end

@[expose] public section

def retagPtr {T : Type} (self : TreeBorrowsMemory T)
    (frame_extra : TreeBorrowsFrameExtra) (ptr : Pointer TreeBorrowsProvenance)
    (ptr_type : PtrType) (fn_entry fn_implicit_writes : Bool)
    (vtable_lookup : ThinPointer TreeBorrowsProvenance → PanicM VTable) :
    ResultPanicM
      (Pointer TreeBorrowsProvenance × TreeBorrowsMemory T × TreeBorrowsFrameExtra) := do
  let settingsOpt ← liftM
    (ReborrowSettings.new ptr ptr_type fn_entry self.params fn_implicit_writes vtable_lookup)
  match settingsOpt with
  | some settings =>
    let (thin', mem', frame_extra') ← self.reborrow ptr.thin_pointer settings frame_extra
    return (thin'.widen ptr.metadata, mem', frame_extra')
  | none =>
    return (ptr, self, frame_extra)

def endCall {T : Type} (self : TreeBorrowsMemory T) (extra : TreeBorrowsFrameExtra) :
    ResultPanicM (TreeBorrowsMemory T) := do
  let mut cur := self
  for provenance in extra.protectors do
    cur ← cur.releaseProtector provenance
  return cur

def leakCheck {T : Type} (self : TreeBorrowsMemory T) : ResultPanicM Unit :=
  self.mem.leakCheck

end

end TreeBorrowsMemory

@[expose] public section

instance {T : Type} [Target T] : Memory (TreeBorrowsMemory T) where
  T := T
  Provenance := TreeBorrowsProvenance
  FrameExtra := TreeBorrowsFrameExtra
  Params := TreeBorrowsParams
  allocId := Prod.fst
  new params := TreeBorrowsMemory.new params
  allocate m kind size align := m.allocate kind size align
  deallocate m ptr kind size align := m.deallocate ptr kind size align
  store m ptr bytes align := m.store ptr bytes align
  load m ptr len align := m.load ptr len align
  is_dereferenceable m ptr len := m.isDereferenceable ptr len
  dereferenceable m ptr len := m.dereferenceable ptr len
  retag_ptr m fe ptr ptr_type fn_entry fn_implicit_writes vtable_lookup :=
    m.retagPtr fe ptr ptr_type fn_entry fn_implicit_writes vtable_lookup
  new_call := TreeBorrowsFrameExtra.new
  end_call m fe := m.endCall fe
  leak_check m := m.leakCheck

end

end MiniRust
