/-!
# Shared First-Order Lean 4 Benchmark Kernels (`bench/lcnf/BenchKernels.lean`)

Compiled verbatim by **both**:
1. **Verified `LeanLCNF → LeanQbe`** (`lcnf_of_lean!` → `lowerModule` → `LeanQbe.T` x86-64
   native assembly linked with the verified 80-function C0 runtime `rtC0CoreMod`), and
2. **Lean 4's built-in C backend** (`lean -c` → `clang -O3`).

Covers 6 realistic first-order Lean 4 workloads:
1. `astEvalBench`      — recursive expression-AST heap construction + evaluation + Perceus free
2. `listPipeBench`     — linked-list build + filter + map + fold + Perceus RC deallocation
3. `arrayStencilBench` — `Array UInt64` COW/in-place mutation + map-filter-fold passes
4. `collatzSweepBench` — tight unboxed `UInt64` Collatz stopping-time & SplitMix64 loop
5. `byteParserBench`   — `ByteArray` LEB128 varint packet builder + state-machine parser/checksum
6. `bignatLucasBench`  — multi-limb arbitrary-precision `Nat` (`≥ 2^63`) recurrence + Perceus free
-/

-- BEGIN LCNF BENCH KERNELS

/-! ### 1. Recursive Expression AST Construction + Eval (`ast_eval`) -/

inductive ExprAst where
  | lit (v : UInt64)
  | add (l r : ExprAst)
  | mul (l r : ExprAst)
  | xor (l r : ExprAst)

def buildAst : Nat → UInt64 → ExprAst
  | 0, s => .lit ((s * 6364136223846793005 + 1442695040888963407) &&& 0xffff)
  | d + 1, s =>
    let s1 := s * 2862933555777941757 + 3037000493
    let s2 := s1 * 2862933555777941757 + 3037000493
    let l := buildAst d s1
    let r := buildAst d s2
    match (s >>> 16) &&& 3 with
    | 0 => .add l r
    | 1 => .mul l r
    | 2 => .xor l r
    | _ => .add l r

def evalAst : (@& ExprAst) → UInt64
  | .lit v => v
  | .add l r => evalAst l + evalAst r
  | .mul l r => (evalAst l * 3 + 1) * (evalAst r ||| 1)
  | .xor l r => (evalAst l ^^^ (evalAst r <<< 1)) + 7

def astEvalLoop : Nat → Nat → UInt64 → UInt64 → UInt64
  | 0, _, _, acc => acc
  | r + 1, depth, seed, acc =>
    let t := buildAst depth seed
    let v := evalAst t
    astEvalLoop r depth (seed + 0x9e3779b97f4a7c15) (acc * 131 + v)

@[noinline] def astEvalBench (depth reps : Nat) : Nat :=
  ((astEvalLoop reps depth 0x123456789abcdef0 0) &&& 0x3fffffffffffffff).toNat

/-! ### 2. Linked-List Map-Filter-Fold Pipeline (`list_pipeline`) -/

def mkRandList : Nat → UInt64 → List UInt64 → List UInt64
  | 0, _, acc => acc
  | n + 1, s, acc =>
    let s' := s * 6364136223846793005 + 1442695040888963407
    mkRandList n s' ((s' >>> 32) :: acc)

def filterListMod3 : List UInt64 → List UInt64 → List UInt64
  | [], acc => acc
  | x :: xs, acc =>
    if x % 3 == 0 then filterListMod3 xs acc
    else filterListMod3 xs (x :: acc)

def mapListMix : List UInt64 → List UInt64 → List UInt64
  | [], acc => acc
  | x :: xs, acc =>
    let y := (x ^^^ (x >>> 17)) * 0xbf58476d1ce4e5b9
    mapListMix xs (y :: acc)

def foldListHash : (@& List UInt64) → UInt64 → UInt64
  | [], acc => acc
  | x :: xs, acc => foldListHash xs ((acc * 1099511628211) ^^^ x)

def listPipeIter : Nat → Nat → UInt64 → UInt64 → UInt64
  | 0, _, _, acc => acc
  | r + 1, n, seed, acc =>
    let xs0 := mkRandList n seed []
    let xs1 := filterListMod3 xs0 []
    let xs2 := mapListMix xs1 []
    let h := foldListHash xs2 acc
    listPipeIter r n (seed + 0x517cc1b727220a95) h

@[noinline] def listPipeBench (n reps : Nat) : Nat :=
  ((listPipeIter reps n 42 0xcbf29ce484222325) &&& 0x3fffffffffffffff).toNat

/-! ### 3. `Array UInt64` In-Place Stencil & Map-Filter-Fold (`array_stencil`) -/

def fillArrLoop (n i : Nat) (s : UInt64) (arr : Array UInt64) : Array UInt64 :=
  if _h : i < n then
    let s' := s * 6364136223846793005 + 1
    fillArrLoop n (i + 1) s' (arr.push (s' >>> 16))
  else arr
termination_by n - i

def stencilStepLoop (n i : Nat) (salt : UInt64) (arr : Array UInt64) : Array UInt64 :=
  if _h : i + 1 < n then
    let a := arr[i]!
    let b := arr[i + 1]!
    let v := ((a + b + salt) ^^^ (a >>> 13)) * 0x9e3779b97f4a7c15
    stencilStepLoop n (i + 1) salt (arr.set! i v)
  else arr
termination_by n - i

def stencilRounds : Nat → Nat → UInt64 → Array UInt64 → Array UInt64
  | 0, _, _, arr => arr
  | r + 1, n, salt, arr =>
    let arr' := stencilStepLoop n 0 salt arr
    stencilRounds r n (salt + 0x100000001b3) arr'

def foldFilterArr (arr : @& Array UInt64) (n i : Nat) (acc : UInt64) : UInt64 :=
  if _h : i < n then
    let v := arr[i]!
    let acc' : UInt64 :=
      if (v &&& 1) == 0 then (acc * (33 : UInt64)) + v else acc ^^^ (v >>> 7)
    foldFilterArr arr n (i + 1) acc'
  else acc
termination_by n - i

@[noinline] def arrayStencilBench (n reps : Nat) : Nat :=
  let arr0 := fillArrLoop n 0 0xdeadbeefcafebabe (Array.emptyWithCapacity n)
  let arr1 := stencilRounds reps arr0.size 7 arr0
  let chk := foldFilterArr arr1 arr1.size 0 0
  (chk &&& 0x3fffffffffffffff).toNat

/-! ### 4. Collatz Stopping-Time + SplitMix64 Sweep (`collatz_sweep`) -/

partial def collatzLen (x : UInt64) (steps : UInt64) : UInt64 :=
  if x <= 1 then steps
  else if (x &&& 1) == 0 then collatzLen (x >>> 1) (steps + 1)
  else collatzLen (x * 3 + 1) (steps + 1)

partial def collatzOuter (cur limit : UInt64) (acc : UInt64) : UInt64 :=
  if cur <= limit then
    let c := collatzLen cur 0
    let z := (cur + c) * 0x9e3779b97f4a7c15
    let z1 := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
    collatzOuter (cur + 1) limit (acc + c + (z1 >>> 48))
  else acc

def collatzReps : Nat → UInt64 → UInt64 → UInt64
  | 0, _, acc => acc
  | r + 1, limit, acc =>
    let s := collatzOuter 1 limit (UInt64.ofNat r)
    collatzReps r limit (acc * 131 + s)

@[noinline] def collatzSweepBench (limit reps : Nat) : Nat :=
  ((collatzReps reps (UInt64.ofNat limit) 0) &&& 0x3fffffffffffffff).toNat

/-! ### 5. `ByteArray` LEB128 Packet Builder + Checksum Parser (`byte_parser`) -/

def pushVarint : Nat → UInt64 → ByteArray → ByteArray
  | 0, _, ba => ba
  | fuel + 1, v, ba =>
    let lo : UInt8 := UInt8.ofNat (v &&& 0x7f).toNat
    let hi := v >>> 7
    if hi == 0 then ba.push lo
    else pushVarint fuel hi (ba.push (lo ||| 0x80))

def buildPacketStream (n i : Nat) (s : UInt64) (ba : ByteArray) : ByteArray :=
  if _h : i < n then
    let s' := s * 6364136223846793005 + 1442695040888963407
    let tag : UInt8 := UInt8.ofNat ((s' >>> 56) &&& 3).toNat
    let payload : UInt64 := (s' >>> 20) &&& 0x1fffffff
    let ba1 := ba.push tag
    let ba2 := pushVarint 6 payload ba1
    buildPacketStream n (i + 1) s' ba2
  else ba
termination_by n - i

partial def decodeVarint (ba : @& ByteArray) (sz pos : Nat) (shift : UInt64)
    (acc : UInt64) : Nat × UInt64 :=
  if pos < sz then
    let b := (ba.get! pos).toUInt64
    let acc' := acc ||| ((b &&& 0x7f) <<< shift)
    if (b &&& 0x80) == 0 then (pos + 1, acc')
    else decodeVarint ba sz (pos + 1) (shift + 7) acc'
  else (pos, acc)

partial def parseStreamLoop (ba : @& ByteArray) (sz pos : Nat) (hash : UInt64) : UInt64 :=
  if pos < sz then
    let tag := (ba.get! pos).toUInt64
    let (pos', val) := decodeVarint ba sz (pos + 1) 0 0
    let hash' : UInt64 :=
      if tag == 0 then (hash * (16777619 : UInt64)) ^^^ val
      else if tag == 1 then (hash + val * (31 : UInt64)) ^^^ (hash >>> 13)
      else if tag == 2 then (hash ^^^ (val <<< 5)) * (131 : UInt64)
      else hash + (val ^^^ (0x5bd1e995 : UInt64))
    parseStreamLoop ba sz pos' hash'
  else hash

def parseStreamReps : Nat → (@& ByteArray) → UInt64 → UInt64
  | 0, _, acc => acc
  | r + 1, ba, acc =>
    let h := parseStreamLoop ba ba.size 0 (acc + UInt64.ofNat r)
    parseStreamReps r ba ((acc * (257 : UInt64)) ^^^ h)

@[noinline] def byteParserBench (nRecords reps : Nat) : Nat :=
  let empty := ByteArray.emptyWithCapacity (nRecords * 5)
  let stream := buildPacketStream nRecords 0 0x9e3779b97f4a7c15 empty
  let h := parseStreamReps reps stream 0x811c9dc5
  (h &&& 0x3fffffffffffffff).toNat

/-! ### 6. Arbitrary-Precision `Nat` (`≥ 2^63`) Recurrence (`bignat_lucas`) -/

def bigLucasStep : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | k + 1, a, b => bigLucasStep k b (a + b + 3)

def bigLucasReps : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | r + 1, steps, acc =>
    let v := bigLucasStep steps (r + 2) (r + 5)
    bigLucasReps r steps ((acc * 131 + (v % 1000000007)) % 1000000007)

@[noinline] def bignatLucasBench (steps reps : Nat) : Nat :=
  bigLucasReps reps steps 0

-- END LCNF BENCH KERNELS
