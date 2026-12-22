"""Common batched differential fuzzer harness shared between x86_64 and AArch64."""

import argparse
import json
import subprocess
import tempfile
import time
from collections import Counter
from pathlib import Path


def kraken(runner, *args, inp=None):
    res = subprocess.run([runner, *map(str, args)], input=inp, stdout=subprocess.PIPE, check=True)
    return json.loads(res.stdout)


def hardware_asm(asm_tests, seqs):
    """One binary that runs every sequence from Kraken's initial state and writes each final state
    to stdout, in the layout `parse_raw_state` reads."""
    state_bytes = asm_tests.STATE_BYTES
    blocks = [
        asm_tests.reset_state() + seq + asm_tests.save_state(f"_final_states + {i * state_bytes}")
        for i, seq in enumerate(seqs)
    ]
    total = state_bytes * len(seqs)
    return f"""
.bss
.balign 8
_final_states: .space {total}
{asm_tests.STACK_SECTION}
.text
.globl _start
_start:
{"".join(blocks)}
{asm_tests.write_and_exit("_final_states", total)}"""


def run_hardware(asm_tests, seqs, as_cmd, ld_cmd, emu_cmd=()):
    state_bytes = asm_tests.STATE_BYTES
    with tempfile.TemporaryDirectory() as tmp:
        src, obj, exe = (Path(tmp) / f"batch.{ext}" for ext in ("S", "o", "bin"))
        src.write_text(hardware_asm(asm_tests, seqs))
        subprocess.run([*as_cmd, "-o", obj, src], check=True)
        subprocess.run([*ld_cmd, asm_tests.LD_STACK, "-o", exe, obj], check=True)
        raw = subprocess.run([*emu_cmd, exe], check=True, capture_output=True, timeout=30).stdout
    return [asm_tests.parse_raw_state(raw[i * state_bytes:(i + 1) * state_bytes]) for i in range(len(seqs))]


def non_negative(s):
    n = int(s)
    if n < 0:
        raise argparse.ArgumentTypeError(f"{s} is negative")
    return n


def make_parser(description=None):
    p = argparse.ArgumentParser(description=description)
    p.add_argument("--seed", type=non_negative, default=42)
    p.add_argument("--batches", type=non_negative, default=5)
    p.add_argument("--batch-size", type=non_negative, default=100)
    p.add_argument("--length", type=non_negative, default=12)
    p.add_argument("--only", default="",
                   help="comma-separated mnemonic prefixes to restrict the instruction pool to, e.g. sha256,pshuf")
    return p


def run_fuzzer(asm_tests, as_cmd, ld_cmd, emu_cmd=(), description=None, generate_args=(), args=None):
    if args is None:
        args = make_parser(description).parse_args()
    only = [s.strip() for s in args.only.split(",") if s.strip()]

    per_mnemonic = Counter()
    failures = total = 0
    start = time.perf_counter()
    for b in range(args.batches):
        seed = args.seed + b
        request = {"seed": seed, "count": args.batch_size, "length": args.length, "only": only}
        generated = kraken(asm_tests.KRAKEN_RUNNER, *generate_args, "--generate", inp=json.dumps(request).encode())
        pool = generated["pool"]
        unmatched = [prefix for prefix in only if not any(m.startswith(prefix) for m in pool)]
        if unmatched:
            print(f"seed {seed}: no assemblable instruction has a mnemonic starting with {', '.join(unmatched)}")
            return 2
        if b == 0:
            print(f"pool: {len(pool)} mnemonics" + (f" matching {args.only}" if args.only else ""))
        seqs = generated["seqs"]
        per_mnemonic.update({m: 0 for m in pool})
        per_mnemonic.update(generated["runs"])
        preds = kraken(asm_tests.KRAKEN_RUNNER, "--batch", inp=json.dumps(seqs).encode())
        hw_states = run_hardware(asm_tests, seqs, as_cmd, ld_cmd, emu_cmd)
        for i, (seq, hw, k) in enumerate(zip(seqs, hw_states, preds, strict=True)):
            diffs = (
                asm_tests.compare_states(hw, asm_tests.ExecutionState(**k["state"]), [])
                if k["ok"]
                else [f"Kraken: {k['error']}"]
            )
            if diffs:
                failures += 1
                print(f"\n[FAIL] seed={seed} seq={i}:\n{seq}\n" + "\n".join(diffs))
        total += len(seqs)
        print(f"batch {b + 1}/{args.batches}: {total} seqs, {total / (time.perf_counter() - start):.0f} seq/s, {failures} failures")
    never = sorted(m for m, n in per_mnemonic.items() if n == 0)
    least = [(m, n) for m, n in per_mnemonic.most_common()[::-1] if n][:5]
    if never:
        print("never accepted into a sequence (jumps, or every form faults): " + ", ".join(never))
    print("least run: " + ", ".join(f"{m} ({n})" for m, n in least))
    return 1 if failures else 0
