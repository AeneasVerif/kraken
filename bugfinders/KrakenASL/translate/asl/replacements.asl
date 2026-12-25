// KrakenASL replacements: our definitions of the spec functions whose real
// behaviour lies outside Kraken's state. Each replaces the spec function of
// the same name and signature (the slicer leaves the original out). TRUSTED:
// each is listed in bugfinders/KrakenASL/TRUST.md with the reason it is faithful.
//
// This file is our own text, not Arm's.

// The outcome of an exception: every exception the spec raises ends here.
// Kraken models a fault as the end of execution, so the exception's routing
// and delivery (target exception level, vector, saved state) are not
// modelled; the exception record is kept so that the Lean translation can
// relate the kind of fault to Kraken's.
type KrakenException of exception {
    target_el : bits(2),
    exc : ExceptionRecord
};

// Replaces the spec's exception entry. The arguments are the spec's own;
// the return address and vector offset matter only to delivery.
noreturn func AArch64_TakeException(target_el : bits(2), exception_in : ExceptionRecord,
                                    preferred_exception_return : bits(64), vect_offset_in : integer)
begin
    throw KrakenException { target_el = target_el, exc = exception_in };
end;

// Kraken's data memory: a flat, byte-addressed store of the bytes Kraken
// knows. In the Lean translation these three primitives read the memory
// component of the state, which `Rel` relates to Kraken's `dmem`
// (bugfinders/KrakenASL/Asl/Env.lean); the bodies here serve type-checking and `aslref`
// runs only.
readonly impdef func KrakenMemMapped(address : bits(64), bytes : integer) => boolean
begin
    return TRUE;
end;

readonly impdef func KrakenMemRead{size : integer{8, 16, 32, 64, 128, 256}}(address : bits(64)) => bits(size)
begin
    return Zeros{size};
end;

impdef func KrakenMemWrite{size : integer{8, 16, 32, 64, 128, 256}}(address : bits(64), value : bits(size))
begin
    return;
end;

// Replaces the spec's single-copy-atomic access. The spec's version
// translates the virtual address, checks permissions, tags, watchpoints and
// external aborts, then accesses physical memory. Kraken has no translation
// (virtual = physical, `Rel`): an address Kraken does not map takes a
// level 3 translation fault, as an unmapped page would, through the spec's
// own abort path. Of the checks dropped, some are excluded by `Inv`
// (translation, tagging); memory type, permissions and watchpoints are not
// (limits: GAPS.md, GAP-10 and GAP-13). MTE tag checks are excluded by `Inv` too, enforced by
// `KrakenTagCheck` below. Top-byte-ignore is not modelled: an address that
// is not user space is refused by `KrakenAddrCheck` below. Alignment is
// checked by the caller, `Mem`, which is kept, and so is the spec's
// assertion on the address (`KrakenSingleCheck` below).
accessor AArch64_MemSingle{size : integer{8, 16, 32, 64, 128, 256}}(address : bits(64),
                                                                    accdesc : AccessDescriptor,
                                                                    aligned : boolean
                                                                   ) <=> value : bits(size)
begin
    getter
        KrakenSingleCheck(address, size DIV 8, accdesc);
        KrakenTagCheck(accdesc, TRUE);
        KrakenAddrCheck(address);
        KrakenMemCheck(address, size DIV 8, accdesc);
        return KrakenMemRead{size}(address);
    end;

    setter
        KrakenSingleCheck(address, size DIV 8, accdesc);
        KrakenTagCheck(accdesc, FALSE);
        KrakenAddrCheck(address);
        KrakenMemCheck(address, size DIV 8, accdesc);
        KrakenMemWrite{size}(address, value);
    end;
end;

// The assertion the spec's single-copy-atomic read and write
// (`AArch64_MemSingleRead`, `AArch64_MemSingleWrite`) make on their
// address, which the replacement above would otherwise drop: with
// FEAT_LSE2 the access lies in one atomicity granule (or is a 32-byte
// SIMD access with FEAT_LS64WB); without it, the access is aligned to its
// size. `Mem` is meant to call it only so; keeping the assertion makes
// every theorem show that it does, for the granules `Inv` allows.
func KrakenSingleCheck(address : bits(64), bytes : integer{1, 2, 4, 8, 16, 32},
                       accdesc : AccessDescriptor)
begin
    if !IsFeatureImplemented(FEAT_LSE2) then
        assert IsAlignedSize(address, bytes);
    elsif !(bytes == 32 && accdesc.acctype == AccessType_ASIMD &&
            IsFeatureImplemented(FEAT_LS64WB)) then
        assert AllInSCAGranule(address, bytes);
    end;
end;

// Stands in for the spec's MTE tag check, which the replacement above
// drops: an access the spec might tag check, while tag-check faults have
// an effect, is a model failure, so every theorem must show it is not
// reached. Deliberately broader than the spec: it ignores which accesses
// are actually tag checked (whether MTE is enabled, PSTATE.TCO, top-byte
// and TCMA settings, the memory's tag type), so it can only make the
// theorems claim less.
func KrakenTagCheck(accdesc : AccessDescriptor, read : boolean)
begin
    if accdesc.tagchecked && AArch64_EffectiveTCF(accdesc.el, read) != TCFType_Ignore then
        unreachable;
    end;
end;

// Refuses an access through an address that is not user space (`Low` in
// Statement.lean: bits 63 to 55 zero). Kraken's flat memory has no
// top-byte-ignore, so an access through a tagged or kernel address is
// outside the model: rather than claim a translation fault where a
// processor with top-byte-ignore on succeeds, it is a model failure, so
// every theorem must show it is not reached. Under `Rel.memLow` (every
// mapped byte is `Low`) an access Kraken lets succeed is to mapped, hence
// `Low`, bytes, so it passes. Checking the first byte of each call
// suffices: no single call here wraps past 2^64 from a `Low` address, and
// a byte of it at 2^55 or above is unmapped under `Rel.memLow`, so the
// call takes the translation fault below, as a processor faults on an
// address beyond the user address range (possibly with another fault
// status). Where the caller `Mem` splits an access (the second element of
// a pair, or the bytes of a misaligned access), a later call whose own
// address is at or above 2^55 is instead a model failure here. Both cases
// are harmless: Kraken faults on such an access (the bytes are unmapped
// under `Rel.memLow`), so no theorem claims anything of it.
func KrakenAddrCheck(address : bits(64))
begin
    if !IsZero(address[63:55]) then
        unreachable;
    end;
end;

// The translation fault for an access to memory Kraken does not map.
func KrakenMemCheck(address : bits(64), bytes : integer, accdesc : AccessDescriptor)
begin
    if !KrakenMemMapped(address, bytes) then
        var fault : FaultRecord = NoFault(accdesc, address);
        fault.statuscode = Fault_Translation;
        fault.level = 3;
        AArch64_Abort(fault);
    end;
end;

// Replaces the spec's memory-partitioning (MPAM) label for an access. The
// label travels with the access descriptor to the memory system and is
// read only by the physical access, which `AArch64_MemSingle` above
// replaces; it changes no state Kraken relates. Any label is allowed.
func GenMPAMAtEL(acctype : AccessType, el : bits(2)) => MPAMinfo
begin
    return ARBITRARY : MPAMinfo;
end;

// Arm's own ELUsingAArch32, unchanged but for its recursion limit, which
// Arm declares as 1 (ASL_FINDINGS.md, finding 22). Under `recurselimit N`
// at most N activations of the function may be live at once, the first
// included (aslref, and the ASL reference's examples), so 1 forbids any
// nested call. Yet the spec nests it: asking about EL0 or EL1 can ask about
// EL2 (ELStateUsingAArch32K, through ELIsInHost, with FEAT_VHE), and asking
// about EL0, EL1 or EL2 can ask about EL3 (through EffectiveSCR_EL3_RW and
// EffectiveSCR_EL3_NS). Each nested call asks about a strictly higher
// exception level, and the query about EL3 returns before nesting when
// AArch64 is implemented, so at most 3 activations are ever live. Depth 3
// needs AArch32 at EL0 to EL2, FEAT_VHE, FEAT_SEL2, FEAT_Secure, AArch64
// at every level and SCR_EL3.{NS,RW,EEL2} all 1; depth 2 occurs on common
// cores (AArch32 EL1 with VHE and the kernel at EL1; AArch32 EL0 with VHE).
// `check-recurselimit.py` pins Arm's limit, so that this replacement is
// dropped once Arm corrects it, and shows aslref failing at 2 here;
// `Proofs/RecLimit.lean` proves that the lowered limit 3 is never reached.
readonly func ELUsingAArch32(el : bits(2)) => boolean
                                     recurselimit 3
begin
    return ELStateUsingAArch32(el, IsSecureBelowEL3());
end;
