// KrakenASL replacements: our definitions of the spec functions whose real
// behaviour lies outside Kraken's state. Each replaces the spec function of
// the same name and signature (the slicer leaves the original out). TRUSTED:
// each is listed in KrakenASL/TRUST.md with the reason it is faithful.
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
// (KrakenASL/Asl/Env.lean); the bodies here serve type-checking and `aslref`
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
// `KrakenTagCheck` below. Alignment is checked by the caller, `Mem`, which
// is kept.
accessor AArch64_MemSingle{size : integer{8, 16, 32, 64, 128, 256}}(address : bits(64),
                                                                    accdesc : AccessDescriptor,
                                                                    aligned : boolean
                                                                   ) <=> value : bits(size)
begin
    getter
        KrakenTagCheck(accdesc, TRUE);
        KrakenMemCheck(address, size DIV 8, accdesc);
        return KrakenMemRead{size}(address);
    end;

    setter
        KrakenTagCheck(accdesc, FALSE);
        KrakenMemCheck(address, size DIV 8, accdesc);
        KrakenMemWrite{size}(address, value);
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
