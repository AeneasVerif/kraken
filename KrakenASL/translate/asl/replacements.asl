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
// knows; an address outside it faults. In the Lean translation these two
// primitives read and write the memory component of the state related to
// Kraken's `dmem` by `Rel`; the bodies here serve type-checking and
// `aslref` runs only.
readonly func KrakenMemRead{size : integer{8, 16, 32, 64, 128, 256}}(address : bits(64)) => bits(size)
begin
    return Zeros{size};
end;

func KrakenMemWrite{size : integer{8, 16, 32, 64, 128, 256}}(address : bits(64), value : bits(size))
begin
    return;
end;

// Replaces the spec's single-copy-atomic access. The spec's version
// translates the virtual address, checks permissions, tags, watchpoints and
// external aborts, then accesses physical memory. Kraken has no translation
// (virtual = physical, `Rel`), and the checks it drops are excluded by
// `Inv` (GAPS.md). Alignment is checked by the caller, `Mem`, which is kept.
accessor AArch64_MemSingle{size : integer{8, 16, 32, 64, 128, 256}}(address : bits(64),
                                                                    accdesc : AccessDescriptor,
                                                                    aligned : boolean
                                                                   ) <=> value : bits(size)
begin
    getter
        return KrakenMemRead{size}(address);
    end;

    setter
        KrakenMemWrite{size}(address, value);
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
