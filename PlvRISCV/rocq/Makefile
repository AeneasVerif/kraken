ROCQ ?= rocq c
ROCQFLAGS ?= -Q . PlvRISCVRocq

.PHONY: all check export clean

all: UpstreamSpec.vo Equiv.vo

check: all
	rocq check -silent $(ROCQFLAGS) PlvRISCVRocq.UpstreamSpec PlvRISCVRocq.Equiv

plv_riscv.ndjson: export.sh ../RocqExport.lean ../Syntax.lean
	bash ./export.sh

UpstreamSpec.vo: UpstreamSpec.v
	$(ROCQ) $(ROCQFLAGS) UpstreamSpec.v

Equiv.vo: Equiv.v UpstreamSpec.vo plv_riscv.ndjson
	$(ROCQ) $(ROCQFLAGS) Equiv.v

export: plv_riscv.ndjson

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux plv_riscv.ndjson
