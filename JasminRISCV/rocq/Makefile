ROCQ ?= rocq c
ROCQFLAGS ?= -Q . JasminRISCVRocq

.PHONY: all export clean

all: UpstreamSpec.vo Equiv.vo

jasmin_riscv.ndjson: export.sh ../RocqExport.lean
	bash ./export.sh

UpstreamSpec.vo: UpstreamSpec.v
	$(ROCQ) $(ROCQFLAGS) UpstreamSpec.v

Equiv.vo: Equiv.v UpstreamSpec.vo jasmin_riscv.ndjson
	$(ROCQ) $(ROCQFLAGS) Equiv.v

export: jasmin_riscv.ndjson

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux jasmin_riscv.ndjson
