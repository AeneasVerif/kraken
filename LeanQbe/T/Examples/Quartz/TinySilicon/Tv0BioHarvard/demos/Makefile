.PHONY: all rtl gls gls-only clean track1 track2 track3 track4 track5 track6 track7 track8 track9 track10 track11 track12 track13 track14 track15 track16 track17 track18 track19 track20 track21

WORKERS ?= 2

all: rtl

rtl:
	python3 run_demo_suite.py --workers $(WORKERS)

gls:
	python3 run_demo_suite.py --workers $(WORKERS) --gls

gls-only:
	python3 run_demo_suite.py --workers $(WORKERS) --gls-only

track1 track2 track3 track4 track5 track6 track7 track8 track9 track10 track11 track12 track13 track14 track15 track16 track17 track18 track19 track20 track21:
	python3 run_demo_suite.py --workers $(WORKERS) --track $(subst track,,$@)

clean:
	rm -rf build results
