#!/usr/bin/env python3
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from pcb_common._test_pcb_common_setup import *
from pcb_common._test_pcb_common_pipeline import *



if __name__ == "__main__":
    try:
        test_geometry_and_impedance()
        test_footprint_oracle()
        test_full_pipeline_and_negative_mutations()
        print("\n=== ALL pcb_common SELF-TESTS PASSED 100% ===")
    finally:
        shutil.rmtree(SCRATCH_OUT, ignore_errors=True)
