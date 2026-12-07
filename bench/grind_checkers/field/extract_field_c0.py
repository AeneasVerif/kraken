#!/usr/bin/env python3
"""Thin wrapper delegating `fieldModule` C0 extraction to `../extract_cutsat_c0.py`."""
from __future__ import annotations

import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1]))
import extract_cutsat_c0  # noqa: E402

if __name__ == "__main__":
    extract_cutsat_c0.main(["--suite", "field", *sys.argv[1:]])
