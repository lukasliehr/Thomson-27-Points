"""Run the original 27-charge verification driver from the repository root."""

import os
from pathlib import Path
import runpy


if __name__ == "__main__":
    root = Path(__file__).resolve().parent
    compiler = root / ".tools/bin/g++"
    if compiler.is_file():
        os.environ.setdefault("CXX", str(compiler))
    runpy.run_path(str(root / "Certificates/Reference/verify.py"), run_name="__main__")
