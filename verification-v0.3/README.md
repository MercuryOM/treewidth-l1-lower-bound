# Lean 4 verification supplement

Both asymptotic lower bounds, including the expander existence step, are formalized. The treewidth or excluded clique parameter grows. This does not contradict the fixed-minor GNRS conjecture.

See Growth.lean (widthGrowth and minorGrowth), Inspect.lean and Bridge.lean. The 28 audited modules are supplemented by the inspection file and a proof for nonempty finite-distortion witnesses.

## Reproduction

Use Python 3.11+, Git and Lean 4.38.0-rc1 on PATH (including leanexport, leanchecker and leanchecker-paranoid). The tested platform was Windows. Use a built Mathlib checkout with the Git revisions in lock.json. For instance, create a separate Lake project pinned to the listed mathlib revision and run lake update and lake exe cache get. Pass its .lake/packages path, containing all nine Git checkouts, to the script. Use a temporary volume with several GB free.

    python -B verify.py /path/to/.lake/packages --check-only
    python -B verify.py /path/to/.lake/packages

The script verifies hashes and dependency commits, compiles project sources in a fresh temporary directory, checks the main axiom reports, exports the main and supplementary declarations separately, then replays each export. Local audits used cached external dependencies and two checker modes from the same toolchain. They did not rebuild the compiler or Mathlib from scratch. The earlier PDF describes the verification status at the time of writing.

AI systems contributed substantially to the research, formalization, code, writing and verification. This is a local computational check, not external peer review or a priority claim. Original contributions © 2026 MercuryOM. All rights reserved. Third-party terms are unchanged.
