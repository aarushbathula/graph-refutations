# When counterexamples get cheap

An AI-assisted experiment in refuting machine-generated graph theory conjectures, run on 29 November 2026, and what it
suggests about the cost of verification.

**No priority is established.** The five refutations written up in detail were mostly public already, and many of the
results from the computer screen are probably known. Eight statements for which no earlier report was found were
submitted as AutoGraphForge issues [#9](https://github.com/JanPastorek/AutoGraphForge/issues/9) (one) and [#10](https://github.com/JanPastorek/AutoGraphForge/issues/10) (seven).
`code/check_issues.py` checks those graphs. This refers to refutations of the statements,
not to newness of the graphs: see the stricter check in [RESULTS.md](RESULTS.md). Nothing here is peer reviewed or checked by a human mathematician.

## Read
| File | What it is |
|---|---|
| [PROOF.md](PROOF.md) | Two graph families, the statements they refute, and the earlier work |
| [RESULTS.md](RESULTS.md) | The computer screen, its caveats and prior work |
| [Eulerian.lean](Eulerian.lean) | Lean proof of the five refutations in PROOF.md |
| [Burning.lean](Burning.lean) | Lean proof for an older, already-known family |
| [Families.lean](Families.lean) | Lean proof of the seven refutations in issue #10 |
| [code/](code/) | Screen, independent checker and results |

## Check the Lean proofs
With Lean 4.36.0 (no Mathlib needed):

    lean Eulerian.lean
    lean Burning.lean
    lean Families.lean

The printed axiom reports should list only `propext`, `Classical.choice` and `Quot.sound`.

## Rerun the code
Needs Python 3.9 or later with `networkx`, `numpy` and `scipy`, and a C++17 compiler.
Tested on macOS (Apple Silicon) with Python 3.9.6, networkx 3.2.1, numpy 2.0.2 and scipy 1.13.1.

The conjecture file belongs to [AutoGraphForge](https://github.com/JanPastorek/AutoGraphForge) and is not copied here.
Download `results/survivors_by_touch.txt` from that repository into `code/data/`. The version used has SHA-256
`daf669ebebf5732e86da093036059ed619424174ec291cc68329dce58a38a958`; later versions may differ.

    cd code
    clang++ -O3 -march=native -std=c++17 -o inv inv.cpp
    python3 test_inv.py
    python3 eulerian_check.py
    python3 check_issues.py

The full sequence is in [RESULTS.md](RESULTS.md). `screen.py` takes about 45 minutes on an 8-core laptop and overwrites
`results.json`.

## How it was made
The search, code, proofs and drafting were done by Claude Sonnet 5.5, in a session directed by a person with no
background in graph theory. A second Claude instance, Claude Opus 5.5 and OpenAI's GPT 6.1 Sol reviewed the work. The seven counterexamples in issue #10 came from a separate Claude Opus 5.5 search session.

## Third-party material
Conjecture statements come from AutoGraphForge (MIT, © 2026 Ján Pastorek): see [THIRD_PARTY_LICENSE](THIRD_PARTY_LICENSE).
