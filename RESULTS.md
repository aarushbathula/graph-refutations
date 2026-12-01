# Screening AutoGraphForge's surviving conjectures (29 November 2026)

Code and results are in `code/`; file names below refer to that folder unless noted. The conjecture file is not
included: see the README.

Input: `survivors_by_touch.txt` from github.com/JanPastorek/AutoGraphForge (third-party file, SHA-256
`daf669ebebf5732e86da093036059ed619424174ec291cc68329dce58a38a958`; a reviewer reports an MIT licence, check it before
republishing).
Code and this summary were produced with AI assistance (Claude Sonnet 5.5).

**No priority is established for any refutation here.** Many are probably already public.

## Headline
- 6,522 statements parsed; 6,423 testable on connected graphs (the other 99 conclude "connected").
- **1,081 refuted (16.8%)**, all re-checked by a separately written implementation (`verify.py`).
  Merging rearrangements of the same statement, including reversed equalities: 935 of 5,592 (16.7%).
  680 are class-conclusion statements, 401 inequalities; 112 depend on graphcalc's rainbow domination.
- Smallest witnesses after greedy shrinking: 10 to 19 vertices. Ten graphs account for about 350 of the refutations.
- One more, by hand: eulerian regular => annihilation = matching fails on a 22-vertex graph (`matching_22.py`),
  beyond the screen's 19-vertex limit. The same graph is in issue #8, and a reviewer
  reports it public on 27 November (vjdad4m/maths, row 595).

## By stage (sequential: later stages only get credit for what earlier ones left)
| Stage | Graphs | New refutations | Seconds |
|---|---|---|---|
| Calibration, all connected n <= 7 | 995 | 0 | 3 |
| Random, n = 8..16 | 58,262 | 565 | 732 |
| Hand-picked families, n <= 19 | 1,298 | 363 | 9 |
| Mutation of near-misses, 16 rounds | about 175,000 | 153 | 592 |

Run on their own: random 565, families 679 (316 in common).
Stage seconds total about 22 minutes, but the whole run took about 43: choosing and mutating graphs is not timed.

## Caveats
- Families vs random is not a clean comparison: families go up to 19 vertices (random up to 16), they were written
  after seeing some other people's reported witnesses (for example diamond necklaces), and design time is not counted.
- Seconds are wall-clock on one 8-core laptop, with other load and lowered priority part of the time.
- Novelty unknown. The repository's issues were only partly readable; several refutations are likely already reported.
- Definitions follow graphcalc's documentation. Its rainbow domination differs in form from the textbook definition,
  so check those statements separately.
- Only connected graphs were searched. A surviving statement is not thereby true.

## Prior work and corrections after review
- No comparison of the 1,081 with other people's published refutations has been made.
- Unboundedness of burning number at Slater number 2: S. Christopher, figshare 33476293 (9 September 2026).
- github.com/vjdad4m/maths already refutes data lines 789, 1952 and 945 (944 is 945 rearranged), with Lean proofs and
  smaller witnesses (23 and 14 vertices). A reviewer reports these pushed on 27 November 2026.
- Line 575: no earlier report found, but the same repository's shared-hub graph with a 10-cycle instead of a 12-cycle
  refutes it (21 vertices). Treat it as a variation. Reported 29 November 2026: https://github.com/JanPastorek/AutoGraphForge/issues/9
  (graph6 `ThCGGC@_K?O?_?_?O?C??_?A??C??C????N~`; identified by the Claude Opus 5.5 review).
- AutoGraphForge issue #8 (29 November 2026) reports the triangle-free b <= (3/2) sub_total refutation, the 22-vertex
  matching graph and several of the screen's other refutations.
- The 112 rainbow-dependent entries use graphcalc's single-colour version. At least one (a 10-vertex 4-regular graph,
  graph6 IvdBPGFBW) is not a refutation under the textbook definition. 969 entries involve no rainbow invariant.
- `verify_hits.py` shares the statement parser and evaluator with the screen; only graph calculations are independent.
  Reviewers checked samples with their own code (30 of 30; 58 of 58 checkable out of 150) and found no failures.
- `PROOF.md` and the Eulerian entries are not part of `refutations.csv`.

## Reported counterexamples (29 November 2026)
No earlier public report was found in limited searches. None is confirmed by the source repository's author.

| Issue | IDs (data lines) | Source |
|---|---|---|
| [#9](https://github.com/JanPastorek/AutoGraphForge/issues/9) | f660e92a (575) | identified by the Claude Opus 5.5 review |
| [#10](https://github.com/JanPastorek/AutoGraphForge/issues/10) | 3e2a11f8 (287), ee828d76 (360), ca1db8c6 (436), 656e5283 (1005), 522a38ec (491), 6caea784 (599), 94b0d5a1 (733) | Claude Opus 5.5 search session |

`../Families.lean` (Claude Opus 5.5) proves all seven refutations in #10. It replaces "planar" with outerplanarity
(the implication is not proved), uses the covering form of burning, and proves 94b0d5a1 with a 37-vertex graph rather
than the posted 10-vertex one.
`check_issues.py` checks the posted graphs from the definitions. For ca1db8c6 it checks the forcing set; the lower bound
rests on the argument written in the issue. These entries are separate from the screen counts above.

## A stricter check (29 November 2026)
A separate OpenAI GPT 6.1 Sol (Codex) session audited other candidates from the screen under a stricter rule: reject a
result if its graph, or an immediate variation, is already published, even for another purpose. Its final figures:
25 shortlisted, 24 refutations confirmed, 23 excluded as public or immediate consequences, 1 set aside because that
prior-work check was incomplete, 1 not verified, **0 admitted**.

What this means for issues #9 and #10:
- It treats line 575 (#9) as an immediate variation of a published graph.
- It shortlisted 94b0d5a1 (line 733) at 20:51 UTC, before #10 was posted (21:05:51 UTC), and verified it. At 21:19 UTC
  it excluded the statement solely because #10 reports it with the same graph. #10 is our own post, so this is not
  evidence of an earlier report by anyone else. The graph came from the screen described above. It had passed
  that session's earlier source and literature checks, but left the pool before the construction-specific check on
  published graphs (21:28 to 21:34 UTC) and was not put through it.
- It recorded the other six statements in #10 as reported by that issue and did not audit them under this rule.
- After that audit closed, a follow-up Codex check in the same folder (21:39 to 21:42 UTC) confirmed by separately
  written code and argument that all seven refutations in #10 are mathematically correct. It did not assess novelty.
- So none of the eight has independent support under this stricter rule. "No earlier report found" refers to public
  refutations of the statements in a limited search. It is not a claim that the graphs or ideas are new; some are
  likely standard constructions.

## Reproduce
Follow the setup in the README, then run from inside `code/`. Note that `screen.py` overwrites `results.json`.

    clang++ -O3 -march=native -std=c++17 -o inv inv.cpp
    python3 test_inv.py
    python3 screen.py data/survivors_by_touch.txt 100000 16
    python3 shrink.py data/survivors_by_touch.txt
    python3 verify_hits.py data/survivors_by_touch.txt
    python3 report.py data/survivors_by_touch.txt
    python3 eulerian_check.py
    python3 check_issues.py
    lean ../Eulerian.lean
    lean ../Burning.lean
    lean ../Families.lean
