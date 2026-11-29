# Reproving known counterexamples: burning number on Eulerian graphs

*Written by AI (Claude Sonnet 5.5) in a session I directed, 29 November 2026. The two constructions were found by a
second Claude instance asked to attack an earlier draft. Reviewed by two further AI systems. Not reviewed by a human.*

## Status: no priority established

**Most of what follows was already public.** An earlier draft of this page said no earlier report had been found. A
later AI review found one.

| Line | Earlier public refutation |
|---|---|
| 789, 1952 | [vjdad4m/maths](https://github.com/vjdad4m/maths), folder `autographforge-shared-hub` (rows 747 and 1889), with Lean proofs and a 23-vertex graph |
| 945 | Same repository, folder `autographforge-895` (row 895), with a Lean proof and a 14-vertex graph |
| 944 | The same inequality as 945, rearranged |
| 575 | None found. Shortening the 12-cycle in the shared-hub graph to a 10-cycle refutes it on 21 vertices, so it is a variation, not a separate idea. Reported on 29 November 2026 as [issue #9](https://github.com/JanPastorek/AutoGraphForge/issues/9) |

The repository's statements and graphs were read and the graphs rebuilt here. Its commits are reported by a reviewer as
pushed on 27 November 2026, two days before this work; its own notes date its search to that day.

Other prior work:

- S. Christopher, [*Unbounded Burning Number at Slater Number Two*](https://doi.org/10.6084/m9.figshare.33476293.v1)
  (preprint, 9 September 2026, prepared with substantial ChatGPT assistance): burning number is unbounded on connected
  graphs with Slater number 2.
- A. Niroula, [AutoGraphForge issue #8](https://github.com/JanPastorek/AutoGraphForge/issues/8) (29 November 2026): a
  bipartite two-hub graph violating b ≤ (3/2) st on triangle-free graphs.
- One reviewer reports further public repositories dated 26–28 November containing the same phenomenon, including
  cnuonr/graph-burning-separations, GreenKeewi/graph-counterexamples and
  123dd114514/burning-number-slater-counterexample. These were not checked here.
- The lower bound used below is Lemma 2.11 of Bonato, Janssen and Roshanbin, *How to Burn a Graph* (2016).

What this page offers is a second pair of constructions, with larger graphs than the published ones, and an
independent Lean formalisation. It is kept as the record of an experiment.

## Definitions

Graphs are finite and simple, with n vertices and degrees d1 ≥ d2 ≥ … ≥ dn.

- **Burning number b(G):** each round, fire spreads to all neighbours of burning vertices and one new vertex may be lit.
  b(G) is the fewest rounds that burn everything. Equivalently, it is the least T for which balls of radius
  0, 1, …, T − 1 can be placed to cover all vertices.
- **Slater number sl(G):** the least t with t + d1 + … + dt ≥ n.
- **Sub-total domination number st(G):** the least t with d1 + … + dt ≥ n.

## Known lemma

If a connected graph has a shortest path on p vertices and b ≤ T, then p ≤ T². (A ball of radius r contains at most
2r + 1 vertices of a shortest path, and 1 + 3 + … + (2T − 1) = T².)

## Theorem A (chain of squares)

Let c ≥ 1 and let k ≥ 3c be even. Take hubs u and v with k common neighbours. Starting at u, attach a chain of c
4-cycles, each sharing one vertex with the next: the i-th cycle runs j(i−1), a(i), j(i), b(i), where j(0) = u.

Then the graph is connected, planar, bipartite and Eulerian, sl = st = 2, and b ≥ ⌈√(2c + 3)⌉.

**Proof.** The structural properties follow from the construction; every degree is even because k is even. Here
n = k + 3c + 2. The two largest degrees are k + 2 (at u) and k (at v), and every other degree is at most 4 ≤ k.
Their sum 2k + 2 is at least n because k ≥ 3c. One vertex is not enough for either invariant, since
1 + (k + 2) < n. Hence sl = st = 2. A shortest path from v to j(c) goes to u in 2 steps and then takes 2c more, so it
has 2c + 3 vertices. Apply the lemma. ∎

## Theorem B (chain of triangles)

Let c ≥ 2 and let q ≥ max(5, 2c + 1) be odd. Take the complete graph on q vertices, pick a vertex j(0) in it, and
attach a chain of c triangles j(i−1), a(i), j(i).

Then the graph is connected, claw-free, chordal and Eulerian, sl = st = 2, and b ≥ ⌈√(c + 2)⌉.

**Proof.** The structural properties follow from the construction; q − 1 and q + 1 are even. Here n = q + 2c. The two
largest degrees are q + 1 (at j(0)) and q − 1, with sum 2q ≥ n. One vertex is not enough, since 1 + (q + 1) < n.
Hence sl = st = 2. A shortest path from another clique vertex to j(c) has c + 2 vertices. Apply the lemma. ∎

## Statements refuted

Line numbers refer to `survivors_by_touch.txt` from the source repository (not included; see the README). Each bound allows at most 3 rounds (11/3 for
line 1952), so b = 4 is enough.

| Line | Class | Statement | Computed instance | Instance covered by the proof |
|---|---|---|---|---|
| 575 | K4-free, Eulerian | b ≤ (3/2) st | A: c = 4, k = 12 (26 vertices) | same (b ≥ 4) |
| 789 | Eulerian, triangle-free | b ≤ (3/2) sl | same | same |
| 1952 | Eulerian, triangle-free | b ≤ sl/3 + 3 | same | same |
| 944 | claw-free, Eulerian | b ≤ sl/2 + 2 | B: c = 7, q = 15 (29 vertices) | B: c = 8, q = 17 (33 vertices) |
| 945 | claw-free, Eulerian | 2b − 4 ≤ sl (944 rearranged) | same | same |

## Appendix: the bipartite family checked in Lean

For an integer L ≥ 1, take two hubs with L + 1 common neighbours and hang a path of L new vertices from one hub. Then
sl = st = 2 and b ≥ ⌈√L⌉, since a ball of radius r holds at most 2r + 1 path vertices. This is prior work in substance
(see above). `Burning.lean` formalises it, including connectivity and bipartiteness but not planarity.

## What was checked

- `code/eulerian_check.py` computes sl, st, b and the classes from the definitions: b = 4 for A with c = 4
  and for B with c = 7, 8 and 10, and b = 5 for A with c = 7.
- `Eulerian.lean` (Lean 4.36.0, no Mathlib) proves, for the whole of both families, the Eulerian property, both degree
  invariants and the burning lower bound, plus triangle-free for A and claw-free for B. It proves all five refutations
  using A with c = 4, k = 12 and B with c = 8, q = 17. It compiles without `sorry`, using only Lean's standard axioms.
- Two AI reviewers (Claude Opus 5.5 and OpenAI's GPT 6.1 Sol) checked both proofs,
  compiled the Lean files, rebuilt instances with their own code and compared the definitions with the source's. Both
  found the mathematics correct. Only one found the earlier refutations.
- Not formalised: planarity, chordality (no refuted statement needs either), the equivalence of the two forms of burning
  number, and any formal link to the source software's definitions.
- No person has checked the proofs or the definitions.
