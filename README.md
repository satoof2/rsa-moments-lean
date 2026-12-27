# RsaMoments

Lean 4 proofs accompanying Ayu Tukimiya, *Certified Approximation of Random Sequential Adsorption via Discrete Moment Problems*.

[Read the paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Audited Lean revision](https://github.com/satoof2/rsa-moments-lean/tree/8cc0b6a19224fcc0488ee9615c4ed0cb1ac9ba6f)

To rebuild the paper with Tectonic, run `cd paper && tectonic main.tex`.

The model assigns independent uniform arrival times to vertices. A vertex is accepted if no earlier accepted neighbor blocks it. We study the probability that the root is accepted. The library connects finite regions to this clock model and uses discrete moment bounds to enclose the probability.

## What the proofs establish

**Two lattice lower bounds require no external count tables.** [Main](RsaMoments/Main.lean) proves `square_clock_lower` and `honeycomb_clock_lower` under the independent uniform clock assumptions.

| Lattice | Lower bound | Comparison |
| --- | ---: | ---: |
| Square | 17132383 / 47713050 | > 1/3 |
| Honeycomb | 57677 / 152880 | > 3/8 |

[CheckedCounts](RsaMoments/CheckedCounts.lean) and the [certificate modules](RsaMoments/CheckedData) verify the first ten history counts on each lattice. All certificate terms are included. Reproduction requires no external enumeration program.

**The higher-precision intervals are conditional.** The three Section 8 proofs take a probability law, the specified factorial moments of J = K − 1 and lower bounds on individual masses of K. They prove bounds on E[1/K] and check outward rounding to 18 decimal places. Applying them to the lattices requires independent justification of the higher counts and terminal-event bounds. See the [inputs](RsaMoments/V2Data.lean) and [interval proofs](RsaMoments/V2Bounds.lean).

| Lattice | Moments | Lower endpoint | Upper endpoint | Declaration in `V2Bounds` |
| --- | ---: | ---: | ---: | --- |
| Square | 22 | 0.364121811276401252 | 0.364148474771821777 | `square22_rounded` |
| Honeycomb | 25 | 0.379139370695043424 | 0.379139484661390858 | `honey25_rounded` |
| Honeycomb | 26 | 0.379139426567828750 | 0.379139484661390858 | `honey26_rounded` |

## Guide to the paper

Names below omit the common `RsaMoments` prefix.

| Result | Entry point | Scope |
| --- | --- | --- |
| Graph representation | [GraphLaw](RsaMoments/GraphLaw.lean) · `graph_law_clock` | Links clock probabilities to a law with factorial moments. |
| Theorem 4 | [RateLower](RsaMoments/RateLower.lean) · `optimal_rate` | Two bounds and the root limit for laws satisfying all factorial caps. The lower bound need not be realized by graphs. |
| Theorem 5 | [GeneralFullBits](RsaMoments/GeneralFullBits.lean) · `theorem5_full_bits`, with the access contract [OracleAccess](RsaMoments/OracleAccess.lean) · `NameLocalOracle` | For d ≥ 3 and an oracle with constants C and degree shared by the graph family, the procedure `fullAlgorithm` returns an unreduced center and a nonnegative radius. For every b ≥ 1 the interval contains the root limit and has width at most ε = 2^(−b). Its total charge is at most (1/ε)^p K (log(1/ε) + 1)^k with p = log(growth d) / log(1/q d). K and k are fixed before the graph and b. |
| Theorem 6 | [PlaneFullBits](RsaMoments/PlaneFullBits.lean) · `theorem6_full_square`, `theorem6_full_honeycomb`, with endpoints from [PlaneEndpoints](RsaMoments/PlaneEndpoints.lean) | Under independent uniform clocks on [0, 1], the procedure `solve` returns unreduced signed endpoints. For every b the interval contains the probability that the origin is accepted and has width at most ε = 2^(−b). For every η > 0 the total charge of the same procedure is at most (1/ε)^(2+η) for all sufficiently large b. |
| Section 8 | [Sharpness](RsaMoments/Sharpness.lean) | Sharp endpoints and attainment for the three finite sets of constraints. |
| Section 9 | [Obstruction](RsaMoments/Obstruction.lean) | Limits on estimation over relaxed classes of laws. The witness laws need not arise on lattices. |

The algorithm proofs bound charges defined in Lean in a bit-operation model. Comparison, addition, subtraction, reading and writing of integers are charged as scans over their width, and multiplication as schoolbook multiplication. No rational reduction or GCD is executed. The model excludes the overhead of computing charges, checking proofs and interpreting the output as rational numbers.

- **Theorem 5.** `NameLocalOracle` assumes a root name and a neighbor enumeration on binary names. Names are injective, enumeration returns the names of the neighbors, and its charge is at least the total number of name bits plus one delimiter per name and a final terminator. At distance at most m from the root, name length and enumeration charge are at most C(m+1)^degree. The enumeration is an external primitive. `fullCharge` adds the root read, layer scans, splits, merges and copies, table lookups, loop control, the stopping search and the output of center and radius to the arithmetic charges of `generalAlgorithm`.
- **Theorem 6.** `solve` tests adjacency by coordinate differences and parity. It charges the lattice scan, rank encoding and decoding, table updates, the radius search, factorials and powers, and the construction and output of the unreduced endpoints. `solve_interval` shows that the endpoints equal the interval of `planeIntervalCost`.

The earlier results in `GeneralAlgorithm` and `PlaneBits` use narrower cost models. The model does not cover machine implementations of the primitives or Lean run time. The library also leaves open the general optimization termination proof, the lattice derivation of face bounds, the analytic radius estimates and the chain appendix.

## Reproduce the checks

Use Linux or macOS with Git, [elan](https://github.com/leanprover/elan) on PATH and Python 3.11 or newer. Lean and mathlib are pinned to v4.36.0. Run these commands from the repository root. The first build fetches dependencies and the mathlib cache.

```sh
scripts/leanq check RsaMoments.RateLower
scripts/leanq check RsaMoments.OracleAccess RsaMoments.GeneralFullBits
scripts/leanq check RsaMoments.PlaneEndpoints RsaMoments.PlaneFullBits
scripts/leanq check RsaMoments.V2Bounds
scripts/leanq status
```

Each check builds the named modules and their dependencies. To reproduce the complete verification in a fresh checkout, run once:

```sh
scripts/leanq final
```

This builds all modules listed in [RsaMoments.lean](RsaMoments.lean), runs one [axiom audit](scripts/Audit.lean) allowing only `propext`, `Classical.choice` and `Quot.sound`, then [replays](scripts/Replay.lean) each module through the kernel. Look for `Final passed` and exit status 0. The coefficient certificates make this substantially slower than a targeted check.

The wrapper shares two compiler slots by default through `LEANQ_HOME` (default `~/.cache/leanq`). A final run needs exclusive access to the checkout and the shared audit lock. Exit 75 means a conflicting job is active. No retry is queued. Use `scripts/leanq status` before scheduling another run.
