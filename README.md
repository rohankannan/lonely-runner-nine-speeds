# A one-ninth bound for nine speeds

**Rohan Kannan** · Independent research · [Read the preprint](paper/nine-speeds.pdf) · [LaTeX source](paper/nine-speeds.tex) · [Lean theorem](formal/Nine.lean#L12)

Let $v_1,\ldots,v_9$ be distinct positive integers. Suppose no speed is the sum of two **distinct** other speeds. There is a time $0<t<1$ at which every runner is at least one ninth of a lap from the common start.

$$
\min_{1\le i\le 9}\operatorname{dist}(t v_i,\mathbb Z)\ \ge\ \frac19.
$$

The result allows pairs $x,2x$, includes equality at the boundary, and places no upper bound on the speeds. It addresses the nine-speed case of the additive restriction in [Yi, Gill, Kim and Bu, Conjecture 1.20](https://arxiv.org/pdf/2610.40694v3#page=14). The general lonely runner conjecture remains open.

## Two Left to Solve steps

The [Left to Solve reductions](https://lefttosolve.com/p/LonelyRunnerConjecture.lonely_runner_conjecture#reductions) include two questions about **eight** moving speeds. Both ask for a rational time giving one-ninth clearance. The [shared theorem](formal/Nine/Applications/LeftToSolve.lean#L19) works for every strictly increasing list of eight positive integer speeds. It uses the [eight-speed bound](formal/Nine/Proof/Eight.lean#L64) and [the explicit time for a scaled consecutive list](formal/Nine/Helpers/Basic.lean#L38).

| Left to Solve step | Locally checked theorem |
| --- | --- |
| [R1.H4.R1.H2.R1.H1](https://lefttosolve.com/p/LonelyRunnerConjecture.lonely_runner_conjecture.R1.H4.R1.H2.R1.H1) | [`reduction_one`](formal/Nine/Applications/LeftToSolve.lean#L47) |
| [R2.H1.R1.H3.R1.H2](https://lefttosolve.com/p/LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H3.R1.H2) | [`reduction_two`](formal/Nine/Applications/LeftToSolve.lean#L61) |

Each corollary retains the full statement of its step. The extra hypotheses about divisibility and the size of the speeds are unnecessary for the proof. The [axiom report](audit/left-to-solve.txt) covers both corollaries and their common theorem. See [source credits](THIRD_PARTY.md).

**Submitted on 22 December 2026.** [Left to Solve pull request #336783](https://github.com/lefttosolve2/open-math-agents/pull/336783) contains two standalone Lean files under Apache 2.0. Each proves the one-ninth bound directly and passed the unmodified Left to Solve checker locally with Lean 4.33.1. The [local verification record](audit/left-to-solve-standalone.json) links the exact source files and gives their hashes, checker version, and axiom reports. See the pull request for the upstream verdict.

## A concrete example

For $5,9,10,20,24,26,27,38,41$ the first feasible time is $5/171$. At that instant the runner of speed $38$ is exactly $1/9$ of a lap from the start. Check every distance with Python 3.9 or later.

```sh
python3 -B tools/witness.py 5 9 10 20 24 26 27 38 41
```

Add `--lean` to emit a [Lean proof for this input](examples/Example.lean). The universal [earliest-time theorem](formal/Nine.lean#L33) proves that the rational solver gives the least feasible nonnegative time for every admissible input.

## Verification

### Compare this checkout with the original proof archive

```sh
./check --records
shasum -a 256 -c SHA256SUMS
```

The first command checks the [claim](audit/claim.json), [packed proof](audit/result.json), [local receipt](audit/receipt.json), [matching clean replay](audit/replay.json) and [axiom report](audit/axioms.txt). It compares the **152 modules** imported by the nine-speed proof, including its entry point, byte for byte with the archive in the receipt. The canonical source SHA-256 is `ae9b65cf4a430133e151148662a642b93f7cbb395162b3968c5942d441299bb2`.

The original receipt covers the nine-speed proof. The two Left to Solve corollaries were checked separately and have their own command below. These file comparisons establish which sources were checked. To verify the mathematics on your machine, run Lean.

### Run Lean

Install [Elan](https://github.com/leanprover/elan), Git and Python 3.9 or later. The project pins [Lean 4.34.1](formal/lean-toolchain) and [Mathlib](formal/lake-manifest.json) at `d13f23b723b8a846827a245b89c10fc7d3f11612`. Start at the repository root.

```sh
(cd formal && lake exe cache get)
```

Choose the proof you want to check. The first build can take hours. Reduce `--workers` if memory is limited.

```sh
# Both Left to Solve steps, including the eight-speed proof
./check --left-to-solve --workers 3

# The full nine-speed proof in a fresh directory without project build objects
./check --fresh --workers 3
```

For an incremental nine-speed build, run `./check --workers 3`. After this build, `./check --audit` checks the [independent restatement](formal/Audit.lean) and prints the transitive axioms. The only axioms reported are `propext`, `Classical.choice` and `Quot.sound`. The finite computations in the proof are checked by the Lean kernel.

### Supporting calculations

[Appendix A](paper/nine-speeds.pdf) gives the moduli for the proof. Recompute the [integer bounds](audit/bounds.json) and test the example solver with the Python standard library.

```sh
python3 -B tools/check_bounds.py
python3 -B -m unittest discover -s tests
```

The separate [C++ census](sieve/census.py) in Appendix B checks 206 cases. Reproduce it with `python3 -B sieve/census.py 3` using a C++20 compiler. The Lean proof is independent of those results. The optional [source regeneration check](tools/regenerate.py) compares 66 generated Lean files with their checked-in versions.

## Authorship and assistance

Rohan Kannan conducted this project independently. OpenAI Codex assisted extensively with the mathematical argument, search programs, Lean proofs and preparation of the manuscript.
