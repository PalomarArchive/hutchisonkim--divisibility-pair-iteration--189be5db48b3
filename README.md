# Nonexistence of positive periodic orbits of a divisibility-counting function

**Kim Hutchison** — independent researcher

## Mathematical results

For a natural number $n$, define $\delta(n)$ to be the number of ordered pairs of natural numbers $(a,b)$ satisfying $1<a<n$, $1<b<n$ and $n\mid ab$. For a starting value $n$, write $x_0=n$ and $x_{k+1}=\delta(x_k)$.

The Lean development proves the following three statements for this map:

1. **Absorption at zero.** $\delta(0)=0$ (`MRS13.delta_zero`).
2. **Absence of positive periodic orbits.** If $n>0$ and $k>0$, then $x_k\ne n$ (`MRS13.no_positive_periodic_orbit`).
3. **Termination or divergence.** For every natural starting value, either $x_k=0$ for some $k$, or for each natural bound $B$ there is an index $N$ such that $x_k\ge B$ for every $k\ge N$ (`MRS13.termination_or_divergence`). Thus an orbit that never reaches zero tends to infinity, not merely along a subsequence.

The second theorem answers Question 2 of the motivating MathOverflow post [1] in the negative. The third theorem gives a further description of the possible long-term behaviour. It does not establish that a divergent starting value exists or determine the least such value (Question 1). The definition at $n=0$ uses the same finite-set construction as at positive arguments.

## Proof structure

The arithmetic part counts the divisible pairs by rows and removes the two coordinate axes. For $n>0$, it derives

$$\delta(n)+(2n-1)=\sum_{d\mid n} d\,\varphi(n/d),$$

where $\varphi$ is Euler's totient function. The identity and the associated multiplicative arithmetic function are developed in `gcd_sum_divisors`, `delta_gcdAF` and `gcdAF_mul` in `Solution.lean`. A quarter-turn symmetry yields the congruence formula $\delta(n)\equiv 1\pmod 4$ when $4\mid n$, and $\delta(n)\equiv 0\pmod 4$ otherwise (`delta_mod_four`). This congruence was already observed in [1]. Growth estimates use prime-power formulas and divisor-based lower bounds.

For an orbit avoiding zero, `odd_stage` finds an odd term among its first three terms. At an odd term, `odd_step` proves strict growth after two iterations, preservation of oddness after those two steps, and a lower bound for the intervening term. `odd_subsequence` and `termination_or_divergence` use these estimates to obtain the full tail divergence statement. Finally, `no_positive_cycle_of_escape` excludes a finite positive cycle when every positive value eventually reaches zero or exceeds itself. All of these arguments are included in the repository; they do not require access to an unpublished proof or auxiliary project.

## Sources and relation to prior work

[1] Z. A. K., [*Iteration of a primeness-measuring function*](https://mathoverflow.net/questions/357963/iteration-of-a-primeness-measuring-function), MathOverflow, question 357963, posted 19 April 2020, edited 20 April 2020. This is the source of the problem and its earlier congruence and decreasing-value observations. The original post also identifies the counting sequence as [OEIS A268631](https://oeis.org/A268631).

[2] [*Iteration of a primeness-measuring function*](https://lefttosolve.com/p/mo-357963), Left to Solve, related Lean statement `OMA.S_mo_357963.main` (accessed 13 December 2026). Its listed target consists of example values and a bounded congruence check up to 60. Those assertions are not the periodic-orbit or divergence theorems proved here. The listed statement is not used as a proof dependency.

To the author's knowledge, this is the first public presentation of the stated result. The problem, earlier observations and classical arithmetic identities are distinguished from the proof development included here; no claim of worldwide priority is made.

## Formalization and verification

`Challenge.lean` contains the four definitions and three theorem statements; its deliberate theorem placeholders are part of the Challenge interface. `Solution.lean` contains the definitions and proofs. `comparator.json` specifies the three theorems and the four definitions `MRS13.pairs`, `MRS13.delta`, `MRS13.orbit` and `MRS13.NoPositiveCycle` for comparison. These qualified names are the identifiers used in the Lean files.

The project uses [Lean 4.35.0-rc2](https://github.com/leanprover/lean4/releases/tag/v4.35.0-rc2) and [Mathlib at revision `065356127b1dc0016f66b7283ce0ce2c4055aa55`](https://github.com/leanprover-community/mathlib4/tree/065356127b1dc0016f66b7283ce0ce2c4055aa55). `lean-toolchain`, `lakefile.toml` and `lake-manifest.json` specify the build environment and exact dependency revisions. The included GitHub Actions workflow invokes Palomar's full mechanical preflight at a fixed verifier revision.

The declarations and proof terms in the Solution were compiled locally with the pinned Lean toolchain; a transitive axiom audit covered all 65 named declarations. No axioms outside `propext`, `Quot.sound` and `Classical.choice` were found, and no admitted proofs were found in the Solution. Documentation was revised after that run without changing declarations or proof terms. The exact publication revision awaits the official mechanical checks, including Comparator and independent kernel verification. No independent human review or registry acceptance is claimed.

## Authorship and production

Kim Hutchison selected the research problem and scope, directed the mathematical development and formalization, and supervised qualification. ChatGPT (GPT-6.2) was used to develop mathematical arguments, generate and revise Lean proof code, examine statements and proofs, and prepare verification and documentation. Lean and Mathlib supply the formal language, libraries and proof-checking infrastructure.

## Licence

The repository is licensed under [Apache License 2.0](LICENSE). See [NOTICE](NOTICE) for source and software acknowledgments. The licence does not change the terms applicable to the cited sources or upstream dependencies.
