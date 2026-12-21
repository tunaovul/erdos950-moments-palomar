# The de Bruijn–Erdős–Turán moments from the Saffari–Vaughan bound (Erdős #950) in Lean 4: Palomar entry

A [Palomar](https://palomar-registry.org/) submission of a complete Lean 4 / Mathlib proof of a
conditional theorem. Let

$$f(n) = \sum_{p < n} \frac{1}{n - p},$$

where $p$ runs over primes. If the Saffari–Vaughan mean-square bound for primes in short intervals
holds, then

$$\sum_{n < x} f(n) \sim x \qquad\text{and}\qquad \sum_{n < x} f(n)^2 \sim x.$$

De Bruijn, Erdős and Turán stated the two asymptotics without proof (reported by Erdős, 1977). They
are formal-conjectures' `Erdos950.erdos_950.variants.debruijn_erdos_turan`.

**What is assumed.** The Saffari–Vaughan bound is an explicit hypothesis of the theorem. It is a
theorem under the Riemann hypothesis (RH), but that step is not formalized here. So this entry
proves an implication. It does not prove the two asymptotics themselves, and it does not settle the
formal-conjectures statement. [Erdős problem #950](https://www.erdosproblems.com/950) itself
($`\liminf f = 1`$, $`\limsup f = \infty`$, $`f(n) = o(\log\log n)`$) is open and is not addressed.

Submissions go through the form at https://submit.palomar-registry.org/.

## The statement

`Challenge.lean` imports Mathlib only:

```lean
open Filter
open scoped Asymptotics Nat.Prime

namespace Erdos950

noncomputable def f (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range n).filter Prime, (1 : ℝ) / (n - p : ℝ)

end Erdos950

namespace Erdos950Moments

open _root_.Erdos950
open scoped Chebyshev

def SaffariVaughan : Prop :=
  ∃ C : ℝ, ∀ X H : ℝ, 1 ≤ H → H ≤ X →
    ∫ x in (0 : ℝ)..X, (ψ (x + H) - ψ x - H) ^ 2 ≤ C * H * X * (1 + Real.log (X / H)) ^ 2

theorem debruijn_erdos_turan_of_saffariVaughan (hSV : SaffariVaughan) :
    (fun x : ℕ ↦ ∑ n ∈ Finset.range x, f n) ~[atTop] (fun x : ℕ ↦ (x : ℝ)) ∧
    (fun x : ℕ ↦ ∑ n ∈ Finset.range x, (f n) ^ 2) ~[atTop] (fun x : ℕ ↦ (x : ℝ))

end Erdos950Moments
```

- `Erdos950.f` and the conclusion are copied verbatim from google-deepmind/formal-conjectures,
  `FormalConjectures/ErdosProblems/950.lean` at commit
  [`54914c8e`](https://github.com/google-deepmind/formal-conjectures/blob/54914c8e4fcb429392af49d784274db329ae9feb/FormalConjectures/ErdosProblems/950.lean).
  The file is the same on `main` (checked 2026-12-18). The hypothesis and the theorem's name are
  ours. The definitions have no proof fields, so the copies in `Challenge.lean` and in
  `Erdos950Moments/Statement.lean` elaborate to the same terms.
- `SaffariVaughan` is Lemma 7 of Saffari and Vaughan (1977) in the form quoted by O. Gorodetsky
  ([arXiv:2111.00853](https://arxiv.org/abs/2111.00853)), which under RH gives
  $\frac1X \int_0^X \bigl(\sum_{x < n \le x + H} \Lambda(n) - H\bigr)^2 dx \ll H (1 + \log(X/H))^2$
  for $1 \le H \le X$. Here it is multiplied by $X$. `ψ` is Mathlib's `Chebyshev.psi`, and the
  constant `C` is the same for all real `X` and `H`. We took the statement from Gorodetsky's paper
  and have not checked it against the 1977 original.
- `~[atTop]` is Mathlib's `Asymptotics.IsEquivalent`. `f 0 = f 1 = f 2 = 0` and `f 3 = 1`, and in
  `n - p` the subtraction is of real numbers.
- The first asymptotic also follows from the prime number theorem, with no hypothesis. It is
  included because formal-conjectures states the two together.

## Why it is of interest

Terence Tao remarked on the
[erdosproblems.com forum](https://www.erdosproblems.com/forum/thread/950) that the second
asymptotic seems to require the prime number theorem in almost all short intervals, which is
available under RH or the density hypothesis. Issue
[#9191](https://github.com/google-deepmind/formal-conjectures/issues/9191) of formal-conjectures
reports a gap in the proof that the formal-conjectures file cites, and the review of pull request
[#9374](https://github.com/google-deepmind/formal-conjectures/pull/9374) asked for the deduction of
the second asymptotic from RH, including the short gaps. This entry is the part of that deduction
that starts from the mean-square bound. As far as we know it is the first Lean proof of it: a search
on 2026-12-18 of formal-conjectures, Left to Solve, and GitHub code and repositories found none.

The mathematics is a standard use of a known mean-square bound. It is written out, with explicit
error terms under RH, in the note
[erdos950-second-moment-rh](https://github.com/tunaovul/erdos950-second-moment-rh), which has not
been checked by a human expert.

## Layout

- `Challenge.lean`: the two definitions and the theorem above, with `sorry`.
- `Solution.lean`: the same theorem, proved by `Erdos950Moments.proof hSV`.
- `Erdos950Moments/Statement.lean`: the definitions and `Erdos950Moments.statement`, whose body is
  the type of the theorem.
- `Erdos950Moments/Basic.lean`, `ShortIntervals.lean`, `Window.lean`, `Block.lean`,
  `Moments.lean`, `Proof.lean`: the proof (about 1,000 lines).
- `comparator.json`, `formalization.yaml`: Palomar metadata.

## The proof

Fix $\varepsilon > 0$ and a dyadic block $N < n \le 2N$. Let $P_n(k)$ be the number of primes in
$[n - k, n - 1]$ and $\Theta_n(k)$ the sum of $\log p$ over them.

1. `ShortIntervals.lean`. For integer $k$ the function $\psi(x + k) - \psi(x) - k$ is constant on
   each $(m, m + 1)$, so the integral in the hypothesis is a sum over integers. This bounds the
   mean square over the block of $\sum_{i < k} \Lambda(n - 1 - i) - k$.
2. `Window.lean`. Removing the prime powers, with Mathlib's bound for $\psi - \theta$, gives
   $\sum_{N < n \le 2N} (\Theta_n(k) - k)^2 \ll k N \log^2 N$ for $1 \le k \le N$ (`sum_Th_sq_le`).
3. `Block.lean`. Summation by parts writes $f(n) - 1$ as a sum over $k$ of
   $(P_n(k) - k/\log N)/(k(k + 1))$, up to $O(1/\log N)$ (`pointwise`). Windows with $k \ge K$ are
   controlled by step 2 and Cauchy–Schwarz, and contribute $O(N/K)$ to the sum of squares. Windows
   with $k < K$ need only $P_n(k) \le k$ and Chebyshev's bound $\pi(2N) \ll N/\log N$. Taking $K$
   large in terms of $\varepsilon$ gives $\sum_{N < n \le 2N} (f(n) - 1)^2 \le \varepsilon N$ for
   large $N$ (`block`).
4. `Moments.lean`. Adding up the blocks gives $\sum_{n < x} (f(n) - 1)^2 = o(x)$. Cauchy–Schwarz
   then gives the first asymptotic, and $f^2 = (f - 1)^2 + 2(f - 1) + 1$ gives the second. The prime
   number theorem is not used.

This repository is a port of
[erdos950-moments-lean](https://github.com/tunaovul/erdos950-moments-lean) (Lean v4.33.1, depending
on formal-conjectures) to Lean v4.35.0, Mathlib `v4.35.0` and the module system. The changes are:

- Module headers: every file starts with `module`, uses `public import`, and opens
  `@[expose] public section`.
- `import FormalConjectures.ErdosProblems.«950»` is replaced by an import of
  `Erdos950Moments/Statement.lean`, which imports Mathlib and contains the copy of `Erdos950.f`.

The text of the proof is otherwise unchanged.

## Checking

```text
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh     # Linux with bubblewrap, as in Palomar's CI
```

`lake comparator` accepts the solution with Lean's kernel and the bundled nanoda and con-ron
kernels, and the theorem uses exactly `propext`, `Classical.choice` and `Quot.sound`.

## Provenance and AI use

The Lean proof was written by Claude (Anthropic) from a one-page plan of the argument in the note;
the human maintainer chose the target and approved the statement, which was locked before any
proving. See `formalization.yaml` for details.

## References

- P. Erdős, *Problems and results on combinatorial number theory. III*, Number Theory Day (Proc.
  Conf., Rockefeller Univ., New York, 1976), Lecture Notes in Math. 626 (1977), 43–72.
- B. Saffari and R. C. Vaughan, On the fractional parts of $x/n$ and related sequences. II, Ann.
  Inst. Fourier 27 (1977), 1–30.
- O. Gorodetsky, *The variance of integers without small prime factors in short intervals*,
  [arXiv:2111.00853](https://arxiv.org/abs/2111.00853), Math. Z. 308 (2024), Paper No. 59.
- [Erdős problem #950](https://www.erdosproblems.com/950)

## Licence

Apache-2.0 (`LICENSE`). `Erdos950.f` and the conclusion of the theorem are copied from
google-deepmind/formal-conjectures (Apache-2.0, copyright The Formal Conjectures Authors).
