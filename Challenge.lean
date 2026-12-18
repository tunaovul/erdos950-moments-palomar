/-
`Erdos950.f` and the conclusion of the theorem below are copied verbatim from
google-deepmind/formal-conjectures, file `FormalConjectures/ErdosProblems/950.lean` at commit
54914c8e4fcb429392af49d784274db329ae9feb (Copyright 2026 The Formal Conjectures Authors, Apache
License 2.0), unchanged on `main` on 2026-12-18.
-/
module

public import Mathlib

/-!
# The de Bruijn–Erdős–Turán moments from the Saffari–Vaughan bound (Erdős Problem #950): statement

For `n ≥ 0` let `f n = ∑_{p < n} 1/(n - p)`, where `p` runs over primes. De Bruijn, Erdős and
Turán stated, without proof, that `∑_{n<x} f n ~ x` and `∑_{n<x} (f n)^2 ~ x`. The theorem here
derives both from the Saffari–Vaughan mean-square bound for primes in short intervals:

* `Erdos950Moments.debruijn_erdos_turan_of_saffariVaughan`: if `SaffariVaughan` holds, then
  `∑_{n<x} f n ~ x` and `∑_{n<x} (f n)^2 ~ x`.

**This is a conditional theorem.** `SaffariVaughan` is an explicit hypothesis, not proved here. It
is a theorem under the Riemann hypothesis (Saffari and Vaughan, 1977). That deduction is not
formalized here.

## Conventions

* The conclusion is the statement of formal-conjectures'
  `Erdos950.erdos_950.variants.debruijn_erdos_turan`, verbatim. `Erdos950.f` is
  formal-conjectures' definition. It is not in Mathlib, so it is restated here in the same source
  form. `Prime` is Mathlib's `_root_.Prime` on `ℕ`, and `n - p` is a subtraction of real numbers.
* `Erdos950Moments.SaffariVaughan` is Lemma 7 of B. Saffari and R. C. Vaughan, *On the fractional
  parts of x/n and related sequences. II*, Ann. Inst. Fourier 27 (1977), 1–30, in the form quoted
  by O. Gorodetsky (arXiv:2111.00853, Math. Z. 308 (2024)):
  `(1/X) ∫_0^X (∑_{x<n≤x+H} Λ(n) - H)^2 dx ≪ H (1 + log(X/H))^2` for `1 ≤ H ≤ X`, multiplied by
  `X`. Here `∑_{x<n≤x+H} Λ(n) = ψ(x+H) - ψ(x)`, with Mathlib's `Chebyshev.psi`, and the integral
  is Mathlib's interval integral. The constant `C` is the same for all real `X, H`.
* `~[atTop]` is Mathlib's `Asymptotics.IsEquivalent` along `atTop` in `ℕ`. Small values:
  `f 0 = f 1 = f 2 = 0`, `f 3 = 1`, and `ψ x = 0` for `x < 1`.
* The first asymptotic also follows from the prime number theorem, without any hypothesis. It is
  part of the statement because it is part of formal-conjectures' conjunction.
* The type of the theorem is the proposition `Erdos950Moments.statement` in
  `Erdos950Moments/Statement.lean`, which the proof development proves.
-/

@[expose] public section

open Filter
open scoped Asymptotics Nat.Prime

namespace Erdos950

/--
Let $f(n) = \sum_{p<n}\frac{1}{n-p}$.
-/
noncomputable def f (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range n).filter Prime, (1 : ℝ) / (n - p : ℝ)

end Erdos950

namespace Erdos950Moments

open _root_.Erdos950
open scoped Chebyshev

/-- The Saffari–Vaughan mean-square bound for primes in short intervals: there is a constant `C`
with `∫_0^X (ψ(x + H) - ψ(x) - H)^2 dx ≤ C H X (1 + log(X/H))^2` for all real `1 ≤ H ≤ X`, where
`ψ` is Chebyshev's function. It is a theorem under the Riemann hypothesis. -/
def SaffariVaughan : Prop :=
  ∃ C : ℝ, ∀ X H : ℝ, 1 ≤ H → H ≤ X →
    ∫ x in (0 : ℝ)..X, (ψ (x + H) - ψ x - H) ^ 2 ≤ C * H * X * (1 + Real.log (X / H)) ^ 2

/-- If the Saffari–Vaughan mean-square bound holds, then `∑_{n<x} f n ~ x` and
`∑_{n<x} (f n)^2 ~ x`, where `f n = ∑_{p<n} 1/(n-p)`. -/
theorem debruijn_erdos_turan_of_saffariVaughan (hSV : SaffariVaughan) :
    (fun x : ℕ ↦ ∑ n ∈ Finset.range x, f n) ~[atTop] (fun x : ℕ ↦ (x : ℝ)) ∧
    (fun x : ℕ ↦ ∑ n ∈ Finset.range x, (f n) ^ 2) ~[atTop] (fun x : ℕ ↦ (x : ℝ)) := by
  sorry

end Erdos950Moments
