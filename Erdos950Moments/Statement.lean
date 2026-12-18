/-
`Erdos950.f` and the conclusion of `Erdos950Moments.statement` (the statement of
`Erdos950.erdos_950.variants.debruijn_erdos_turan`) below are copied verbatim from
google-deepmind/formal-conjectures, file `FormalConjectures/ErdosProblems/950.lean` at commit
54914c8e4fcb429392af49d784274db329ae9feb (Copyright 2026 The Formal Conjectures Authors, Apache
License 2.0).
-/
module

public import Mathlib

/-!
# The Saffari–Vaughan bound implies the de Bruijn–Erdős–Turán moments (Erdős #950): statement

Let `f n = ∑_{p < n} 1/(n - p)`, where `p` runs over primes. `statement` says that the
Saffari–Vaughan mean-square bound for primes in short intervals (`SaffariVaughan`, a theorem under
the Riemann hypothesis) implies `∑_{n<x} f n ~ x` and `∑_{n<x} (f n)^2 ~ x`. The conclusion is the
statement of formal-conjectures' `Erdos950.erdos_950.variants.debruijn_erdos_turan`. `Erdos950.f`
is not in Mathlib, so it is copied here, and this development imports Mathlib only.

Hypothesis: B. Saffari and R. C. Vaughan, *On the fractional parts of x/n and related sequences.
II*, Ann. Inst. Fourier 27 (1977), Lemma 7, in the form quoted by O. Gorodetsky
(arXiv:2111.00853, Math. Z. 308 (2024)), multiplied by `X`, with Mathlib's `Chebyshev.psi`.

Edge cases: `ψ x = 0` for `x < 1`; `f 0 = f 1 = f 2 = 0` and `f 3 = 1`. The hypothesis quantifies
over real `X, H` with `1 ≤ H ≤ X`, with one constant `C` for all of them.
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

/-- The Saffari–Vaughan bound implies `∑_{n<x} f n ~ x` and `∑_{n<x} (f n)^2 ~ x`. -/
def statement : Prop :=
  SaffariVaughan →
    (fun x : ℕ ↦ ∑ n ∈ Finset.range x, f n) ~[atTop] (fun x : ℕ ↦ (x : ℝ)) ∧
    (fun x : ℕ ↦ ∑ n ∈ Finset.range x, (f n) ^ 2) ~[atTop] (fun x : ℕ ↦ (x : ℝ))

end Erdos950Moments
