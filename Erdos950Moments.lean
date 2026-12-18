module

public import Erdos950Moments.Statement
public import Erdos950Moments.Basic
public import Erdos950Moments.ShortIntervals
public import Erdos950Moments.Window
public import Erdos950Moments.Block
public import Erdos950Moments.Moments
public import Erdos950Moments.Proof

/-!
# The de Bruijn–Erdős–Turán moments from the Saffari–Vaughan bound (Erdős #950)

`Erdos950Moments.statement`: the Saffari–Vaughan mean-square bound for primes in short intervals
(a theorem under the Riemann hypothesis, here an explicit hypothesis) implies `∑_{n<x} f n ~ x`
and `∑_{n<x} (f n)^2 ~ x` for `f n = ∑_{p<n} 1/(n-p)`. The conclusion is formal-conjectures'
`Erdos950.erdos_950.variants.debruijn_erdos_turan`, with `Erdos950.f` copied verbatim (in
`Erdos950Moments/Statement.lean`). `Erdos950Moments.proof` in `Erdos950Moments/Proof.lean` is its
proof.
-/
