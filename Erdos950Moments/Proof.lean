module

public import Erdos950Moments.Statement
public import Erdos950Moments.Moments

/-!
# Proof: Saffari–Vaughan ⇒ the de Bruijn–Erdős–Turán asymptotics (Erdős #950, conditional)

Proves `Erdos950Moments.statement`. No prime number theorem is needed: the block estimate uses
only Chebyshev's `π(x) ≪ x / log x` (Mathlib) and the Saffari–Vaughan hypothesis, and the first
moment follows from the mean square by Cauchy–Schwarz.
-/

@[expose] public section

namespace Erdos950Moments

theorem proof : statement := by
  rintro ⟨C, hC⟩
  exact debruijn_erdos_turan_of_SV C hC

end Erdos950Moments
