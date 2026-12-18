module

public import Erdos950Moments

/-!
# The de Bruijn–Erdős–Turán moments from the Saffari–Vaughan bound (Erdős #950): proof

The proof development is in `Erdos950Moments/`, and `Erdos950Moments/Proof.lean` proves
`Erdos950Moments.proof : Erdos950Moments.statement`. The type of
`Erdos950Moments.debruijn_erdos_turan_of_saffariVaughan` below is the body of
`Erdos950Moments.statement` (`Erdos950Moments/Statement.lean`), so the proof is that theorem
applied to the hypothesis. `Erdos950.f` (copied from formal-conjectures) and
`Erdos950Moments.SaffariVaughan` are defined in `Erdos950Moments/Statement.lean`.

Comparator checks that the theorem has the same type here as in `Challenge.lean`, that the
definitions it uses agree, and that the proof uses only `propext`, `Classical.choice` and
`Quot.sound`.
-/

public section

open Filter
open scoped Asymptotics

namespace Erdos950Moments

open _root_.Erdos950

/-- The two moments from the Saffari–Vaughan bound. See `Challenge.lean`. -/
theorem debruijn_erdos_turan_of_saffariVaughan (hSV : SaffariVaughan) :
    (fun x : ℕ ↦ ∑ n ∈ Finset.range x, f n) ~[atTop] (fun x : ℕ ↦ (x : ℝ)) ∧
    (fun x : ℕ ↦ ∑ n ∈ Finset.range x, (f n) ^ 2) ~[atTop] (fun x : ℕ ↦ (x : ℝ)) :=
  Erdos950Moments.proof hSV

end Erdos950Moments
