module

public import Erdos950Moments.Block

/-!
# Erdős #950 (conditional variant): from dyadic blocks to the two asymptotics

`cover` sums the block estimate over dyadic blocks, giving `∑_{n<x} (f n - 1)^2 = o(x)`.
Cauchy–Schwarz then gives `∑_{n<x} f n = x + o(x)`, and
`∑ f^2 - x = ∑ (f-1)^2 + 2 (∑ f - x)` gives the second moment.
-/

@[expose] public section

namespace Erdos950Moments

open Finset Real Filter Asymptotics
open scoped Chebyshev

/-- Dyadic blocks cover initial segments. -/
lemma cover (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∑ n ∈ Ioc N (2 * N), g n ≤ ε * (N : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, ∑ n ∈ range x, g n ≤ ε * (x : ℝ) := by
  intro ε hε
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (h (ε / 4) (by positivity))
  set N1 := max N0 2 with hN1def
  set C0 := ∑ n ∈ range (2 * N1 + 2), g n with hC0def
  have key : ∀ x, ∑ n ∈ range x, g n ≤ C0 + ε / 2 * x := by
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      by_cases hx : x ≤ 2 * N1 + 2
      · have h1 : ∑ n ∈ range x, g n ≤ C0 :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hx) (fun n _ _ => hg n)
        have h2 : 0 ≤ ε / 2 * (x : ℝ) := by positivity
        linarith
      · push Not at hx
        set N := x / 2 with hN
        have hN1 : N1 + 1 ≤ N := by omega
        have hNN0 : N0 ≤ N := by omega
        have hsplit : ∑ n ∈ range x, g n ≤
            ∑ n ∈ range (N + 1), g n + ∑ n ∈ Ioc N (2 * N), g n := by
          calc ∑ n ∈ range x, g n ≤ ∑ n ∈ range (2 * N + 1), g n :=
                sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
                  (fun n _ _ => hg n)
            _ = ∑ n ∈ range (N + 1), g n + ∑ n ∈ Ico (N + 1) (2 * N + 1), g n :=
                (sum_range_add_sum_Ico _ (by omega)).symm
            _ = ∑ n ∈ range (N + 1), g n + ∑ n ∈ Ioc N (2 * N), g n := by
                congr 2
                ext m; simp only [mem_Ico, mem_Ioc]; omega
        have h1 := ih (N + 1) (by omega)
        have h2 := hN0 N hNN0
        have hxr : (2 * N : ℝ) ≤ x := by exact_mod_cast (show 2 * N ≤ x by omega)
        have hNr : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
        push_cast at h1
        have h3 := mul_le_mul_of_nonneg_left hxr (show 0 ≤ ε / 2 by positivity)
        have h4 := mul_le_mul_of_nonneg_left hNr (show 0 ≤ ε / 4 by positivity)
        linarith
  filter_upwards [eventually_ge_atTop ⌈2 * C0 / ε⌉₊] with x hx
  have hxr : 2 * C0 / ε ≤ x := Nat.ceil_le.mp hx
  have := key x
  rw [div_le_iff₀ hε] at hxr
  linarith

/-- Saffari–Vaughan ⇒ `∑_{n<x} (f n - 1)^2 = o(x)`. -/
theorem sum_sq_sub_one_small (C : ℝ) (hC : ∀ X H : ℝ, 1 ≤ H → H ≤ X →
      ∫ x in (0 : ℝ)..X, (ψ (x + H) - ψ x - H) ^ 2 ≤ C * H * X * (1 + Real.log (X / H)) ^ 2) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      ∑ n ∈ range x, (Erdos950.f n - 1) ^ 2 ≤ ε * (x : ℝ) :=
  cover _ (fun _ => sq_nonneg _) (block C hC)

lemma sum_sub_eq (x : ℕ) :
    ∑ n ∈ range x, Erdos950.f n - (x : ℝ) = ∑ n ∈ range x, (Erdos950.f n - 1) := by
  rw [sum_sub_distrib]; simp

lemma abs_sum_sub_le {x : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∑ n ∈ range x, (Erdos950.f n - 1) ^ 2 ≤ c ^ 2 * x) :
    |∑ n ∈ range x, Erdos950.f n - (x : ℝ)| ≤ c * x := by
  rw [sum_sub_eq]
  have hcs := sq_sum_le_card_mul_sum_sq (s := range x) (f := fun n => Erdos950.f n - 1)
  simp only [card_range] at hcs
  have hsq : (∑ n ∈ range x, (Erdos950.f n - 1)) ^ 2 ≤ (c * x) ^ 2 := by
    calc (∑ n ∈ range x, (Erdos950.f n - 1)) ^ 2
        ≤ (x : ℝ) * ∑ n ∈ range x, (Erdos950.f n - 1) ^ 2 := hcs
      _ ≤ (x : ℝ) * (c ^ 2 * x) := by gcongr
      _ = (c * x) ^ 2 := by ring
  exact abs_le_of_sq_le_sq hsq (by positivity)

/-- The de Bruijn–Erdős–Turán asymptotics from the Saffari–Vaughan bound. -/
theorem debruijn_erdos_turan_of_SV (C : ℝ) (hC : ∀ X H : ℝ, 1 ≤ H → H ≤ X →
      ∫ x in (0 : ℝ)..X, (ψ (x + H) - ψ x - H) ^ 2 ≤ C * H * X * (1 + Real.log (X / H)) ^ 2) :
    (fun x : ℕ ↦ ∑ n ∈ Finset.range x, Erdos950.f n) ~[atTop] (fun x : ℕ ↦ (x : ℝ)) ∧
    (fun x : ℕ ↦ ∑ n ∈ Finset.range x, (Erdos950.f n) ^ 2) ~[atTop] (fun x : ℕ ↦ (x : ℝ)) := by
  have hB := sum_sq_sub_one_small C hC
  constructor
  · unfold IsEquivalent
    rw [isLittleO_iff]
    intro c hc
    filter_upwards [hB (c ^ 2) (by positivity)] with x hx
    simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) x)]
    exact abs_sum_sub_le hc.le hx
  · unfold IsEquivalent
    rw [isLittleO_iff]
    intro c hc
    filter_upwards [hB (c / 2) (by positivity), hB ((c / 4) ^ 2) (by positivity)]
      with x hx1 hx2
    simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) x)]
    have h1 := abs_sum_sub_le (show 0 ≤ c / 4 by positivity) hx2
    have heq : ∑ n ∈ range x, (Erdos950.f n) ^ 2 - (x : ℝ) =
        ∑ n ∈ range x, (Erdos950.f n - 1) ^ 2 + 2 * (∑ n ∈ range x, Erdos950.f n - x) := by
      calc ∑ n ∈ range x, (Erdos950.f n) ^ 2 - (x : ℝ)
          = ∑ n ∈ range x, ((Erdos950.f n - 1) ^ 2 + 2 * (Erdos950.f n - 1) + 1) - x := by
            congr 1; exact sum_congr rfl fun n _ => by ring
        _ = _ := by
            rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_sub_eq]; simp
    have h0 : 0 ≤ ∑ n ∈ range x, (Erdos950.f n - 1) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    rw [heq]
    calc |∑ n ∈ range x, (Erdos950.f n - 1) ^ 2 + 2 * (∑ n ∈ range x, Erdos950.f n - x)|
        ≤ |∑ n ∈ range x, (Erdos950.f n - 1) ^ 2| +
            |2 * (∑ n ∈ range x, Erdos950.f n - x)| := abs_add_le _ _
      _ = ∑ n ∈ range x, (Erdos950.f n - 1) ^ 2 +
            2 * |∑ n ∈ range x, Erdos950.f n - x| := by
          rw [abs_of_nonneg h0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ c / 2 * x + 2 * (c / 4 * x) := by gcongr
      _ = c * x := by ring

end Erdos950Moments
