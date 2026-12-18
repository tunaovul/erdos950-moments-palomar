module

public import Erdos950Moments.ShortIntervals

/-!
# Erdős #950 (conditional variant): prime windows

For `n` in a dyadic block `(N, 2N]` and a window length `k`:
* `P n k`  — number of primes in `[n-k, n-1]`;
* `Th n k` — sum of `log p` over those primes;
* `Ew n k` — the prime-power (non-prime) part of `∑ Λ` over the window.

Main result: `sum_Th_sq_le`, the mean square of `Th n k - k` over the block, from the
Saffari–Vaughan hypothesis.
-/

@[expose] public section

namespace Erdos950Moments

open Finset Real ArithmeticFunction
open scoped Chebyshev

/-- Number of primes in `[n-k, n-1]`. -/
noncomputable def P (n k : ℕ) : ℝ := ∑ i ∈ range k, ind (n - 1 - i)

/-- Sum of `log p` over primes `p` in `[n-k, n-1]`. -/
noncomputable def Th (n k : ℕ) : ℝ :=
  ∑ i ∈ range k, ind (n - 1 - i) * Real.log ((n - 1 - i : ℕ) : ℝ)

/-- Non-prime part of `∑ Λ` over `[n-k, n-1]`. -/
noncomputable def Ew (n k : ℕ) : ℝ := ∑ i ∈ range k, ep (n - 1 - i)

lemma window_vonMangoldt (n k : ℕ) :
    ∑ i ∈ range k, (Λ (n - 1 - i) : ℝ) = Th n k + Ew n k := by
  unfold Th Ew
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => vonMangoldt_eq _

lemma P_nonneg (n k : ℕ) : 0 ≤ P n k := sum_nonneg fun _ _ => ind_nonneg _

lemma P_le_self (n k : ℕ) : P n k ≤ k := by
  unfold P
  calc ∑ i ∈ range k, ind (n - 1 - i) ≤ ∑ i ∈ range k, (1 : ℝ) :=
        sum_le_sum fun _ _ => ind_le_one _
    _ = k := by simp

lemma P_mono (n : ℕ) {k k' : ℕ} (h : k ≤ k') : P n k ≤ P n k' :=
  sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr h) (fun _ _ _ => ind_nonneg _)

lemma P_le_pi {n k N : ℕ} (hk : k ≤ n) (hn : n ≤ 2 * N + 1) :
    P n k ≤ (Nat.primeCounting (2 * N) : ℝ) := by
  rw [← sum_ind_range]
  exact sum_window_le ind ind_nonneg hk hn

lemma Ew_nonneg (n k : ℕ) : 0 ≤ Ew n k := sum_nonneg fun _ _ => ep_nonneg _

lemma Ew_le {n k N : ℕ} (hk : k ≤ n) (hn : n ≤ 2 * N + 1) :
    Ew n k ≤ ψ ((2 * N : ℕ) : ℝ) - θ ((2 * N : ℕ) : ℝ) := by
  rw [← sum_ep_range]
  exact sum_window_le ep ep_nonneg hk hn

lemma sum_P_le {N k : ℕ} (hk : k ≤ N) :
    ∑ n ∈ Ioc N (2 * N), P n k ≤ k * (Nat.primeCounting (2 * N) : ℝ) := by
  unfold P
  rw [sum_comm]
  calc ∑ i ∈ range k, ∑ n ∈ Ioc N (2 * N), ind (n - 1 - i)
      ≤ ∑ i ∈ range k, (Nat.primeCounting (2 * N) : ℝ) := by
        refine sum_le_sum fun i hi => ?_
        rw [← sum_ind_range]
        exact sum_block_shift_le ind ind_nonneg (by simp at hi; omega)
    _ = k * (Nat.primeCounting (2 * N) : ℝ) := by simp

lemma sum_Ew_le {N k : ℕ} (hk : k ≤ N) :
    ∑ n ∈ Ioc N (2 * N), Ew n k ≤ k * (ψ ((2 * N : ℕ) : ℝ) - θ ((2 * N : ℕ) : ℝ)) := by
  unfold Ew
  rw [sum_comm]
  calc ∑ i ∈ range k, ∑ n ∈ Ioc N (2 * N), ep (n - 1 - i)
      ≤ ∑ i ∈ range k, (ψ ((2 * N : ℕ) : ℝ) - θ ((2 * N : ℕ) : ℝ)) := by
        refine sum_le_sum fun i hi => ?_
        rw [← sum_ep_range]
        exact sum_block_shift_le ep ep_nonneg (by simp at hi; omega)
    _ = _ := by simp [mul_sub]

lemma log_two_mul_le {N : ℕ} (hN : 2 ≤ N) : Real.log ((2 * N : ℕ) : ℝ) ≤ 2 * Real.log N := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [← Real.log_rpow (by positivity)]
  apply Real.log_le_log (by push_cast; positivity)
  rw [Real.rpow_two]; push_cast; nlinarith

lemma psi_sub_theta_sq_le {N : ℕ} (hN : 2 ≤ N) :
    (ψ ((2 * N : ℕ) : ℝ) - θ ((2 * N : ℕ) : ℝ)) ^ 2 ≤ 32 * N * (Real.log N) ^ 2 := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : 0 ≤ ψ ((2 * N : ℕ) : ℝ) - θ ((2 * N : ℕ) : ℝ) :=
    sub_nonneg.mpr (Chebyshev.theta_le_psi _)
  have h1 := Chebyshev.psi_sub_theta_le (x := ((2 * N : ℕ) : ℝ)) (by push_cast; linarith)
  have hlog := log_two_mul_le hN
  have hlog0 : 0 ≤ Real.log ((2 * N : ℕ) : ℝ) := Real.log_nonneg (by push_cast; linarith)
  have hsq : (√((2 * N : ℕ) : ℝ)) ^ 2 = 2 * N := by
    rw [Real.sq_sqrt (by positivity)]; push_cast; ring
  calc (ψ ((2 * N : ℕ) : ℝ) - θ ((2 * N : ℕ) : ℝ)) ^ 2
      ≤ (2 * √((2 * N : ℕ) : ℝ) * Real.log ((2 * N : ℕ) : ℝ)) ^ 2 := by gcongr
    _ = 4 * (√((2 * N : ℕ) : ℝ)) ^ 2 * (Real.log ((2 * N : ℕ) : ℝ)) ^ 2 := by ring
    _ ≤ 4 * (2 * N) * (2 * Real.log N) ^ 2 := by rw [hsq]; gcongr
    _ = 32 * N * (Real.log N) ^ 2 := by ring

lemma sum_Ew_sq_le {N k : ℕ} (hN : 2 ≤ N) (hk : k ≤ N) :
    ∑ n ∈ Ioc N (2 * N), (Ew n k) ^ 2 ≤ 32 * k * N * (Real.log N) ^ 2 := by
  set Δ := ψ ((2 * N : ℕ) : ℝ) - θ ((2 * N : ℕ) : ℝ) with hΔ
  have hΔ0 : 0 ≤ Δ := sub_nonneg.mpr (Chebyshev.theta_le_psi _)
  calc ∑ n ∈ Ioc N (2 * N), (Ew n k) ^ 2 ≤ ∑ n ∈ Ioc N (2 * N), Δ * Ew n k := by
        refine sum_le_sum fun n hn => ?_
        simp only [mem_Ioc] at hn
        rw [sq]
        exact mul_le_mul_of_nonneg_right (Ew_le (by omega) (by omega)) (Ew_nonneg _ _)
    _ = Δ * ∑ n ∈ Ioc N (2 * N), Ew n k := by rw [mul_sum]
    _ ≤ Δ * (k * Δ) := mul_le_mul_of_nonneg_left (sum_Ew_le hk) hΔ0
    _ = k * Δ ^ 2 := by ring
    _ ≤ k * (32 * N * (Real.log N) ^ 2) :=
        mul_le_mul_of_nonneg_left (psi_sub_theta_sq_le hN) (Nat.cast_nonneg k)
    _ = 32 * k * N * (Real.log N) ^ 2 := by ring

/-- Saffari–Vaughan ⇒ mean square of the `θ`-windows. -/
lemma sum_Th_sq_le (C : ℝ) (hC : ∀ X H : ℝ, 1 ≤ H → H ≤ X →
      ∫ x in (0 : ℝ)..X, (ψ (x + H) - ψ x - H) ^ 2 ≤ C * H * X * (1 + Real.log (X / H)) ^ 2)
    {N k : ℕ} (hN : 3 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ∑ n ∈ Ioc N (2 * N), (Th n k - k) ^ 2 ≤ (54 * |C| + 64) * k * N * (Real.log N) ^ 2 := by
  have h1 := block_psi_sq_le C hC hN hk1 hkN
  have h2 := sum_Ew_sq_le (N := N) (k := k) (by omega) hkN
  calc ∑ n ∈ Ioc N (2 * N), (Th n k - k) ^ 2
      ≤ ∑ n ∈ Ioc N (2 * N),
          (2 * (∑ i ∈ range k, (Λ (n - 1 - i) : ℝ) - k) ^ 2 + 2 * (Ew n k) ^ 2) := by
        refine sum_le_sum fun n _ => ?_
        rw [window_vonMangoldt]
        nlinarith [sq_nonneg (Th n k + Ew n k - k + Ew n k)]
    _ = 2 * ∑ n ∈ Ioc N (2 * N), (∑ i ∈ range k, (Λ (n - 1 - i) : ℝ) - k) ^ 2 +
          2 * ∑ n ∈ Ioc N (2 * N), (Ew n k) ^ 2 := by
        rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ 2 * (27 * |C| * k * N * (Real.log N) ^ 2) + 2 * (32 * k * N * (Real.log N) ^ 2) := by
        gcongr
    _ = (54 * |C| + 64) * k * N * (Real.log N) ^ 2 := by ring

end Erdos950Moments
