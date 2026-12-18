module

public import Erdos950Moments.Basic

/-!
# Erdős #950 (conditional variant): from the Saffari–Vaughan integral to window sums

For an integer shift `k`, `x ↦ ψ (x + k) - ψ x - k` is constant on each `(m, m+1)`, so the
mean-square integral is a sum over integers. This turns the Saffari–Vaughan hypothesis into a
bound for `∑_{N<n≤2N} (∑_{i<k} Λ(n-1-i) - k)^2`.
-/

@[expose] public section

namespace Erdos950Moments

open Finset Real ArithmeticFunction MeasureTheory
open scoped Chebyshev

lemma psi_add_natCast_eq (k m : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (m : ℝ) (m + 1)) :
    ψ (x + k) - ψ x - k = ψ ((m + k : ℕ) : ℝ) - ψ (m : ℝ) - k := by
  have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg m) hx.1.le
  have h1 : ⌊x⌋₊ = m := by
    rw [Nat.floor_eq_iff hx0]; exact ⟨hx.1.le, hx.2⟩
  have h2 : ⌊x + k⌋₊ = m + k := by
    rw [Nat.floor_eq_iff (by positivity)]; push_cast
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [Chebyshev.psi_eq_psi_coe_floor x, Chebyshev.psi_eq_psi_coe_floor (x + k), h1, h2]

lemma integral_unit (k m : ℕ) :
    ∫ x in (m : ℝ)..(m + 1), (ψ (x + k) - ψ x - k) ^ 2 =
      (ψ ((m + k : ℕ) : ℝ) - ψ (m : ℝ) - k) ^ 2 := by
  rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo
      (g := fun _ => (ψ ((m + k : ℕ) : ℝ) - ψ (m : ℝ) - k) ^ 2)
      (fun x hx => by simp only; rw [psi_add_natCast_eq k m hx])]
  simp

lemma intervalIntegrable_unit (k m : ℕ) :
    IntervalIntegrable (fun x => (ψ (x + k) - ψ x - k) ^ 2) volume (m : ℝ) (m + 1) := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)]
  refine IntegrableOn.congr_fun (f := fun _ => (ψ ((m + k : ℕ) : ℝ) - ψ (m : ℝ) - k) ^ 2)
    ?_ (fun x hx => by simp only; rw [psi_add_natCast_eq k m hx]) measurableSet_Ioo
  exact integrableOn_const (by simp)

lemma integral_eq_sum (k R : ℕ) :
    ∫ x in (0 : ℝ)..R, (ψ (x + k) - ψ x - k) ^ 2 =
      ∑ m ∈ range R, (ψ ((m + k : ℕ) : ℝ) - ψ (m : ℝ) - k) ^ 2 := by
  have h := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun x => (ψ (x + k) - ψ x - k) ^ 2) (μ := volume) (a := fun i : ℕ => (i : ℝ))
    (n := R) (fun i _ => by simpa using intervalIntegrable_unit k i)
  simp only [Nat.cast_zero] at h
  rw [← h]
  refine sum_congr rfl fun m _ => ?_
  have := integral_unit k m
  push_cast at this ⊢
  exact this

/-- Saffari–Vaughan ⇒ mean square of `ψ`-windows over a dyadic block. -/
lemma block_psi_sq_le (C : ℝ) (hC : ∀ X H : ℝ, 1 ≤ H → H ≤ X →
      ∫ x in (0 : ℝ)..X, (ψ (x + H) - ψ x - H) ^ 2 ≤ C * H * X * (1 + Real.log (X / H)) ^ 2)
    {N k : ℕ} (hN : 3 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ∑ n ∈ Ioc N (2 * N), (∑ i ∈ range k, (Λ (n - 1 - i) : ℝ) - k) ^ 2 ≤
      27 * |C| * k * N * (Real.log N) ^ 2 := by
  set g : ℕ → ℝ := fun m => (ψ ((m + k : ℕ) : ℝ) - ψ (m : ℝ) - k) ^ 2 with hg
  have hstep : ∀ n ∈ Ioc N (2 * N),
      (∑ i ∈ range k, (Λ (n - 1 - i) : ℝ) - k) ^ 2 = g (n - 1 - k) := by
    intro n hn
    simp only [mem_Ioc] at hn
    rw [hg]
    simp only
    rw [← psi_window (n - 1) k (by omega), Nat.sub_sub, show n - (1 + k) + k = n - 1 by omega]
  rw [sum_congr rfl hstep]
  have hR := sum_block_shift_le g (fun m => sq_nonneg _) hkN
  have hI := integral_eq_sum k (2 * N + 1)
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkNr : (k : ℝ) ≤ N := by exact_mod_cast hkN
  have hSV := hC ((2 * N + 1 : ℕ) : ℝ) (k : ℝ) hkr (by push_cast; linarith)
  rw [hI] at hSV
  have hL : 1 ≤ Real.log N := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (by positivity) (by linarith [Real.exp_one_lt_d9])
  have hlogX : Real.log (((2 * N + 1 : ℕ) : ℝ) / k) ≤ 2 * Real.log N := by
    rw [← Real.log_rpow (by positivity)]
    apply Real.log_le_log (by positivity)
    push_cast
    rw [div_le_iff₀ (by positivity)]
    have : (N : ℝ) ^ (2 : ℝ) = N * N := by rw [Real.rpow_two, sq]
    rw [this]; nlinarith
  have hlog0 : 0 ≤ Real.log (((2 * N + 1 : ℕ) : ℝ) / k) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]; push_cast; linarith
  have hfac : (1 + Real.log (((2 * N + 1 : ℕ) : ℝ) / k)) ^ 2 ≤ 9 * (Real.log N) ^ 2 := by
    nlinarith
  calc ∑ n ∈ Ioc N (2 * N), g (n - 1 - k) ≤ ∑ m ∈ range (2 * N + 1), g m := hR
    _ ≤ C * k * ((2 * N + 1 : ℕ) : ℝ) * (1 + Real.log (((2 * N + 1 : ℕ) : ℝ) / k)) ^ 2 := hSV
    _ ≤ |C| * k * ((2 * N + 1 : ℕ) : ℝ) * (1 + Real.log (((2 * N + 1 : ℕ) : ℝ) / k)) ^ 2 := by
        gcongr
        exact le_abs_self C
    _ ≤ |C| * k * (3 * N) * (9 * (Real.log N) ^ 2) := by
        gcongr
        push_cast; linarith
    _ = 27 * |C| * k * N * (Real.log N) ^ 2 := by ring

end Erdos950Moments
