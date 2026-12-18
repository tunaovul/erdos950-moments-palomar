module

public import Erdos950Moments.Statement

/-!
# Erdős #950 (conditional variant): elementary lemmas

Indicator of primes, the non-prime part of `Λ`, the window form of `Erdos950.f`, an Abel
summation identity, and window bounds used by `Erdos950Moments.Block`.
-/

@[expose] public section

namespace Erdos950Moments

open Finset Real ArithmeticFunction
open scoped Chebyshev

/-- Indicator of the primes, as a real number. -/
noncomputable def ind (m : ℕ) : ℝ := if m.Prime then 1 else 0

/-- The non-prime part of the von Mangoldt function. -/
noncomputable def ep (m : ℕ) : ℝ := if m.Prime then 0 else Λ m

lemma ind_nonneg (m : ℕ) : 0 ≤ ind m := by unfold ind; split_ifs <;> norm_num

lemma ind_le_one (m : ℕ) : ind m ≤ 1 := by unfold ind; split_ifs <;> norm_num

lemma ep_nonneg (m : ℕ) : 0 ≤ ep m := by
  unfold ep; split_ifs
  · exact le_rfl
  · exact vonMangoldt_nonneg

lemma vonMangoldt_eq (m : ℕ) : (Λ m : ℝ) = ind m * Real.log m + ep m := by
  unfold ind ep
  split_ifs with h
  · simp [vonMangoldt_apply_prime h]
  · simp

/-- `f n = ∑_{i<n} 1_{n-1-i prime} / (i+1)`. -/
lemma f_eq (n : ℕ) : Erdos950.f n = ∑ i ∈ range n, ind (n - 1 - i) / ((i : ℝ) + 1) := by
  have h1 : Erdos950.f n = ∑ p ∈ range n, ind p / ((n : ℝ) - p) := by
    unfold Erdos950.f
    rw [sum_filter]
    refine sum_congr rfl fun p _ => ?_
    unfold ind
    by_cases hp : p.Prime
    · have : _root_.Prime p := Nat.prime_iff.mp hp
      simp [hp, this]
    · have : ¬ _root_.Prime p := fun h => hp (Nat.prime_iff.mpr h)
      simp [hp, this]
  rw [h1, ← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have hi : i < n := mem_range.mp hi
  congr 1
  have : ((n - 1 - i : ℕ) : ℝ) = (n : ℝ) - 1 - i := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
  rw [this]; ring

/-- Abel summation with weights `1/(i+1)`. -/
lemma abel (b : ℕ → ℝ) (M : ℕ) :
    ∑ i ∈ range M, b i / ((i : ℝ) + 1) =
      (∑ j ∈ range M, b j) / M + ∑ i ∈ range M, (∑ j ∈ range i, b j) / ((i : ℝ) * (i + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => (∑ j ∈ range i, b j) / ((i : ℝ) * (i + 1))),
      sum_range_succ]
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp
    · have hM' : (M : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring

/-- A window sum of a nonnegative function is at most its full initial sum. -/
lemma sum_window_le (h : ℕ → ℝ) (hh : ∀ m, 0 ≤ h m) {n k R : ℕ} (hk : k ≤ n)
    (hn : n ≤ R + 1) :
    ∑ i ∈ range k, h (n - 1 - i) ≤ ∑ m ∈ range (R + 1), h m := by
  calc ∑ i ∈ range k, h (n - 1 - i) ≤ ∑ i ∈ range n, h (n - 1 - i) :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hk) (fun _ _ _ => hh _)
    _ = ∑ m ∈ range n, h m := sum_range_reflect h n
    _ ≤ ∑ m ∈ range (R + 1), h m :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hn) (fun _ _ _ => hh _)

/-- Summing a shifted nonnegative function over a dyadic block. -/
lemma sum_block_shift_le (h : ℕ → ℝ) (hh : ∀ m, 0 ≤ h m) {N i : ℕ} (hi : i ≤ N) :
    ∑ n ∈ Ioc N (2 * N), h (n - 1 - i) ≤ ∑ m ∈ range (2 * N + 1), h m := by
  classical
  have hinj : Set.InjOn (fun n => n - 1 - i) (Ioc N (2 * N) : Set ℕ) := by
    intro x hx y hy hxy
    simp only [coe_Ioc, Set.mem_Ioc] at hx hy
    simp only at hxy
    omega
  rw [← sum_image hinj]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hh _)
  intro m hm
  simp only [mem_image, mem_Ioc] at hm
  obtain ⟨n, ⟨_, hn2⟩, rfl⟩ := hm
  simp only [mem_range]
  omega

lemma sum_ind_range (R : ℕ) : ∑ m ∈ range (R + 1), ind m = (Nat.primeCounting R : ℝ) := by
  unfold ind
  rw [sum_boole, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

lemma sum_ep_range (R : ℕ) : ∑ m ∈ range (R + 1), ep m = ψ (R : ℝ) - θ (R : ℝ) := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]
  symm
  refine sum_subset (fun x hx => ?_) (fun x hx hx' => ?_) |>.trans (sum_congr rfl fun x _ => ?_)
  · simp only [mem_Ioc] at hx; simp only [mem_range]; omega
  · have : x = 0 := by simp only [mem_range, mem_Ioc] at hx hx'; omega
    subst this; simp
  · unfold ep; split_ifs <;> simp_all

/-- `ψ (m+1) = ψ m + Λ (m+1)` at natural numbers. -/
lemma psi_natCast_succ (m : ℕ) : ψ ((m + 1 : ℕ) : ℝ) = ψ (m : ℝ) + Λ (m + 1) := by
  unfold Chebyshev.psi
  rw [Nat.floor_natCast, Nat.floor_natCast, sum_Ioc_succ_top (Nat.zero_le m)]

/-- `ψ r - ψ (r - k) = ∑_{i<k} Λ (r - i)`. -/
lemma psi_window (r k : ℕ) (hk : k ≤ r) :
    ψ (r : ℝ) - ψ ((r - k : ℕ) : ℝ) = ∑ i ∈ range k, (Λ (r - i) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ← ih (by omega)]
    have : r - k = (r - (k + 1)) + 1 := by omega
    rw [this, psi_natCast_succ, ← this]
    ring

end Erdos950Moments
