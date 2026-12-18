module

public import Erdos950Moments.Window

/-!
# Erdős #950 (conditional variant): the dyadic block estimate

Main result `block`: under the Saffari–Vaughan hypothesis,
`∑_{N<n≤2N} (f n - 1)^2 ≤ ε N` for every `ε > 0` and all large `N`.

Route: `f n = ∑_{i<n} 1_{n-1-i prime}/(i+1)`; split at `M = N/2`; Abel summation on the near
part against the density `1/log N`; small windows (`i < K`) are bounded crudely, large windows
(`K ≤ i < M`) through `Th` and Cauchy–Schwarz with weights `√i`.
-/

@[expose] public section

namespace Erdos950Moments

open Finset Real ArithmeticFunction Filter
open scoped Chebyshev

/-- Weighted large-window deviation. -/
noncomputable def G (n K M : ℕ) : ℝ := ∑ k ∈ Ico K M, |Th n k - k| / ((k : ℝ) * (k + 1))

lemma sqrt_div_le_sub (k : ℕ) (hk : 1 ≤ k) :
    √(k : ℝ) / ((k : ℝ) * (k + 1)) ≤ 2 / √(k : ℝ) - 2 / √((k : ℝ) + 1) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set a := √(k : ℝ) with ha_def
  set b := √((k : ℝ) + 1) with hb_def
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hb : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have ha2 : a ^ 2 = k := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = k + 1 := Real.sq_sqrt (by linarith)
  have e1 : a / ((k : ℝ) * (k + 1)) = 1 / (a * b ^ 2) := by
    rw [← hb2, ← ha2]; field_simp
  rw [e1]
  have e2 : 2 / a - 2 / b - 1 / (a * b ^ 2) = (2 * b ^ 2 - 2 * a * b - 1) / (a * b ^ 2) := by
    field_simp
  have : 0 ≤ (2 * b ^ 2 - 2 * a * b - 1) / (a * b ^ 2) := by
    apply div_nonneg _ (by positivity)
    nlinarith [sq_nonneg (b - a)]
  linarith

lemma sum_Ico_telescope (F : ℕ → ℝ) {K M : ℕ} (h : K ≤ M) :
    ∑ k ∈ Ico K M, (F k - F (k + 1)) = F K - F M := by
  induction M, h using Nat.le_induction with
  | base => simp
  | succ M hKM ih =>
    rw [sum_Ico_succ_top hKM, ih]; ring

lemma sum_sqrt_div_le (K M : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Ico K M, √(k : ℝ) / ((k : ℝ) * (k + 1)) ≤ 2 / √(K : ℝ) := by
  rcases le_or_gt K M with hKM | hKM
  · calc ∑ k ∈ Ico K M, √(k : ℝ) / ((k : ℝ) * (k + 1))
        ≤ ∑ k ∈ Ico K M, (2 / √(k : ℝ) - 2 / √((k + 1 : ℕ) : ℝ)) := by
          refine sum_le_sum fun k hk => ?_
          simp only [mem_Ico] at hk
          push_cast
          exact sqrt_div_le_sub k (by omega)
      _ = 2 / √(K : ℝ) - 2 / √(M : ℝ) :=
          sum_Ico_telescope (fun k => 2 / √(k : ℝ)) hKM
      _ ≤ 2 / √(K : ℝ) := by
          have : 0 ≤ 2 / √(M : ℝ) := by positivity
          linarith
  · rw [Ico_eq_empty (by omega), sum_empty]; positivity

/-- Cauchy–Schwarz over the large windows. -/
lemma sum_G_sq_le (C : ℝ) (hC : ∀ X H : ℝ, 1 ≤ H → H ≤ X →
      ∫ x in (0 : ℝ)..X, (ψ (x + H) - ψ x - H) ^ 2 ≤ C * H * X * (1 + Real.log (X / H)) ^ 2)
    {N K M : ℕ} (hN : 3 ≤ N) (hK : 1 ≤ K) (hM : M ≤ N) :
    ∑ n ∈ Ioc N (2 * N), (G n K M) ^ 2 ≤
      4 * (54 * |C| + 64) * N * (Real.log N) ^ 2 / K := by
  set C3 := 54 * |C| + 64 with hC3
  set L := Real.log N with hL
  set s := ∑ k ∈ Ico K M, √(k : ℝ) / ((k : ℝ) * (k + 1)) with hs
  have hs0 : 0 ≤ s := sum_nonneg fun k _ => by positivity
  have hsle : s ≤ 2 / √(K : ℝ) := sum_sqrt_div_le K M hK
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hs2 : s ^ 2 ≤ 4 / (K : ℝ) := by
    calc s ^ 2 ≤ (2 / √(K : ℝ)) ^ 2 := by gcongr
      _ = 4 / (K : ℝ) := by rw [div_pow, Real.sq_sqrt (by linarith)]; norm_num
  have hC30 : 0 ≤ C3 := by positivity
  have hkpos : ∀ k ∈ Ico K M, (1 : ℝ) ≤ k := fun k hk => by
    simp only [mem_Ico] at hk; exact_mod_cast (show 1 ≤ k by omega)
  -- pointwise Cauchy–Schwarz
  have hCS : ∀ n, (G n K M) ^ 2 ≤
      s * ∑ k ∈ Ico K M, (Th n k - k) ^ 2 / (√(k : ℝ) * ((k : ℝ) * (k + 1))) := by
    intro n
    unfold G
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun k _ => by positivity)
      (fun k _ => by positivity) (fun k hk => le_of_eq ?_)
    have h1 := hkpos k hk
    have hsq : 0 < √(k : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hsq2 : (√(k : ℝ)) ^ 2 = k := Real.sq_sqrt (by linarith)
    rw [div_pow, sq_abs]
    field_simp
  calc ∑ n ∈ Ioc N (2 * N), (G n K M) ^ 2
      ≤ ∑ n ∈ Ioc N (2 * N),
          s * ∑ k ∈ Ico K M, (Th n k - k) ^ 2 / (√(k : ℝ) * ((k : ℝ) * (k + 1))) :=
        sum_le_sum fun n _ => hCS n
    _ = s * ∑ k ∈ Ico K M,
          (∑ n ∈ Ioc N (2 * N), (Th n k - k) ^ 2) / (√(k : ℝ) * ((k : ℝ) * (k + 1))) := by
        rw [← mul_sum, sum_comm]
        congr 1
        refine sum_congr rfl fun k _ => ?_
        rw [sum_div]
    _ ≤ s * ∑ k ∈ Ico K M, (C3 * k * N * L ^ 2) / (√(k : ℝ) * ((k : ℝ) * (k + 1))) := by
        gcongr with k hk
        simp only [mem_Ico] at hk
        exact sum_Th_sq_le C hC hN (by omega) (by omega)
    _ = s * (C3 * N * L ^ 2 * s) := by
        congr 1
        rw [hs, mul_sum]
        refine sum_congr rfl fun k hk => ?_
        have h1 := hkpos k hk
        have hsq : 0 < √(k : ℝ) := Real.sqrt_pos.mpr (by linarith)
        have hkk : C3 * k * N * L ^ 2 = C3 * N * L ^ 2 * (√(k : ℝ) * √(k : ℝ)) := by
          rw [Real.mul_self_sqrt (by linarith)]; ring
        rw [hkk]
        field_simp
    _ = C3 * N * L ^ 2 * s ^ 2 := by ring
    _ ≤ C3 * N * L ^ 2 * (4 / (K : ℝ)) := by gcongr
    _ = 4 * C3 * N * L ^ 2 / K := by ring

/-- Real-arithmetic core of the comparison `P` vs `Th`. -/
lemma key_ineq {L l P T i : ℝ} (hL : 2 ≤ L) (hl0 : 0 ≤ l) (hl : l ≤ 7 / 10) (hP : 0 ≤ P)
    (hlo : (L - l) * P ≤ T) (hhi : T ≤ (L + l) * P) (hi : 0 ≤ i) :
    |P - i / L| ≤ 2 * |T - i| / L + 2 * i / L ^ 2 := by
  have hL0 : 0 < L := by linarith
  set t := |T - i| with ht
  have ht1 : T - i ≤ t := le_abs_self _
  have ht2 : i - T ≤ t := by rw [ht, abs_sub_comm]; exact le_abs_self _
  have ht0 : 0 ≤ t := abs_nonneg _
  -- L P ≤ 2 T
  have hLP : L * P ≤ 2 * T := by nlinarith
  -- l P L ≤ (7/5)(i + t)
  have hlP : l * P * L ≤ 7 / 5 * (i + t) := by nlinarith
  have hlP' : l * P ≤ 7 / 5 * (i + t) / L := by rw [le_div_iff₀ hL0]; linarith
  have h7 : 7 / 5 * (i + t) / L ≤ t + 2 * i / L := by
    rw [div_le_iff₀ hL0, add_mul, div_mul_cancel₀ _ hL0.ne']; nlinarith
  have hmain : |L * P - i| ≤ 2 * t + 2 * i / L := by
    rw [abs_le]; constructor <;> nlinarith
  have heq : P - i / L = (L * P - i) / L := by field_simp
  rw [heq, abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
  calc |L * P - i| ≤ 2 * t + 2 * i / L := hmain
    _ = (2 * t / L + 2 * i / L ^ 2) * L := by field_simp

/-- In a window of length `≤ N/2` ending at `n - 1 ∈ [N, 2N)`, primes have `log p` within
`log 2` of `log N`. -/
lemma Th_bounds {N n i : ℕ} (hN : 2 ≤ N) (hn : n ∈ Ioc N (2 * N)) (hi : i ≤ N / 2) :
    (Real.log N - Real.log 2) * P n i ≤ Th n i ∧ Th n i ≤ (Real.log N + Real.log 2) * P n i := by
  simp only [mem_Ioc] at hn
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hterm : ∀ j ∈ range i, Real.log N - Real.log 2 ≤ Real.log ((n - 1 - j : ℕ) : ℝ) ∧
      Real.log ((n - 1 - j : ℕ) : ℝ) ≤ Real.log N + Real.log 2 := by
    intro j hj
    simp only [mem_range] at hj
    have h1 : N ≤ 2 * (n - 1 - j) := by omega
    have h2 : n - 1 - j ≤ 2 * N := by omega
    have h1r : (N : ℝ) ≤ 2 * ((n - 1 - j : ℕ) : ℝ) := by exact_mod_cast h1
    have h2r : ((n - 1 - j : ℕ) : ℝ) ≤ 2 * N := by exact_mod_cast h2
    have hpos : (0 : ℝ) < ((n - 1 - j : ℕ) : ℝ) := by linarith
    constructor
    · rw [← Real.log_div (by positivity) (by norm_num)]
      exact Real.log_le_log (by positivity) (by rw [div_le_iff₀ (by norm_num)]; linarith)
    · rw [← Real.log_mul (by positivity) (by norm_num)]
      exact Real.log_le_log hpos (by linarith)
  unfold P Th
  constructor
  · rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hterm j hj).1 (ind_nonneg _)
  · rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [mul_comm (Real.log N + Real.log 2)]
    exact mul_le_mul_of_nonneg_left (hterm j hj).2 (ind_nonneg _)

lemma P_dev_le {N n i : ℕ} (hN : 8 ≤ N) (hL : 2 ≤ Real.log N) (hn : n ∈ Ioc N (2 * N))
    (hi : i ≤ N / 2) :
    |P n i - i / Real.log N| ≤ 2 * |Th n i - i| / Real.log N + 2 * i / (Real.log N) ^ 2 := by
  obtain ⟨h1, h2⟩ := Th_bounds (by omega) hn hi
  exact key_ineq hL (Real.log_nonneg (by norm_num)) (by linarith [Real.log_two_lt_d9])
    (P_nonneg n i) h1 h2 (Nat.cast_nonneg i)

lemma harmonic_eq_sum (M : ℕ) : (harmonic M : ℝ) = ∑ i ∈ range M, 1 / ((i : ℝ) + 1) := by
  simp [harmonic]

lemma abs_div_mul_succ_le (x : ℝ) (i : ℕ) : |x / ((i : ℝ) * (i + 1))| ≤ |x| := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
    rw [abs_div]
    apply div_le_self (abs_nonneg _)
    rw [abs_of_pos (by positivity)]
    nlinarith

/-- Pointwise decomposition bound for `f n - 1` on a dyadic block. -/
lemma pointwise {N n K : ℕ} {Cπ : ℝ} (hN : 8 ≤ N) (hL : 2 ≤ Real.log N)
    (hπ : (Nat.primeCounting (2 * N) : ℝ) ≤ Cπ * N / Real.log N)
    (hK1 : 1 ≤ K) (hKM : K ≤ N / 2) (hn : n ∈ Ioc N (2 * N)) :
    |Erdos950.f n - 1| ≤ (5 * Cπ + 5 + (K : ℝ) ^ 2) / Real.log N + K * P n K +
      2 / Real.log N * G n K (N / 2) := by
  set L := Real.log N with hLdef
  set M := N / 2 with hMdef
  have hn' := hn
  simp only [mem_Ioc] at hn'
  have hL0 : 0 < L := by linarith
  have hNr : (8 : ℝ) ≤ N := by exact_mod_cast hN
  have hM1 : 1 ≤ M := by omega
  have hMN : M ≤ N := by omega
  have hMr1 : (N : ℝ) ≤ 2 * ((M : ℝ) + 1) := by
    have : N ≤ 2 * (M + 1) := by omega
    exact_mod_cast this
  have hMr2 : (N : ℝ) ≤ 3 * (M : ℝ) := by
    have : N ≤ 3 * M := by omega
    exact_mod_cast this
  have hMr3 : (M : ℝ) ≤ N := by exact_mod_cast hMN
  have hMpos : (0 : ℝ) < M := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    linarith
  have hπ0 : 0 ≤ (Nat.primeCounting (2 * N) : ℝ) := Nat.cast_nonneg _
  have hCπ : 0 ≤ Cπ := by
    by_contra h
    push Not at h
    have : Cπ * N / L < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h (by linarith)) hL0
    linarith
  -- decomposition
  have hf : Erdos950.f n = ∑ i ∈ range M, ind (n - 1 - i) / ((i : ℝ) + 1) +
      ∑ i ∈ Ico M n, ind (n - 1 - i) / ((i : ℝ) + 1) := by
    rw [f_eq, sum_range_add_sum_Ico _ (by omega)]
  set far := ∑ i ∈ Ico M n, ind (n - 1 - i) / ((i : ℝ) + 1) with hfar
  set H := ∑ i ∈ range M, 1 / ((i : ℝ) + 1) with hH
  set b : ℕ → ℝ := fun i => ind (n - 1 - i) - 1 / L with hb
  have hnear : ∑ i ∈ range M, ind (n - 1 - i) / ((i : ℝ) + 1) =
      ∑ i ∈ range M, b i / ((i : ℝ) + 1) + H / L := by
    rw [hH, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [hb]
    field_simp
    ring
  have hBi : ∀ i, ∑ j ∈ range i, b j = P n i - i / L := by
    intro i
    simp only [hb, P, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    ring
  have habel := abel b M
  simp only [hBi] at habel
  rw [← sum_range_add_sum_Ico (fun x : ℕ => (P n x - x / L) / ((x : ℝ) * (x + 1))) hKM] at habel
  set S := ∑ i ∈ range K, (P n i - i / L) / ((i : ℝ) * (i + 1)) with hS
  set T := ∑ i ∈ Ico K M, (P n i - i / L) / ((i : ℝ) * (i + 1)) with hT
  have hdecomp : Erdos950.f n - 1 = far + (H / L - 1) + (P n M - M / L) / M + S + T := by
    rw [hf, hnear, habel]
    ring
  -- far part
  have hfar0 : 0 ≤ far := sum_nonneg fun i _ => div_nonneg (ind_nonneg _) (by positivity)
  have hfar1 : far ≤ (Nat.primeCounting (2 * N) : ℝ) / ((M : ℝ) + 1) := by
    calc far ≤ ∑ i ∈ Ico M n, ind (n - 1 - i) / ((M : ℝ) + 1) := by
          refine sum_le_sum fun i hi => ?_
          simp only [mem_Ico] at hi
          apply div_le_div_of_nonneg_left (ind_nonneg _) (by positivity)
          have : (M : ℝ) ≤ i := by exact_mod_cast hi.1
          linarith
      _ = (∑ i ∈ Ico M n, ind (n - 1 - i)) / ((M : ℝ) + 1) := by rw [sum_div]
      _ ≤ P n n / ((M : ℝ) + 1) := by
          gcongr
          exact sum_le_sum_of_subset_of_nonneg
            (fun i hi => by simp only [mem_Ico, mem_range] at hi ⊢; omega)
            (fun _ _ _ => ind_nonneg _)
      _ ≤ _ := by gcongr; exact P_le_pi le_rfl (by omega)
  have hfar2 : |far| ≤ 2 * Cπ / L := by
    rw [abs_of_nonneg hfar0]
    have h1 := mul_le_mul_of_nonneg_left hMr1 (mul_nonneg hCπ hL0.le)
    calc far ≤ (Nat.primeCounting (2 * N) : ℝ) / ((M : ℝ) + 1) := hfar1
      _ ≤ (Cπ * N / L) / ((M : ℝ) + 1) := by gcongr
      _ ≤ 2 * Cπ / L := by
          rw [div_div, div_le_div_iff₀ (by positivity) hL0]
          nlinarith
  -- harmonic part
  have hHup : H ≤ 1 + L := by
    have h1 := harmonic_le_one_add_log M
    rw [harmonic_eq_sum] at h1
    have : Real.log M ≤ L := Real.log_le_log hMpos hMr3
    linarith
  have hHlo : L - 1 ≤ H := by
    have h1 := log_add_one_le_harmonic M
    rw [harmonic_eq_sum] at h1
    push_cast at h1
    have h2 : L - Real.log 2 ≤ Real.log ((M : ℝ) + 1) := by
      rw [hLdef, ← Real.log_div (by positivity) (by norm_num)]
      exact Real.log_le_log (by positivity) (by rw [div_le_iff₀ (by norm_num)]; linarith)
    linarith [Real.log_two_lt_d9]
  have hH2 : |H / L - 1| ≤ 1 / L := by
    rw [show H / L - 1 = (H - L) / L by field_simp, abs_div, abs_of_pos hL0]
    gcongr
    rw [abs_le]; constructor <;> linarith
  -- boundary term
  have hBM : |(P n M - M / L) / M| ≤ (3 * Cπ + 1) / L := by
    have hP0 := P_nonneg n M
    have hPM : P n M ≤ (Nat.primeCounting (2 * N) : ℝ) := P_le_pi (by omega) (by omega)
    have hML : 0 ≤ (M : ℝ) / L := by positivity
    rw [abs_div, abs_of_pos hMpos, div_le_iff₀ hMpos]
    have h1 := mul_le_mul_of_nonneg_left hMr2 hCπ
    calc |P n M - M / L| ≤ P n M + M / L := by
          rw [abs_le]; constructor <;> linarith
      _ ≤ Cπ * N / L + M / L := by linarith
      _ ≤ (3 * Cπ + 1) / L * M := by
          rw [div_mul_eq_mul_div, ← add_div, div_le_div_iff_of_pos_right hL0]
          nlinarith
  -- small windows
  have hsmall : |S| ≤ K * P n K + (K : ℝ) ^ 2 / L := by
    calc |S| ≤ ∑ i ∈ range K, |(P n i - i / L) / ((i : ℝ) * (i + 1))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range K, (P n K + K / L) := by
          refine sum_le_sum fun i hi => ?_
          simp only [mem_range] at hi
          have hiK : (i : ℝ) ≤ K := by exact_mod_cast hi.le
          have hPi := P_mono n hi.le
          have hP0 := P_nonneg n i
          have h1 : (i : ℝ) / L ≤ K / L := by gcongr
          have h2 : 0 ≤ (i : ℝ) / L := by positivity
          refine (abs_div_mul_succ_le _ i).trans ?_
          rw [abs_le]; constructor <;> linarith
      _ = K * P n K + (K : ℝ) ^ 2 / L := by
          simp only [sum_const, card_range, nsmul_eq_mul]; ring
  -- large windows
  have hlarge : |T| ≤ 2 / L * G n K M + 3 / L := by
    have hsum1 : ∑ i ∈ Ico K M, (i : ℝ) / ((i : ℝ) * (i + 1)) ≤ 1 + L := by
      calc ∑ i ∈ Ico K M, (i : ℝ) / ((i : ℝ) * (i + 1))
          ≤ ∑ i ∈ Ico K M, 1 / ((i : ℝ) + 1) := by
            refine sum_le_sum fun i hi => le_of_eq ?_
            simp only [mem_Ico] at hi
            have : (1 : ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
            have : (i : ℝ) ≠ 0 := by linarith
            field_simp
        _ ≤ H := sum_le_sum_of_subset_of_nonneg
            (fun i hi => by simp only [mem_Ico, mem_range] at hi ⊢; omega)
            (fun i _ _ => by positivity)
        _ ≤ 1 + L := hHup
    have h3 : 2 / L ^ 2 * (1 + L) ≤ 3 / L := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hL0]
      nlinarith
    have h4 : |T| ≤ 2 / L * G n K M + 2 / L ^ 2 * ∑ i ∈ Ico K M, (i : ℝ) / ((i : ℝ) * (i + 1)) := by
      calc |T| ≤ ∑ i ∈ Ico K M, |(P n i - i / L) / ((i : ℝ) * (i + 1))| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Ico K M, (2 / L * (|Th n i - i| / ((i : ℝ) * (i + 1))) +
              2 / L ^ 2 * ((i : ℝ) / ((i : ℝ) * (i + 1)))) := by
            refine sum_le_sum fun i hi => ?_
            simp only [mem_Ico] at hi
            have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
            have hpos : (0 : ℝ) < (i : ℝ) * (i + 1) := mul_pos (by linarith) (by linarith)
            rw [abs_div, abs_of_pos hpos]
            have hdev := P_dev_le hN hL hn (show i ≤ N / 2 by omega)
            calc |P n i - i / L| / ((i : ℝ) * (i + 1))
                ≤ (2 * |Th n i - i| / L + 2 * i / L ^ 2) / ((i : ℝ) * (i + 1)) := by gcongr
              _ = _ := by ring
        _ = 2 / L * G n K M + 2 / L ^ 2 * ∑ i ∈ Ico K M, (i : ℝ) / ((i : ℝ) * (i + 1)) := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum]; rfl
    have h5 : 2 / L ^ 2 * ∑ i ∈ Ico K M, (i : ℝ) / ((i : ℝ) * (i + 1)) ≤ 2 / L ^ 2 * (1 + L) := by
      gcongr
    linarith
  -- combine
  rw [hdecomp]
  have t1 := abs_add_le (far + (H / L - 1) + (P n M - M / L) / M + S) T
  have t2 := abs_add_le (far + (H / L - 1) + (P n M - M / L) / M) S
  have t3 := abs_add_le (far + (H / L - 1)) ((P n M - M / L) / M)
  have t4 := abs_add_le far (H / L - 1)
  have heq : 2 * Cπ / L + 1 / L + (3 * Cπ + 1) / L + (K : ℝ) ^ 2 / L + 3 / L =
      (5 * Cπ + 5 + (K : ℝ) ^ 2) / L := by
    field_simp; ring
  linarith

/-- Chebyshev's bound in the form used on dyadic blocks. -/
lemma eventually_primeCounting_two_mul_le :
    ∀ᶠ N : ℕ in atTop, (Nat.primeCounting (2 * N) : ℝ) ≤
      2 * (Real.log 4 + 1) * N / Real.log N := by
  have h2N : Tendsto (fun N : ℕ => (2 : ℝ) * N) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  filter_upwards [h2N.eventually (Chebyshev.eventually_primeCounting_le one_pos),
    eventually_ge_atTop 2] with N hN hN2
  have hfl : ⌊(2 : ℝ) * N⌋₊ = 2 * N := by
    rw [show (2 : ℝ) * N = ((2 * N : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  rw [hfl] at hN
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hL0 : 0 < Real.log N := Real.log_pos (by linarith)
  have hLle : Real.log N ≤ Real.log (2 * N) := Real.log_le_log (by linarith) (by linarith)
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  calc (Nat.primeCounting (2 * N) : ℝ) ≤ (Real.log 4 + 1) * (2 * N) / Real.log (2 * N) := hN
    _ ≤ (Real.log 4 + 1) * (2 * N) / Real.log N := by
        apply div_le_div_of_nonneg_left (by positivity) hL0 hLle
    _ = 2 * (Real.log 4 + 1) * N / Real.log N := by ring

/-- The dyadic block estimate: `∑_{N<n≤2N} (f n - 1)^2 = o(N)` under Saffari–Vaughan. -/
theorem block (C : ℝ) (hC : ∀ X H : ℝ, 1 ≤ H → H ≤ X →
      ∫ x in (0 : ℝ)..X, (ψ (x + H) - ψ x - H) ^ 2 ≤ C * H * X * (1 + Real.log (X / H)) ^ 2) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∑ n ∈ Ioc N (2 * N), (Erdos950.f n - 1) ^ 2 ≤ ε * (N : ℝ) := by
  intro ε hε
  set C3 := 54 * |C| + 64 with hC3
  have hC30 : 0 < C3 := by positivity
  set K : ℕ := ⌈96 * C3 / ε⌉₊ + 1 with hK
  have hK1 : 1 ≤ K := by omega
  have hKr : 96 * C3 / ε ≤ K := by
    rw [hK]; push_cast; linarith [Nat.le_ceil (96 * C3 / ε)]
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
  set Cπ := 2 * (Real.log 4 + 1) with hCπ
  have hCπ0 : 0 ≤ Cπ := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
    positivity
  set A := 5 * Cπ + 5 + (K : ℝ) ^ 2 with hA
  set D := 3 * A ^ 2 + 3 * (K : ℝ) ^ 4 * Cπ with hD
  have hD0 : 0 ≤ D := by positivity
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (max 8 (2 * K)), hlog.eventually_ge_atTop (max 2 (2 * D / ε)),
    eventually_primeCounting_two_mul_le] with N hN1 hN2 hN3
  have hN8 : 8 ≤ N := le_of_max_le_left hN1
  have hNK : 2 * K ≤ N := le_of_max_le_right hN1
  set L := Real.log N with hLdef
  have hL2 : 2 ≤ L := le_trans (le_max_left _ _) hN2
  have hLD : 2 * D / ε ≤ L := le_trans (le_max_right _ _) hN2
  have hL0 : 0 < L := by linarith
  have hKM : K ≤ N / 2 := by omega
  have hNr : (8 : ℝ) ≤ N := by exact_mod_cast hN8
  have hcard : ((Ioc N (2 * N)).card : ℝ) = N := by
    rw [Nat.card_Ioc]; push_cast [show 2 * N - N = N by omega]; ring
  -- pointwise squares
  have hsq : ∀ n ∈ Ioc N (2 * N), (Erdos950.f n - 1) ^ 2 ≤
      3 * (A / L) ^ 2 + 3 * (K * P n K) ^ 2 + 3 * (2 / L * G n K (N / 2)) ^ 2 := by
    intro n hn
    have h := pointwise hN8 hL2 hN3 hK1 hKM hn
    have hP := P_nonneg n K
    have hG : 0 ≤ G n K (N / 2) := sum_nonneg fun _ _ => by positivity
    have hA0 : 0 ≤ A / L := by positivity
    have hB0 : 0 ≤ (K : ℝ) * P n K := by positivity
    have hC0 : 0 ≤ 2 / L * G n K (N / 2) := by positivity
    calc (Erdos950.f n - 1) ^ 2 = |Erdos950.f n - 1| ^ 2 := (sq_abs _).symm
      _ ≤ (A / L + K * P n K + 2 / L * G n K (N / 2)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h 2
      _ ≤ _ := by
          nlinarith [sq_nonneg (A / L - K * P n K), sq_nonneg (A / L - 2 / L * G n K (N / 2)),
            sq_nonneg ((K : ℝ) * P n K - 2 / L * G n K (N / 2))]
  -- the three sums
  have hP2 : ∑ n ∈ Ioc N (2 * N), ((K : ℝ) * P n K) ^ 2 ≤
      (K : ℝ) ^ 4 * (Nat.primeCounting (2 * N) : ℝ) := by
    calc ∑ n ∈ Ioc N (2 * N), ((K : ℝ) * P n K) ^ 2
        ≤ ∑ n ∈ Ioc N (2 * N), (K : ℝ) ^ 3 * P n K := by
          refine sum_le_sum fun n _ => ?_
          have hP := P_nonneg n K
          have hPK := P_le_self n K
          have : P n K * P n K ≤ K * P n K := mul_le_mul_of_nonneg_right hPK hP
          have hK2 : (0 : ℝ) ≤ (K : ℝ) ^ 2 := by positivity
          nlinarith [mul_le_mul_of_nonneg_left this hK2]
      _ = (K : ℝ) ^ 3 * ∑ n ∈ Ioc N (2 * N), P n K := by rw [mul_sum]
      _ ≤ (K : ℝ) ^ 3 * (K * (Nat.primeCounting (2 * N) : ℝ)) := by
          gcongr; exact sum_P_le (by omega)
      _ = (K : ℝ) ^ 4 * (Nat.primeCounting (2 * N) : ℝ) := by ring
  have hG2 : ∑ n ∈ Ioc N (2 * N), (2 / L * G n K (N / 2)) ^ 2 ≤ 16 * C3 * N / K := by
    have h := sum_G_sq_le C hC (N := N) (K := K) (M := N / 2) (by omega) hK1 (by omega)
    calc ∑ n ∈ Ioc N (2 * N), (2 / L * G n K (N / 2)) ^ 2
        = 4 / L ^ 2 * ∑ n ∈ Ioc N (2 * N), (G n K (N / 2)) ^ 2 := by
          rw [mul_sum]; refine sum_congr rfl fun n _ => ?_; ring
      _ ≤ 4 / L ^ 2 * (4 * C3 * N * L ^ 2 / K) := by gcongr
      _ = 16 * C3 * N / K := by field_simp; ring
  have hA2 : ∑ n ∈ Ioc N (2 * N), 3 * (A / L) ^ 2 = 3 * A ^ 2 * N / L ^ 2 := by
    rw [sum_const, nsmul_eq_mul, hcard]; field_simp
  calc ∑ n ∈ Ioc N (2 * N), (Erdos950.f n - 1) ^ 2
      ≤ ∑ n ∈ Ioc N (2 * N), (3 * (A / L) ^ 2 + 3 * (K * P n K) ^ 2 +
          3 * (2 / L * G n K (N / 2)) ^ 2) := sum_le_sum hsq
    _ = ∑ n ∈ Ioc N (2 * N), 3 * (A / L) ^ 2 +
          3 * ∑ n ∈ Ioc N (2 * N), ((K : ℝ) * P n K) ^ 2 +
          3 * ∑ n ∈ Ioc N (2 * N), (2 / L * G n K (N / 2)) ^ 2 := by
        rw [sum_add_distrib, sum_add_distrib, mul_sum, mul_sum]
    _ ≤ 3 * A ^ 2 * N / L ^ 2 + 3 * ((K : ℝ) ^ 4 * (Nat.primeCounting (2 * N) : ℝ)) +
          3 * (16 * C3 * N / K) := by
        rw [hA2]; gcongr
    _ ≤ 3 * A ^ 2 * N / L + 3 * ((K : ℝ) ^ 4 * (Cπ * N / L)) + 48 * C3 * N / K := by
        have h1 : 3 * A ^ 2 * N / L ^ 2 ≤ 3 * A ^ 2 * N / L := by
          apply div_le_div_of_nonneg_left (by positivity) hL0
          nlinarith
        have h2 : 3 * (16 * C3 * N / K) = 48 * C3 * N / K := by ring
        rw [h2]; gcongr
    _ = D * N / L + 48 * C3 * N / K := by rw [hD]; field_simp
    _ ≤ ε / 2 * N + ε / 2 * N := by
        gcongr
        · rw [div_le_iff₀ hL0]
          have : 2 * D ≤ ε * L := by rwa [div_le_iff₀ hε, mul_comm L] at hLD
          have h := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (α := ℝ) N)
          linarith
        · rw [div_le_iff₀ hKpos]
          have : 96 * C3 ≤ ε * K := by rwa [div_le_iff₀ hε, mul_comm (K : ℝ)] at hKr
          have h := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (α := ℝ) N)
          linarith
    _ = ε * N := by ring

end Erdos950Moments
