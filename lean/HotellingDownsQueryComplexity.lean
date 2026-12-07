import Mathlib

/-! Rational certificates for the inequalities in the accompanying paper.
The geometric, measure-theoretic and oracle arguments appear in the manuscript.
All masses, locations and bounds in the lemmas below are exact rationals. -/

namespace HotellingDownsQueryComplexity

/-- With n interior atoms there are n + 1 candidates. The endpoints each
weigh at least r + t and every interior atom weighs at least r. -/
theorem vacancy_bound (n : ℕ) (w : Fin n → ℚ) (left right t r : ℚ)
    (unit_mass : left + right + ∑ i, w i = 1)
    (left_bound : r + t ≤ left) (right_bound : r + t ≤ right)
    (interior : ∀ i, r ≤ w i) (least : r ≤ t) :
    r ≤ 1 / ((n : ℚ) + 1 + 3) := by
  have sum_bound : (n : ℚ) * r ≤ ∑ i, w i := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => interior i))
  apply (le_div_iff₀ (by positivity)).2
  linarith only [unit_mass, left_bound, right_bound, least, sum_bound]

/-- In the alternating construction all m - 1 interior weights are equal.
Two endpoint weights and these interior weights normalize to one. -/
theorem extremal_weights (m : ℕ) (hm : 3 ≤ m) :
    2 * (2 / ((m : ℚ) + 3)) +
      ((m : ℚ) - 1) * (1 / ((m : ℚ) + 3)) = 1 ∧
    2 / ((m : ℚ) + 3) - 1 / ((m : ℚ) + 3) = 1 / ((m : ℚ) + 3) ∧
    0 < ((m : ℚ) - 1) := by
  have hm' : (3 : ℚ) ≤ m := by exact_mod_cast hm
  refine ⟨?_, ?_, by linarith⟩
  · field_simp
    ring
  · ring

/-- The displacement toward a vacancy of the far neighbor beats its near
neighbor and stays within the gap protecting its old atom. -/
theorem alternating_move :
    (7 : ℚ) - 4 < 7 / 2 ∧ (7 : ℚ) / 2 < 4 ∧ (7 : ℚ) + 4 - 7 / 2 ≥ 4 := by
  norm_num

/-- Losing half of both atoms at the common threshold never beats taking
the heavier atom. -/
theorem simultaneous_tie (a b : ℚ) : (a + b) / 2 ≤ max a b := by
  linarith [le_max_left a b, le_max_right a b]

/-- Guard constraints for the off-support profile around the candidate at 13. -/
theorem guard_intervals (z : ℚ) :
    ¬ (z ≤ 8 ∧ 9 ≤ z) ∧ ¬ (18 ≤ z ∧ z ≤ 17) := by
  constructor <;> rintro ⟨h₁, h₂⟩ <;> linarith

/-- Subtracting two CDF counts doubles the midpoint-quantile endpoint error. -/
theorem interval_discrepancy (K L R Lq Rq : ℚ)
    (hl : |Lq - L| ≤ (1 / K) / 2) (hr : |Rq - R| ≤ (1 / K) / 2) :
    |(Rq - Lq) - (R - L)| ≤ 1 / K := by
  rw [abs_le] at hl hr ⊢
  constructor <;> linarith [hl.1, hl.2, hr.1, hr.2]

/-- A legal move and the incumbent payoff each incur at most 1/K error. -/
theorem gain_transfer (K u v uq vq : ℚ)
    (hu : |uq - u| ≤ 1 / K) (hv : |vq - v| ≤ 1 / K) :
    |(vq - uq) - (v - u)| ≤ 2 / K := by
  simp only [div_eq_mul_inv, one_mul] at hu hv ⊢
  rw [abs_le] at hu hv ⊢
  constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]

/-- Surrogate optimality and the uniform regret bound compare its minimizer
to *every* feasible competitor, including when the true infimum is unattained. -/
theorem quantile_transfer {Profile : Type*} (K : ℚ)
    (r rq : Profile → ℚ) (s : Profile)
    (error : ∀ p, |rq p - r p| ≤ 2 / K) (optimal : ∀ p, rq s ≤ rq p)
    (p : Profile) : r s ≤ r p + 4 / K := by
  simp only [div_eq_mul_inv] at error ⊢
  linarith [(abs_le.mp (error s)).1, (abs_le.mp (error p)).2, optimal p]

theorem promise_threshold (K ε : ℚ) (hK : 0 < K) (budget : 4 < ε * K) :
    2 / K < ε / 2 ∧ ε / 2 < ε - 2 / K := by
  have h : 2 / K < ε / 2 := (div_lt_iff₀ hK).2 (by linarith)
  exact ⟨h, by linarith⟩

/-- Two exterior gaps of width at most 4ε each, with density at most 3/2. -/
theorem uncovered_mass (a b c d ε missing : ℚ)
    (hl : (b - a) / 4 ≤ ε) (hr : (d - c) / 4 ≤ ε)
    (area : missing ≤ 3 / 2 * ((b - a) + (d - c))) :
    b - a ≤ 4 * ε ∧ d - c ≤ 4 * ε ∧ missing ≤ 12 * ε := by
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Apply by permutation to each of the four one-sided entrant masses. -/
theorem quarter_mass (ε A B C D : ℚ) (total : 1 - 12 * ε ≤ A + B + C + D)
    (hB : B ≤ 1 / 4 + ε) (hC : C ≤ 1 / 4 + ε) (hD : D ≤ 1 / 4 + ε) :
    1 / 4 - 15 * ε ≤ A := by linarith

/-- Inverse CDF lower slope 1/2 and the extreme-pair gap give a 34ε
coordinate margin. Reflection gives the right-hand version. -/
theorem quartile_location (a b q mass ε : ℚ) (he : 0 ≤ ε)
    (low : 1 / 4 - 15 * ε ≤ mass) (high : mass ≤ 1 / 4 + ε)
    (slope : |a - q| / 2 ≤ |mass - 1 / 4|)
    (sorted : a ≤ b) (gap : b - a ≤ 4 * ε) : |b - q| ≤ 34 * ε := by
  have mass_error : |mass - 1 / 4| ≤ 15 * ε := abs_le.mpr ⟨by linarith, by linarith⟩
  have disp : |a - q| ≤ 30 * ε := by linarith
  rw [abs_le] at disp ⊢
  constructor <;> linarith [disp.1, disp.2]

/-- Stability puts the proposed entrant strictly between the middle two sites. -/
theorem inside_gap (b c z ε : ℚ) (small : 34 * ε < 1 / 8)
    (hb : |b - 1 / 4| ≤ 34 * ε) (hc : |c - 3 / 4| ≤ 34 * ε)
    (zl : 3 / 8 ≤ z) (zr : z ≤ 1 / 2) : b < z ∧ z < c := by
  constructor <;> linarith [(abs_le.mp hb).2, (abs_le.mp hc).1]

/-- Each boundary shifts by half the coordinate error. With density cap
3/2 this leaves a strictly profitable deviation when the deficit exceeds 52ε. -/
theorem entry_margin (B ε leftShift rightShift payoff incumbent : ℚ)
    (hl : leftShift ≤ 34 * ε / 2) (hr : rightShift ≤ 34 * ε / 2)
    (mass : 1 / 4 + B - 3 / 2 * (leftShift + rightShift) ≤ payoff)
    (cheap : incumbent ≤ 1 / 4) (deficit : 52 * ε < B) :
    B - 51 * ε ≤ payoff - incumbent ∧ ε < payoff - incumbent := by
  constructor <;> linarith

theorem tent_scales (K : ℚ) (hK : 1 ≤ K) :
    (1 / (16 * K)) / 8 = 64 * (1 / (8192 * K)) ∧
    34 * (1 / (8192 * K)) < 1 / 8 := by
  have pos : 0 < 8192 * K := by linarith
  constructor
  · ring
  · rw [mul_one_div, div_lt_iff₀ pos]
    linarith

theorem rational_witness :
    2 * (11 / 32 : ℚ) - 1 / 4 = 7 / 16 ∧
    (19 / 32 : ℚ) - (11 / 32 - 1 / 128) = 33 / 128 ∧
    (33 / 128 : ℚ) - 1 / 4 = 1 / 128 ∧
    (1 / 8192 : ℚ) - 51 / 524288 = 13 / 524288 ∧
    (1 / 524288 : ℚ) < 13 / 524288 := by
  norm_num

#print axioms vacancy_bound
#print axioms extremal_weights
#print axioms alternating_move
#print axioms simultaneous_tie
#print axioms guard_intervals
#print axioms interval_discrepancy
#print axioms gain_transfer
#print axioms quantile_transfer
#print axioms promise_threshold
#print axioms uncovered_mass
#print axioms quarter_mass
#print axioms quartile_location
#print axioms inside_gap
#print axioms entry_margin
#print axioms tent_scales
#print axioms rational_witness

end HotellingDownsQueryComplexity
