import Mathlib

/-!
# Basic facts on Euclidean balls (adapted from TuriMath/minkowski-hlawka-theorem, Lemmas/Reduction)
-/

abbrev TuriMath.MahlerCompactness.E (n : ℕ) := EuclideanSpace ℝ (Fin n)

namespace TuriMath.MahlerCompactness.Lemmas

open MeasureTheory
open TuriMath.MahlerCompactness (E)

/-- Volume of a Euclidean ball scales as `r ^ n`. -/
theorem volume_ball_eq {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    (volume (Metric.ball (0 : E n) r)).toReal =
      r ^ n * (volume (Metric.ball (0 : E n) 1)).toReal := by
  have : Nontrivial (E n) := by
    rw [← Module.finrank_pos_iff (R := ℝ)]; rw [finrank_euclideanSpace_fin]; omega
  rw [Measure.addHaar_ball volume (0 : E n) hr, ENNReal.toReal_mul, finrank_euclideanSpace_fin,
    ENNReal.toReal_ofReal (by positivity)]

/-- The unit ball has positive finite volume. -/
theorem unitBall_volume_pos (n : ℕ) : 0 < (volume (Metric.ball (0 : E n) 1)).toReal :=
  ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

/-- Volume of balls is monotone in the radius (as a real number). -/
theorem volume_ball_mono (n : ℕ) {r s : ℝ} (h : r ≤ s) :
    (volume (Metric.ball (0 : E n) r)).toReal ≤ (volume (Metric.ball (0 : E n) s)).toReal :=
  ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (Metric.ball_subset_ball h))

end TuriMath.MahlerCompactness.Lemmas
