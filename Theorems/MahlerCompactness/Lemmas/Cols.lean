import Mathlib
import Theorems.MahlerCompactness.Lemmas.SelLimit

/-! # Columns of a real matrix as vectors of `E n` -/

namespace TuriMath.MahlerCompactness.Lemmas

open TuriMath.MahlerCompactness (E)

variable {n : ℕ}

/-- The `j`-th column of `M`, as a vector of Euclidean space. -/
def colE (M : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : E n := WithLp.toLp 2 (fun i => M i j)

theorem colE_apply (M : Matrix (Fin n) (Fin n) ℝ) (j i : Fin n) : (colE M j) i = M i j := rfl

theorem detE_colE (M : Matrix (Fin n) (Fin n) ℝ) : detE (colE M) = M.det := by
  rw [detE_eq]; rfl

theorem sum_zsmul_colE (M : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℤ) :
    ∑ j, z j • colE M j = WithLp.toLp 2 (M.mulVec fun i => (z i : ℝ)) := by
  ext i
  simp [colE, Matrix.mulVec, dotProduct, mul_comm]

theorem colE_smul (s : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    colE (s • M) j = s • colE M j := by
  ext i; simp [colE]

end TuriMath.MahlerCompactness.Lemmas
