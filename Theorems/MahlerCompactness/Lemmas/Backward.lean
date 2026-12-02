import Mathlib
import Theorems.MahlerCompactness.B
import Theorems.MahlerCompactness.Lemmas.Topo
import Theorems.MahlerCompactness.Lemmas.Reduce

/-!
# Mahler, the sufficiency direction: bounded `Δ` and a box without lattice points give
relative compactness.
-/

namespace TuriMath.MahlerCompactness.Lemmas

open Matrix Filter Topology
open TuriMath.MahlerCompactness (E)
open TuriMath.MahlerCompactness.B (GLZ X latticePoint)

variable {n : ℕ}

theorem latticePoint_ne_zero (g : GL (Fin n) ℝ) {v : Fin n → ℤ} (hv : v ≠ 0) :
    latticePoint g v ≠ 0 := by
  intro h
  apply hv
  have hdet : (g : Matrix (Fin n) (Fin n) ℝ).det ≠ 0 := (Matrix.isUnits_det_units g).ne_zero
  have := Matrix.eq_zero_of_mulVec_eq_zero hdet h
  ext i
  have := congrFun this i
  simpa using this

/-- From the box condition to a Euclidean-norm lower bound on nonzero lattice vectors. -/
theorem norm_ge_of_box {g : GL (Fin n) ℝ} {ε : ℝ}
    (h : ∀ v : Fin n → ℤ, (∀ i, |latticePoint g v i| < ε) → latticePoint g v = 0)
    {v : Fin n → ℤ} (hv : v ≠ 0) :
    ε ≤ ‖(WithLp.toLp 2 ((g : Matrix (Fin n) (Fin n) ℝ).mulVec fun i => (v i : ℝ)) : E n)‖ := by
  by_contra hlt
  push Not at hlt
  apply latticePoint_ne_zero g hv
  apply h
  intro i
  calc |latticePoint g v i|
      = ‖(WithLp.toLp 2 ((g : Matrix (Fin n) (Fin n) ℝ).mulVec fun i => (v i : ℝ)) : E n) i‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ _ := PiLp.norm_apply_le _ _
    _ < ε := hlt

theorem backward (Y : Set (X n))
    (hC : ∃ C : ℝ, ∀ g : GL (Fin n) ℝ, (QuotientGroup.mk g : X n) ∈ Y →
          |(g : Matrix (Fin n) (Fin n) ℝ).det| ≤ C)
    (hε : ∃ ε : ℝ, 0 < ε ∧ ∀ g : GL (Fin n) ℝ, (QuotientGroup.mk g : X n) ∈ Y →
          ∀ v : Fin n → ℤ, (∀ i, |latticePoint g v i| < ε) → latticePoint g v = 0) :
    IsCompact (closure Y) := by
  obtain ⟨C0, hC0⟩ := hC
  obtain ⟨ε, hε0, hεY⟩ := hε
  set C := max C0 1 with hCdef
  have hCpos : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨R, δ, hδ, hred⟩ := reduce n hCpos hε0
  set K := {g : GL (Fin n) ℝ | (∀ i j, |(g : Matrix (Fin n) (Fin n) ℝ) i j| ≤ R) ∧
      δ ≤ |(g : Matrix (Fin n) (Fin n) ℝ).det|} with hK
  have hKc : IsCompact K := isCompact_box R δ hδ
  have hπK : IsCompact ((QuotientGroup.mk : GL (Fin n) ℝ → X n) '' K) :=
    hKc.image QuotientGroup.continuous_mk
  haveI : IsClosed ((GLZ n : Subgroup (GL (Fin n) ℝ)) : Set (GL (Fin n) ℝ)) := isClosed_GLZ n
  have hYsub : Y ⊆ (QuotientGroup.mk : GL (Fin n) ℝ → X n) '' K := by
    intro Λ hΛ
    induction Λ using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨U, hU, hUR, hUδ⟩ := hred g ((hC0 g hΛ).trans (le_max_left _ _))
        (fun v hv => norm_ge_of_box (hεY g hΛ) hv)
      let h : GL (Fin n) ℝ := Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ)
        (Matrix.GeneralLinearGroup.mk'' U hU)
      have hh : h ∈ GLZ n := ⟨_, rfl⟩
      have hval : (h : Matrix (Fin n) (Fin n) ℝ) = U.map (Int.castRingHom ℝ) := rfl
      refine ⟨g * h, ⟨?_, ?_⟩, QuotientGroup.mk_mul_of_mem g hh⟩
      · intro i j; rw [Units.val_mul, ← hval] at *; exact hUR i j
      · rw [Units.val_mul, Matrix.det_mul, abs_mul, B.abs_det_GLZ h hh, mul_one]; exact hUδ
  exact hπK.of_isClosed_subset isClosed_closure (closure_minimal hYsub hπK.isClosed)

end TuriMath.MahlerCompactness.Lemmas
