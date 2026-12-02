import Mathlib
import Theorems.MahlerCompactness.B

/-!
# Topology of `GL_n(ℝ)`, `GL_n(ℤ)` and `X = GL_n(ℝ)/GL_n(ℤ)`
-/

namespace TuriMath.MahlerCompactness.Lemmas

open Matrix Filter Topology


variable {n : ℕ}

theorem continuous_mat :
    Continuous fun g : GL (Fin n) ℝ => (g : Matrix (Fin n) (Fin n) ℝ) := Units.continuous_val

theorem continuous_invmat :
    Continuous fun g : GL (Fin n) ℝ => ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) :=
  Units.continuous_coe_inv

theorem continuous_entry (i j : Fin n) :
    Continuous fun g : GL (Fin n) ℝ => (g : Matrix (Fin n) (Fin n) ℝ) i j :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_mat)

theorem continuous_inv_entry (i j : Fin n) :
    Continuous fun g : GL (Fin n) ℝ => ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_invmat)

theorem continuous_absdet :
    Continuous fun g : GL (Fin n) ℝ => |(g : Matrix (Fin n) (Fin n) ℝ).det| :=
  continuous_abs.comp (continuous_mat.matrix_det)

/-- Elements of `GL_n(ℤ)` have integer entries, and so do their inverses. -/
theorem mem_GLZ_iff (g : GL (Fin n) ℝ) :
    g ∈ TuriMath.MahlerCompactness.B.GLZ n ↔ (∀ i j, (g : Matrix (Fin n) (Fin n) ℝ) i j ∈ Set.range ((↑) : ℤ → ℝ)) ∧
      ∀ i j, ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j ∈ Set.range ((↑) : ℤ → ℝ) := by
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨fun i j => ⟨(k : Matrix (Fin n) (Fin n) ℤ) i j, rfl⟩, fun i j => ?_⟩
    exact ⟨((k⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) i j, rfl⟩
  · rintro ⟨h1, h2⟩
    choose A hA using h1
    choose B hB using h2
    let A' : Matrix (Fin n) (Fin n) ℤ := Matrix.of A
    let B' : Matrix (Fin n) (Fin n) ℤ := Matrix.of B
    have hA' : A'.map (Int.castRingHom ℝ) = (g : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j; simp [A', hA]
    have hB' : B'.map (Int.castRingHom ℝ) = ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j; simp [B', hB]
    have hmul : ∀ (P Q : Matrix (Fin n) (Fin n) ℤ), P.map (Int.castRingHom ℝ) * Q.map (Int.castRingHom ℝ)
        = (P * Q).map (Int.castRingHom ℝ) := fun P Q => (Matrix.map_mul).symm
    have e1 : A' * B' = 1 := by
      apply Matrix.map_injective (Int.castRingHom ℝ).injective_int
      show (A' * B').map (Int.castRingHom ℝ) = (1 : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom ℝ)
      rw [← hmul, hA', hB', Matrix.map_one _ (by simp) (by simp)]
      exact_mod_cast g.mul_inv
    have e2 : B' * A' = 1 := by
      apply Matrix.map_injective (Int.castRingHom ℝ).injective_int
      show (B' * A').map (Int.castRingHom ℝ) = (1 : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom ℝ)
      rw [← hmul, hA', hB', Matrix.map_one _ (by simp) (by simp)]
      exact_mod_cast g.inv_mul
    refine ⟨⟨A', B', e1, e2⟩, ?_⟩
    apply Units.ext
    exact hA'

theorem isClosed_GLZ (n : ℕ) : IsClosed ((TuriMath.MahlerCompactness.B.GLZ n : Subgroup (GL (Fin n) ℝ)) : Set (GL (Fin n) ℝ)) := by
  have hZ : IsClosed (Set.range ((↑) : ℤ → ℝ)) := Int.isClosedEmbedding_coe_real.isClosed_range
  have : ((TuriMath.MahlerCompactness.B.GLZ n : Subgroup (GL (Fin n) ℝ)) : Set (GL (Fin n) ℝ)) =
      (⋂ i, ⋂ j, (fun g : GL (Fin n) ℝ => (g : Matrix (Fin n) (Fin n) ℝ) i j) ⁻¹' Set.range ((↑) : ℤ → ℝ)) ∩
      (⋂ i, ⋂ j, (fun g : GL (Fin n) ℝ => ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j) ⁻¹'
        Set.range ((↑) : ℤ → ℝ)) := by
    ext g
    simp only [SetLike.mem_coe, mem_GLZ_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
  rw [this]
  exact (isClosed_iInter fun i => isClosed_iInter fun j => hZ.preimage (continuous_entry i j)).inter
    (isClosed_iInter fun i => isClosed_iInter fun j => hZ.preimage (continuous_inv_entry i j))

/-- Bounded entries and determinant bounded away from `0` give a compact subset of `GL_n(ℝ)`. -/
theorem isCompact_box (R δ : ℝ) (hδ : 0 < δ) :
    IsCompact {g : GL (Fin n) ℝ | (∀ i j, |(g : Matrix (Fin n) (Fin n) ℝ) i j| ≤ R) ∧
      δ ≤ |(g : Matrix (Fin n) (Fin n) ℝ).det|} := by
  set Q : Set (Matrix (Fin n) (Fin n) ℝ) :=
    {A | (∀ i j, |A i j| ≤ R) ∧ δ ≤ |A.det|} with hQdef
  have hbox : IsCompact (Set.pi Set.univ fun i : Fin n => Set.pi Set.univ fun j : Fin n =>
      Set.Icc (-R) R) :=
    isCompact_univ_pi fun i => isCompact_univ_pi fun j => isCompact_Icc
  have hD : IsClosed {A : Matrix (Fin n) (Fin n) ℝ | δ ≤ |A.det|} :=
    isClosed_le continuous_const (continuous_abs.comp continuous_id.matrix_det)
  have hQ : IsCompact Q := by
    have heq : Q = (Set.pi Set.univ fun i : Fin n => Set.pi Set.univ fun j : Fin n =>
        Set.Icc (-R) R) ∩ {A : Matrix (Fin n) (Fin n) ℝ | δ ≤ |A.det|} := by
      ext A
      simp only [hQdef, Set.mem_setOf_eq, abs_le]
      exact ⟨fun ⟨h1, h2⟩ => ⟨fun i _ j _ => h1 i j, h2⟩,
        fun ⟨h1, h2⟩ => ⟨fun i j => h1 i (Set.mem_univ i) j (Set.mem_univ j), h2⟩⟩
    rw [heq]
    exact hbox.inter_right hD
  set φ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ × (Matrix (Fin n) (Fin n) ℝ)ᵐᵒᵖ :=
    fun A => (A, MulOpposite.op A⁻¹) with hφ
  have hφc : ContinuousOn φ Q := by
    intro A hA
    have hdet : A.det ≠ 0 := by
      have := hA.2
      intro h; rw [h] at this; simp at this; linarith
    have hinv : ContinuousAt Inv.inv A :=
      continuousAt_matrix_inv A (by
        rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet)
    exact (continuousAt_id.prodMk (MulOpposite.continuous_op.continuousAt.comp hinv)).continuousWithinAt
  have himg : IsCompact (φ '' Q) := hQ.image_of_continuousOn hφc
  rw [Units.isEmbedding_embedProduct.isCompact_iff]
  convert himg using 1
  ext ⟨A, B⟩
  constructor
  · rintro ⟨g, hg, hgeq⟩
    refine ⟨(g : Matrix (Fin n) (Fin n) ℝ), hg, ?_⟩
    rw [← hgeq]
    simp [hφ, Units.embedProduct_apply, Matrix.coe_units_inv]
  · rintro ⟨A', hA', hAeq⟩
    have hdet : A'.det ≠ 0 := by
      have := hA'.2
      intro h; rw [h] at this; simp at this; linarith
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A' hdet, hA', ?_⟩
    rw [← hAeq]
    simp [hφ, Units.embedProduct_apply, Matrix.GeneralLinearGroup.mkOfDetNeZero]

end TuriMath.MahlerCompactness.Lemmas
