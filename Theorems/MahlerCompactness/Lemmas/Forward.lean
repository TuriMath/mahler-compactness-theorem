import Mathlib
import Theorems.MahlerCompactness.B
import Theorems.MahlerCompactness.Lemmas.Topo

/-!
# Mahler, the necessity direction: relative compactness gives bounded `Δ` and a box without
nonzero lattice points.
-/

namespace TuriMath.MahlerCompactness.Lemmas

open Matrix Filter Topology
open TuriMath.MahlerCompactness.B (GLZ X latticePoint Delta)

variable {n : ℕ}

theorem GLZ_mulVec {h : GL (Fin n) ℝ} (hh : h ∈ GLZ n) (v : Fin n → ℤ) :
    ∃ u : Fin n → ℤ, (h : Matrix (Fin n) (Fin n) ℝ).mulVec (fun i => (v i : ℝ)) = fun i => (u i : ℝ) := by
  obtain ⟨k, rfl⟩ := hh
  refine ⟨(k : Matrix (Fin n) (Fin n) ℤ) *ᵥ v, ?_⟩
  funext i
  simp [Matrix.GeneralLinearGroup.map, Matrix.mulVec, dotProduct]

theorem continuous_Delta (n : ℕ) : Continuous (Delta n) := by
  exact ((QuotientGroup.isQuotientMap_mk (GLZ n)).continuous_iff (g := Delta n)).2 continuous_absdet

/-- Local box property near a point: if `w⁻¹` has entries `< M` on a set of representatives then
the box of radius `1 / (n M + 1)` contains no nonzero lattice point of the lattices there. -/
theorem local_box (g0 : GL (Fin n) ℝ) :
    ∃ t ∈ 𝓝 (QuotientGroup.mk g0 : X n), ∃ ε : ℝ, 0 < ε ∧ ∀ g : GL (Fin n) ℝ,
      (QuotientGroup.mk g : X n) ∈ t →
        ∀ v : Fin n → ℤ, (∀ i, |latticePoint g v i| < ε) → latticePoint g v = 0 := by
  set M0 : ℝ := 1 + ∑ i, ∑ j, |((g0⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j| with hM0
  have hM0pos : 0 < M0 := by
    have : 0 ≤ ∑ i, ∑ j, |((g0⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j| :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith
  set W : Set (GL (Fin n) ℝ) :=
    ⋂ i, ⋂ j, {g | |((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j| < M0} with hW
  have hWopen : IsOpen W :=
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt (continuous_abs.comp (continuous_inv_entry i j)) continuous_const
  have hg0 : g0 ∈ W := by
    simp only [hW, Set.mem_iInter, Set.mem_setOf_eq]
    intro i j
    have h1 : |((g0⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j| ≤
        ∑ j', |((g0⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j'| :=
      Finset.single_le_sum (f := fun j' => |((g0⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ j', |((g0⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j'| ≤
        ∑ i', ∑ j', |((g0⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i' j'| :=
      Finset.single_le_sum
        (f := fun i' => ∑ j', |((g0⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i' j'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    linarith
  refine ⟨(QuotientGroup.mk : GL (Fin n) ℝ → X n) '' W,
    (QuotientGroup.isOpenMap_coe W hWopen).mem_nhds ⟨g0, hg0, rfl⟩,
    1 / ((n : ℝ) * M0 + 1), by positivity, ?_⟩
  rintro g ⟨w, hwW, hwg⟩ v hv
  have hmem : w⁻¹ * g ∈ GLZ n := QuotientGroup.eq.1 hwg
  obtain ⟨u, hu⟩ := GLZ_mulVec hmem v
  have hgw : g = w * (w⁻¹ * g) := by group
  have hy : latticePoint g v = (w : Matrix (Fin n) (Fin n) ℝ).mulVec (fun i => (u i : ℝ)) := by
    rw [← hu, Matrix.mulVec_mulVec, ← Units.val_mul, ← hgw]; rfl
  have hinv : (fun i => (u i : ℝ)) =
      ((w⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).mulVec (latticePoint g v) := by
    rw [hy, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  have hu0 : u = 0 := by
    funext i
    have hbd : |(u i : ℝ)| < 1 := by
      have := congrFun hinv i
      rw [this]
      simp only [Matrix.mulVec, dotProduct]
      calc |∑ j, ((w⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j * latticePoint g v j|
          ≤ ∑ j, |((w⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j * latticePoint g v j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin n, M0 * (1 / ((n : ℝ) * M0 + 1)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            have h1 : |((w⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j| < M0 := by
              have := hwW; simp only [hW, Set.mem_iInter, Set.mem_setOf_eq] at this
              exact this i j
            exact mul_le_mul h1.le (hv j).le (abs_nonneg _) hM0pos.le
        _ < 1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [← mul_assoc, mul_one_div, div_lt_one (by positivity)]
            linarith
    have : |u i| < 1 := by exact_mod_cast hbd
    simpa using Int.abs_lt_one_iff.mp this
  rw [hy, hu0]; ext i; simp [Matrix.mulVec, dotProduct]

theorem forward (Y : Set (X n)) (hY : IsCompact (closure Y)) :
    (∃ C : ℝ, ∀ g : GL (Fin n) ℝ, (QuotientGroup.mk g : X n) ∈ Y →
          |(g : Matrix (Fin n) (Fin n) ℝ).det| ≤ C) ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ g : GL (Fin n) ℝ, (QuotientGroup.mk g : X n) ∈ Y →
          ∀ v : Fin n → ℤ, (∀ i, |latticePoint g v i| < ε) → latticePoint g v = 0) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC⟩ := hY.exists_bound_of_continuousOn (f := Delta n) (continuous_Delta n).continuousOn
    refine ⟨C, fun g hg => ?_⟩
    have := hC _ (subset_closure hg)
    simpa [Delta] using this
  · let p : Set (X n) → Prop := fun s => ∃ ε : ℝ, 0 < ε ∧ ∀ g : GL (Fin n) ℝ,
      (QuotientGroup.mk g : X n) ∈ s →
        ∀ v : Fin n → ℤ, (∀ i, |latticePoint g v i| < ε) → latticePoint g v = 0
    have key : p (closure Y) := by
      refine hY.induction_on (p := p) ⟨1, one_pos, fun g hg => absurd hg (Set.notMem_empty _)⟩
        ?_ ?_ ?_
      · rintro s t hst ⟨ε, hε, h⟩
        exact ⟨ε, hε, fun g hg => h g (hst hg)⟩
      · rintro s t ⟨ε, hε, h⟩ ⟨ε', hε', h'⟩
        refine ⟨min ε ε', lt_min hε hε', fun g hg v hv => ?_⟩
        rcases hg with hg | hg
        · exact h g hg v fun i => (hv i).trans_le (min_le_left _ _)
        · exact h' g hg v fun i => (hv i).trans_le (min_le_right _ _)
      · intro x hx
        obtain ⟨g0, rfl⟩ := QuotientGroup.mk_surjective x
        obtain ⟨t, ht, ε, hε, h⟩ := local_box g0
        exact ⟨t, mem_nhdsWithin_of_mem_nhds ht, ε, hε, h⟩
    obtain ⟨ε, hε, h⟩ := key
    exact ⟨ε, hε, fun g hg => h g (subset_closure hg)⟩

end TuriMath.MahlerCompactness.Lemmas
