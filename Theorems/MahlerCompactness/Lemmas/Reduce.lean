import Mathlib
import Theorems.MahlerCompactness.Lemmas.Bases
import Theorems.MahlerCompactness.Lemmas.Cols

/-!
# Reduction: a lattice of bounded covolume with a minimum has a bounded basis
-/

namespace TuriMath.MahlerCompactness.Lemmas

open TuriMath.MahlerCompactness (E)

variable {n : ℕ}

theorem reduce (n : ℕ) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ R δ : ℝ, 0 < δ ∧ ∀ g : GL (Fin n) ℝ, |(g : Matrix (Fin n) (Fin n) ℝ).det| ≤ C →
      (∀ v : Fin n → ℤ, v ≠ 0 →
        ε ≤ ‖(WithLp.toLp 2 ((g : Matrix (Fin n) (Fin n) ℝ).mulVec fun i => (v i : ℝ)) : E n)‖) →
      ∃ U : Matrix (Fin n) (Fin n) ℤ, IsUnit U.det ∧
        (∀ i j, |((g : Matrix (Fin n) (Fin n) ℝ) * U.map (Int.castRingHom ℝ)) i j| ≤ R) ∧
        δ ≤ |(g : Matrix (Fin n) (Fin n) ℝ).det| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, 1, one_pos, fun g _ _ => ⟨1, by simp, fun i => i.elim0, by simp⟩⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hCn : 0 < C ^ ((1 : ℝ) / n) := Real.rpow_pos_of_pos hC _
  obtain ⟨R', hR'⟩ := exists_bounded_basis n (r := (C ^ ((1 : ℝ) / n))⁻¹ * ε)
    (mul_pos (inv_pos.2 hCn) hε)
  set R'' : ℝ := max R' 1 with hR''
  have hR''pos : 0 < R'' := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨C ^ ((1 : ℝ) / n) * R'', (ε / R'') ^ n, pow_pos (div_pos hε hR''pos) _, ?_⟩
  intro g hd hmin
  set M : Matrix (Fin n) (Fin n) ℝ := (g : Matrix (Fin n) (Fin n) ℝ) with hM
  have hdet0 : M.det ≠ 0 := (Matrix.isUnits_det_units g).ne_zero
  set d : ℝ := |M.det| with hdd
  have hd0 : 0 < d := abs_pos.2 hdet0
  set t : ℝ := d ^ ((1 : ℝ) / n) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hd0 _
  have htn : t ^ n = d := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hd0.le]
    field_simp
    simp
  have htC : t ≤ C ^ ((1 : ℝ) / n) :=
    Real.rpow_le_rpow hd0.le hd (by positivity)
  set Ms : Matrix (Fin n) (Fin n) ℝ := t⁻¹ • M with hMs
  have hdetMs : |Ms.det| = 1 := by
    rw [hMs, Matrix.det_smul, Fintype.card_fin, abs_mul, abs_pow, abs_inv, abs_of_pos ht0,
      ← hdd, ← htn, ← mul_pow, inv_mul_cancel₀ ht0.ne', one_pow]
  have hdetMs0 : detE (colE Ms) ≠ 0 := by
    rw [detE_colE]; intro h; rw [h] at hdetMs; simp at hdetMs
  obtain ⟨hli, -⟩ := linearIndependent_span_top_of_detE hdetMs0
  let b := basisOf hli
  have hb : ⇑b = colE Ms := coe_basisOf hli
  set L : Submodule ℤ (E n) := Submodule.span ℤ (Set.range b) with hL
  have hcov : ZLattice.covolume L = 1 := by
    rw [hL, covolume_span, hb, detE_colE, hdetMs]
  -- vectors of `L` are `t⁻¹ • M z`
  have hLmem : ∀ v ∈ L, ∃ z : Fin n → ℤ, v = t⁻¹ • (WithLp.toLp 2 (M.mulVec fun i => (z i : ℝ)) : E n) := by
    intro v hv
    obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hv
    refine ⟨z, ?_⟩
    rw [← hz, hb]
    have : ∀ j, z j • colE Ms j = t⁻¹ • (z j • colE M j) := by
      intro j; rw [colE_smul, smul_comm]
    simp_rw [this, ← Finset.smul_sum, sum_zsmul_colE]
  have hLmin : ∀ v ∈ L, v ≠ 0 → (C ^ ((1 : ℝ) / n))⁻¹ * ε ≤ ‖v‖ := by
    intro v hv hv0
    obtain ⟨z, rfl⟩ := hLmem v hv
    have hz : z ≠ 0 := by
      rintro rfl; apply hv0; ext i; simp [Matrix.mulVec, dotProduct]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht0)]
    exact mul_le_mul (inv_anti₀ ht0 htC) (hmin z hz) hε.le (inv_pos.2 ht0).le
  obtain ⟨ℓ, hℓL, hℓdet, hℓR⟩ := hR' L hcov hLmin
  choose z hz using fun j => hLmem _ (hℓL j)
  set U : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => z j i with hU
  have hUR : U.map (Int.castRingHom ℝ) = Matrix.of fun i j => ((z j i : ℤ) : ℝ) := by
    ext i j; simp [hU]
  -- ℓ = t⁻¹ • M * U
  have hℓM : ∀ i j, (ℓ j) i = t⁻¹ * (M * U.map (Int.castRingHom ℝ)) i j := by
    intro i j
    have := congrArg (fun w : E n => w i) (hz j)
    simp only [PiLp.smul_apply, smul_eq_mul] at this
    rw [this, hUR, Matrix.mul_apply]
    simp [Matrix.mulVec, dotProduct]
  have hℓmat : (Matrix.of fun i j => (ℓ j) i) = Ms * U.map (Int.castRingHom ℝ) := by
    ext i j
    rw [Matrix.of_apply, hℓM, hMs, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  have hdetU : |((U.det : ℤ) : ℝ)| = 1 := by
    have h1 : |detE ℓ| = |Ms.det| * |((U.det : ℤ) : ℝ)| := by
      rw [detE_eq, hℓmat, Matrix.det_mul, abs_mul]
      congr 2
      exact ((Int.castRingHom ℝ).map_det U).symm
    rw [hℓdet, hdetMs, one_mul] at h1
    exact h1.symm
  have hUunit : IsUnit U.det := by
    have : |U.det| = 1 := by exact_mod_cast hdetU
    exact Int.isUnit_iff.2 ((abs_eq zero_le_one).1 this)
  refine ⟨U, hUunit, ?_, ?_⟩
  · intro i j
    have h1 : (M * U.map (Int.castRingHom ℝ)) i j = t * (ℓ j) i := by
      rw [hℓM]; field_simp
    rw [h1, abs_mul, abs_of_pos ht0]
    have h2 : |(ℓ j) i| ≤ R'' :=
      calc |(ℓ j) i| = ‖(ℓ j) i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖ℓ j‖ := PiLp.norm_apply_le _ _
        _ ≤ R'' := (hℓR j).trans (le_max_left _ _)
    exact mul_le_mul htC h2 (abs_nonneg _) hCn.le
  · -- lower bound on the determinant from a nonzero column
    have hj : ∃ j : Fin n, True := ⟨⟨0, hn⟩, trivial⟩
    obtain ⟨j, -⟩ := hj
    have hw : (fun i => U i j) ≠ 0 := by
      intro h0
      have : ℓ j = 0 := by
        rw [hz j]
        have : (fun i => ((z j i : ℤ) : ℝ)) = 0 := by
          ext i; have := congrFun h0 i; simp [hU] at this; simp [this]
        rw [this]; ext i; simp
      have h3 : detE ℓ = 0 := by
        rw [detE_eq]
        exact Matrix.det_eq_zero_of_column_eq_zero j fun i => by simp [this]
      rw [h3] at hℓdet; simp at hℓdet
    have h4 := hmin (fun i => U i j) hw
    have h5 : (WithLp.toLp 2 (M.mulVec fun i => ((U i j : ℤ) : ℝ)) : E n) = t • ℓ j := by
      ext i
      have := hℓM i j
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [this, Matrix.mul_apply]
      field_simp
      simp [Matrix.mulVec, dotProduct, hUR]
    rw [h5, norm_smul, Real.norm_eq_abs, abs_of_pos ht0] at h4
    have h6 : ε ≤ t * R'' :=
      h4.trans (mul_le_mul_of_nonneg_left ((hℓR j).trans (le_max_left _ _)) ht0.le)
    have h7 : ε / R'' ≤ t := by rwa [div_le_iff₀ hR''pos]
    calc (ε / R'') ^ n ≤ t ^ n := pow_le_pow_left₀ (div_pos hε hR''pos).le h7 n
      _ = d := htn

end TuriMath.MahlerCompactness.Lemmas
