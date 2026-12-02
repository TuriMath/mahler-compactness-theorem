import Mathlib
import Theorems.MahlerCompactness.Lemmas.Generators

/-!
# Bounded bases of covolume-one lattices with a minimum

`exists_bounded_basis`: covolume-1 lattices in `ℝⁿ` whose nonzero vectors all have norm `≥ r`
have `n` lattice vectors, of norm `≤ R(n, r)`, with determinant `±1`. Proved by contradiction from
`bounded_generators` (a convergent subsequence of generating tuples).
-/

namespace TuriMath.MahlerCompactness.Lemmas

open Filter Topology
open TuriMath.MahlerCompactness (E)

theorem exists_bounded_basis (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ R : ℝ, ∀ (L : Submodule ℤ (E n)) [DiscreteTopology L] [IsZLattice ℝ L],
      ZLattice.covolume L = 1 → (∀ v ∈ L, v ≠ 0 → r ≤ ‖v‖) →
      ∃ ℓ : Fin n → E n, (∀ i, ℓ i ∈ L) ∧ |detE ℓ| = 1 ∧ ∀ i, ‖ℓ i‖ ≤ R := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, fun L _ _ _ _ => ⟨fun i => i.elim0, fun i => i.elim0, ?_, fun i => i.elim0⟩⟩
    simp [detE_eq]
  by_contra hcon
  push Not at hcon
  choose L hD hZ hcov hmin hbad using fun k : ℕ => hcon (k : ℝ)
  obtain ⟨ψ, ℓ, ℓ', hψ, hspan, hlim⟩ := bounded_generators hn hr L hcov hmin
  obtain ⟨B, hB⟩ := (hlim.norm).bddAbove_range
  have hdet : ∀ m, |detE (ℓ m)| = 1 := by
    intro m
    have hspanR : Submodule.span ℝ (Set.range (ℓ m)) = ⊤ := by
      rw [← Submodule.span_span_of_tower ℤ ℝ, hspan m]
      exact IsZLattice.span_top
    have hli : LinearIndependent ℝ (ℓ m) :=
      linearIndependent_of_top_le_span_of_card_eq_finrank hspanR.ge (by simp)
    have := covolume_span (basisOf hli)
    rw [coe_basisOf hli, hspan m, hcov] at this
    exact this.symm
  have hmem : ∀ m i, ℓ m i ∈ L (ψ m) := fun m i => by
    rw [← hspan m]; exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, B < (ψ m : ℝ) := by
    obtain ⟨k, hk⟩ := exists_nat_gt B
    refine ⟨k, hk.trans_le ?_⟩
    exact_mod_cast hψ.id_le k
  obtain ⟨i, hi⟩ := hbad (ψ m) (ℓ m) (hmem m) (hdet m)
  have h1 : ‖ℓ m i‖ ≤ ‖ℓ m‖ := norm_le_pi_norm (ℓ m) i
  have h2 : ‖ℓ m‖ ≤ B := hB ⟨m, rfl⟩
  linarith

end TuriMath.MahlerCompactness.Lemmas
