import Theorems.MahlerCompactness.A
import Theorems.MahlerCompactness.B

/-!
# Mahler's compactness theorem: A ↔ B (Euler)

Matches the two statements part by part: the spaces `X n` agree (the subgroups `GLZ` have the same
definition), "Δ bounded on Y" ↔ "bounded over representatives", and "some neighbourhood of 0"
↔ "some sup-norm box" (via `Metric.mem_nhds_iff`), with `lattice Λ` unfolded on representatives.
Neither statement is proved on its own here.
-/

namespace TuriMath.MahlerCompactness

open Filter Topology

lemma GLZ_eq (n : ℕ) : A.GLZ n = B.GLZ n := rfl

lemma bdd_iff (n : ℕ) (Y : Set (A.X n)) :
    Bornology.IsBounded (A.Δ '' Y) ↔
      ∃ C : ℝ, ∀ g : GL (Fin n) ℝ, (QuotientGroup.mk g : A.X n) ∈ Y →
          |(g : Matrix (Fin n) (Fin n) ℝ).det| ≤ C := by
  rw [isBounded_iff_forall_norm_le]
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨C, fun g hg => by simpa [A.Δ] using hC _ ⟨_, hg, rfl⟩⟩
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    rintro _ ⟨Λ, hΛ, rfl⟩
    induction Λ using QuotientGroup.induction_on with
    | H g => simpa [A.Δ] using hC g hΛ

lemma nbhd_iff (n : ℕ) (Y : Set (A.X n)) :
    (∃ N ∈ 𝓝 (0 : Fin n → ℝ), ∀ Λ ∈ Y, ∀ x ∈ A.lattice Λ, x ∈ N → x = 0) ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ g : GL (Fin n) ℝ, (QuotientGroup.mk g : A.X n) ∈ Y →
          ∀ v : Fin n → ℤ, (∀ i, |B.latticePoint g v i| < ε) → B.latticePoint g v = 0 := by
  constructor
  · rintro ⟨N, hN, h⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hN
    refine ⟨ε, hε, fun g hg v hv => ?_⟩
    refine h _ hg (B.latticePoint g v) ⟨v, rfl⟩ (hball ?_)
    rw [mem_ball_zero_iff, pi_norm_lt_iff hε]
    simpa using hv
  · rintro ⟨ε, hε, h⟩
    refine ⟨Metric.ball 0 ε, Metric.ball_mem_nhds _ hε, fun Λ hΛ x hx hxN => ?_⟩
    induction Λ using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨v, rfl⟩ := hx
      rw [mem_ball_zero_iff, pi_norm_lt_iff hε] at hxN
      exact h g hΛ v (fun i => by simpa [B.latticePoint] using hxN i)

/-- Statement A and statement B are equivalent. -/
theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro h n Y
    exact (h n Y).trans (and_congr (bdd_iff n Y) (nbhd_iff n Y))
  · intro h n Y
    exact (h n Y).trans (and_congr (bdd_iff n Y) (nbhd_iff n Y)).symm

end TuriMath.MahlerCompactness
