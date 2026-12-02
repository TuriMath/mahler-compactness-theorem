import Mathlib

/-!
# Mahler's compactness theorem: statement A (Noether)

Source: Wikipedia, "Mahler's compactness theorem" (quoted in TuriMath/mahler-compactness-theorem#1).
-/

namespace TuriMath.MahlerCompactness.A

open Matrix Filter Topology

/-- The subgroup `GL_n(ℤ)` of `GL_n(ℝ)`: the image of integer invertible matrices under the
entrywise cast `ℤ → ℝ`. -/
def GLZ (n : ℕ) : Subgroup (GL (Fin n) ℝ) :=
  (GeneralLinearGroup.map (n := Fin n) (Int.castRingHom ℝ)).range

/-- The space `X = GL_n(ℝ)/GL_n(ℤ)` of left cosets `g GL_n(ℤ)`, with the quotient topology
(Mathlib's `QuotientGroup` topology; `GL_n(ℝ)` carries the topology of `Units`, i.e. from the
entries of `g` and `g⁻¹`, which is the usual one). -/
abbrev X (n : ℕ) : Type := GL (Fin n) ℝ ⧸ GLZ n

/-- A matrix in `GL_n(ℤ)` has determinant `1` or `-1`, so `|det|` is constant on cosets. -/
lemma abs_det_eq_one_of_mem {n : ℕ} {h : GL (Fin n) ℝ} (hh : h ∈ GLZ n) :
    |(h : Matrix (Fin n) (Fin n) ℝ).det| = 1 := by
  obtain ⟨k, rfl⟩ := hh
  have hk : (k : Matrix (Fin n) (Fin n) ℤ).det = 1 ∨ (k : Matrix (Fin n) (Fin n) ℤ).det = -1 :=
    Int.isUnit_iff.mp (Matrix.isUnits_det_units k)
  have : ((GeneralLinearGroup.map (Int.castRingHom ℝ) k : GL (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ).det = ((k : Matrix (Fin n) (Fin n) ℤ).det : ℝ) := by
    rw [show ((GeneralLinearGroup.map (Int.castRingHom ℝ) k : GL (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ) = (k : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom ℝ) from rfl]
    exact (RingHom.map_det (Int.castRingHom ℝ) _).symm
  rw [this]
  rcases hk with hk | hk <;> simp [hk]

/-- `Δ : X → ℝ`, `Δ(g GL_n(ℤ)) = |det g|`, well defined by `abs_det_eq_one_of_mem`. -/
noncomputable def Δ {n : ℕ} : X n → ℝ :=
  Quotient.lift (fun g : GL (Fin n) ℝ => |(g : Matrix (Fin n) (Fin n) ℝ).det|) (by
    intro g g' hgg'
    have hmem : g⁻¹ * g' ∈ GLZ n := QuotientGroup.leftRel_apply.mp hgg'
    have hg' : g' = g * (g⁻¹ * g') := by group
    rw [hg', Units.val_mul, Matrix.det_mul, abs_mul, abs_det_eq_one_of_mem hmem, mul_one])

/-- The lattice `g ℤⁿ ⊂ ℝⁿ` spanned by the columns of `g`: all `g v` with `v` an integer vector. -/
def latticeOf {n : ℕ} (g : GL (Fin n) ℝ) : Set (Fin n → ℝ) :=
  {x | ∃ v : Fin n → ℤ, x = (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ (fun i => (v i : ℝ))}

/-- Right multiplication by `h ∈ GL_n(ℤ)` maps `ℤⁿ` into `ℤⁿ`, so `g h ℤⁿ ⊆ g ℤⁿ`. -/
lemma latticeOf_mul_subset {n : ℕ} (g : GL (Fin n) ℝ) {h : GL (Fin n) ℝ} (hh : h ∈ GLZ n) :
    latticeOf (g * h) ⊆ latticeOf g := by
  obtain ⟨k, rfl⟩ := hh
  rintro x ⟨v, rfl⟩
  refine ⟨(k : Matrix (Fin n) (Fin n) ℤ) *ᵥ v, ?_⟩
  rw [Units.val_mul, ← Matrix.mulVec_mulVec]
  congr 1
  ext i
  simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
  rfl

/-- The lattice `Λ ⊂ ℝⁿ` attached to a point of `X`; independent of the representative. -/
def lattice {n : ℕ} : X n → Set (Fin n → ℝ) :=
  Quotient.lift (fun g : GL (Fin n) ℝ => latticeOf g) (by
    intro g g' hgg'
    have hmem : g⁻¹ * g' ∈ GLZ n := QuotientGroup.leftRel_apply.mp hgg'
    apply Set.Subset.antisymm
    · have := latticeOf_mul_subset g' (inv_mem hmem)
      simpa using this
    · have := latticeOf_mul_subset g hmem
      simpa using this)

/-- **Mahler's compactness theorem.**

Source ↦ Lean, line by line:
* "Let X be the space GL_n(ℝ)/GL_n(ℤ) … with its quotient topology" ↦ `X n`
  (`GL (Fin n) ℝ ⧸ GLZ n`, quotient topology), for every `n : ℕ`.
* "well-defined function Δ on X … absolute value of the determinant" ↦ `Δ`, `Δ ⟦g⟧ = |det g|`.
* "a subset Y of X" ↦ `∀ Y : Set (X n)`.
* "is relatively compact" ↦ `IsCompact (closure Y)` (closure taken in `X n`).
* "if and only if" ↦ `↔`.
* "Δ is bounded on Y" ↦ `Bornology.IsBounded (Δ '' Y)`.
* "there is a neighbourhood N of 0 in ℝⁿ" ↦ `∃ N ∈ 𝓝 (0 : Fin n → ℝ)`
  (`Fin n → ℝ` has the product topology = usual topology of ℝⁿ).
* "for all Λ in Y" ↦ `∀ Λ ∈ Y`.
* "the only lattice point of Λ in N is 0 itself" ↦ `∀ x ∈ lattice Λ, x ∈ N → x = 0`
  (`lattice Λ = g ℤⁿ`, the integer combinations of the columns of a representative `g`).
-/
def Statement : Prop :=
  ∀ (n : ℕ) (Y : Set (X n)),
    IsCompact (closure Y) ↔
      (Bornology.IsBounded (Δ '' Y) ∧
        ∃ N ∈ 𝓝 (0 : Fin n → ℝ), ∀ Λ ∈ Y, ∀ x ∈ lattice Λ, x ∈ N → x = 0)

/-! ## Sanity section

`Statement` has no hypotheses beyond the dimension `n` and the subset `Y`. The checks below
confirm that the auxiliary definitions compute what the source says. -/

/-- `Δ` of a coset is `|det|` of any representative. -/
example (n : ℕ) (g : GL (Fin n) ℝ) :
    Δ (QuotientGroup.mk g : X n) = |(g : Matrix (Fin n) (Fin n) ℝ).det| := rfl

/-- The standard lattice `ℤⁿ` (coset of the identity) has `Δ = 1`. -/
example (n : ℕ) : Δ (QuotientGroup.mk 1 : X n) = 1 := by
  simp [Δ, QuotientGroup.mk]

/-- The lattice of the identity coset is `ℤⁿ`. -/
example (n : ℕ) :
    lattice (QuotientGroup.mk 1 : X n) = {x | ∃ v : Fin n → ℤ, x = fun i => (v i : ℝ)} := by
  ext x
  simp [lattice, latticeOf, QuotientGroup.mk]

/-- `0` is always a lattice point, so the condition "only lattice point in `N` is `0`" is
non-vacuous: `0 ∈ lattice Λ`. -/
example (n : ℕ) (Λ : X n) : (0 : Fin n → ℝ) ∈ lattice Λ := by
  induction Λ using QuotientGroup.induction_on with
  | H g => exact ⟨0, by simp [← Pi.zero_def]⟩

/-- The empty set satisfies both sides (its closure is compact; the right side holds with
`N = univ`), so neither side is contradictory on its own. -/
example (n : ℕ) : IsCompact (closure (∅ : Set (X n))) ∧
    (Bornology.IsBounded (Δ '' (∅ : Set (X n))) ∧
      ∃ N ∈ 𝓝 (0 : Fin n → ℝ), ∀ Λ ∈ (∅ : Set (X n)), ∀ x ∈ lattice Λ, x ∈ N → x = 0) := by
  refine ⟨by simp, by simp, Set.univ, univ_mem, by simp⟩

end TuriMath.MahlerCompactness.A
