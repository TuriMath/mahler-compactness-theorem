import Mathlib

/-!
# Mahler's compactness theorem — statement B (Gauss, blind formalizer)

Source (Wikipedia, "Mahler's compactness theorem"; Mahler 1946; Cassels Ch. V §4):

> Let X be the space GL_n(ℝ)/GL_n(ℤ) that parametrises lattices in ℝⁿ, with its quotient
> topology. There is a well-defined function Δ on X, which is the absolute value of the
> determinant of a matrix. Mahler's compactness theorem states that a subset Y of X is
> relatively compact if and only if Δ is bounded on Y, and there is a neighbourhood N of 0 in
> ℝⁿ such that for all Λ in Y, the only lattice point of Λ in N is 0 itself.

## Mapping, one line per part of the quote

* "for every n" (issue scope)            ↦ `∀ n : ℕ`.
* "GL_n(ℤ)" inside GL_n(ℝ)                ↦ `GLZ n`, the range of `GL.map (Int.castRingHom ℝ)`.
* "X = GL_n(ℝ)/GL_n(ℤ), quotient topology" ↦ `X n := GL (Fin n) ℝ ⧸ GLZ n` (left cosets `g·GL_n(ℤ)`),
  with Mathlib's quotient topology `QuotientGroup.Quotient.topologicalSpace`; `GL (Fin n) ℝ`
  carries Mathlib's units topology, which agrees with the entrywise topology since matrix
  inversion is continuous.
* "a subset Y of X"                         ↦ `Y : Set (X n)`.
* "Y is relatively compact"                 ↦ `IsCompact (closure Y)` (closure taken in `X n`).
* "Λ in Y" / "lattice point of Λ"           ↦ a representative `g` with `QuotientGroup.mk g ∈ Y`;
  the lattice points of Λ = g·ℤⁿ are the vectors `g *ᵥ v` with `v : Fin n → ℤ` (cast to ℝ).
  Quantifying over *all* representatives is harmless: Λ does not depend on the choice.
* "Δ is bounded on Y", Δ(gGL_n(ℤ)) = |det g| ↦ `∃ C, ∀ g, mk g ∈ Y → |det g| ≤ C`
  (elementary phrasing via representatives; `Delta` below is the lifted function, shown
  well defined, and `Delta_mk` says it is |det g| on the coset of g).
* "a neighbourhood N of 0 in ℝⁿ"            ↦ an open sup-norm box `{x | ∀ i, |x i| < ε}`, `ε > 0`
  (these boxes form a neighbourhood basis of 0, so "some neighbourhood" ⇔ "some ε").
* "the only lattice point of Λ in N is 0"   ↦ `(∀ i, |(g *ᵥ v) i| < ε) → g *ᵥ v = 0`.
-/

namespace TuriMath.MahlerCompactness.B

open Matrix

/-- `GL_n(ℤ)` as a subgroup of `GL_n(ℝ)`: invertible integer matrices, cast to real ones. -/
noncomputable def GLZ (n : ℕ) : Subgroup (GL (Fin n) ℝ) :=
  (Matrix.GeneralLinearGroup.map (n := Fin n) (Int.castRingHom ℝ)).range

/-- The space `X = GL_n(ℝ)/GL_n(ℤ)` of lattices in `ℝⁿ`, with the quotient topology. -/
abbrev X (n : ℕ) : Type := GL (Fin n) ℝ ⧸ GLZ n

/-- The lattice point `g · v` of `Λ = g ℤⁿ`, for an integer coefficient vector `v`. -/
noncomputable def latticePoint {n : ℕ} (g : GL (Fin n) ℝ) (v : Fin n → ℤ) : Fin n → ℝ :=
  (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ (fun i => (v i : ℝ))

/-- An integer matrix in `GL_n(ℤ)` has `|det| = 1` (det is a unit of ℤ). -/
lemma abs_det_GLZ {n : ℕ} (h : GL (Fin n) ℝ) (hh : h ∈ GLZ n) :
    |(h : Matrix (Fin n) (Fin n) ℝ).det| = 1 := by
  obtain ⟨k, rfl⟩ := hh
  have hk : IsUnit (k : Matrix (Fin n) (Fin n) ℤ).det := (Matrix.isUnit_iff_isUnit_det _).1 k.isUnit
  have hcast : ((Matrix.GeneralLinearGroup.map (n := Fin n) (Int.castRingHom ℝ) k :
      GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det = ((k : Matrix (Fin n) (Fin n) ℤ).det : ℝ) := by
    simp only [Matrix.GeneralLinearGroup.map]
    exact ((Int.castRingHom ℝ).map_det _).symm
  rw [hcast]
  rcases Int.isUnit_iff.1 hk with h1 | h1 <;> simp [h1]

/-- Δ on `X`: the absolute value of the determinant of any representative (well defined). -/
noncomputable def Delta (n : ℕ) : X n → ℝ :=
  Quotient.lift (fun g : GL (Fin n) ℝ => |(g : Matrix (Fin n) (Fin n) ℝ).det|) (by
    intro a b hab
    have hab' : a⁻¹ * b ∈ GLZ n := QuotientGroup.leftRel_apply.1 hab
    have hb : b = a * (a⁻¹ * b) := by group
    show |(a : Matrix (Fin n) (Fin n) ℝ).det| = |(b : Matrix (Fin n) (Fin n) ℝ).det|
    rw [hb, Units.val_mul, Matrix.det_mul, abs_mul, abs_det_GLZ _ hab', mul_one])

lemma Delta_mk {n : ℕ} (g : GL (Fin n) ℝ) :
    Delta n (QuotientGroup.mk g) = |(g : Matrix (Fin n) (Fin n) ℝ).det| := rfl

/-- **Mahler's compactness theorem** (statement B). -/
def Statement : Prop :=
  ∀ (n : ℕ) (Y : Set (X n)),
    IsCompact (closure Y) ↔
      ((∃ C : ℝ, ∀ g : GL (Fin n) ℝ, (QuotientGroup.mk g : X n) ∈ Y →
          |(g : Matrix (Fin n) (Fin n) ℝ).det| ≤ C) ∧
       (∃ ε : ℝ, 0 < ε ∧ ∀ g : GL (Fin n) ℝ, (QuotientGroup.mk g : X n) ∈ Y →
          ∀ v : Fin n → ℤ, (∀ i, |latticePoint g v i| < ε) → latticePoint g v = 0))

/-! ## Sanity section -/

/-- The integer lattice `ℤⁿ` (the coset of the identity) has Δ = 1. -/
example (n : ℕ) : Delta n (QuotientGroup.mk 1) = 1 := by simp [Delta_mk]

/-- The right-hand side's hypotheses can all hold at once, on a nonempty `Y`:
`Y = {ℤⁿ}` has Δ ≤ 1 and no nonzero lattice point in the box of radius `ε = 1`.
Every representative of `ℤⁿ` is an integer matrix, so its lattice points are integer vectors. -/
example (n : ℕ) :
    (∃ C : ℝ, ∀ g : GL (Fin n) ℝ, (QuotientGroup.mk g : X n) ∈ ({QuotientGroup.mk 1} : Set (X n)) →
        |(g : Matrix (Fin n) (Fin n) ℝ).det| ≤ C) ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ g : GL (Fin n) ℝ,
        (QuotientGroup.mk g : X n) ∈ ({QuotientGroup.mk 1} : Set (X n)) →
        ∀ v : Fin n → ℤ, (∀ i, |latticePoint g v i| < ε) → latticePoint g v = 0) := by
  have hrep : ∀ g : GL (Fin n) ℝ, (QuotientGroup.mk g : X n) ∈ ({QuotientGroup.mk 1} : Set (X n)) →
      g ∈ GLZ n := by
    intro g hg
    have h := QuotientGroup.eq.1 (Set.mem_singleton_iff.1 hg)
    simpa using (GLZ n).inv_mem h
  refine ⟨⟨1, fun g hg => (abs_det_GLZ g (hrep g hg)).le⟩, 1, one_pos, ?_⟩
  intro g hg v hv
  obtain ⟨k, rfl⟩ := hrep g hg
  -- the lattice point is the cast of the integer vector `k *ᵥ v`
  have hcast : latticePoint (Matrix.GeneralLinearGroup.map (n := Fin n) (Int.castRingHom ℝ) k) v
      = fun i => (((k : Matrix (Fin n) (Fin n) ℤ) *ᵥ v) i : ℝ) := by
    funext i
    simp [latticePoint, Matrix.GeneralLinearGroup.map, Matrix.mulVec, dotProduct]
  rw [hcast] at hv ⊢
  funext i
  have h1 : |(((k : Matrix (Fin n) (Fin n) ℤ) *ᵥ v) i : ℝ)| < 1 := hv i
  have h2 : |((k : Matrix (Fin n) (Fin n) ℤ) *ᵥ v) i| < 1 := by exact_mod_cast h1
  simpa using Int.abs_lt_one_iff.mp h2 -- an integer of absolute value < 1 is 0

/-- `Y = ∅` satisfies both sides (trivially relatively compact; both conditions vacuous). -/
example (n : ℕ) : IsCompact (closure (∅ : Set (X n))) := by simp

/-! ### Concrete checks (n = 2, the lattice ℤ² with g = 1) -/

/-- For `g = 1` and `v = (1, 0)` the lattice point is `(1, 0)`: its box radius is 1,
so it is *outside* the box of radius `ε = 1` (|1| < 1 fails), as the ε = 1 choice needs. -/
example : latticePoint (1 : GL (Fin 2) ℝ) ![1, 0] = ![1, 0] := by
  funext i; fin_cases i <;> simp [latticePoint]

example : ¬ (|latticePoint (1 : GL (Fin 2) ℝ) ![1, 0] 0| < 1) := by
  simp [latticePoint]

/-- For `g = diag(1/2, 1)` (Δ = 1/2) the point `(1/2, 0)` *is* within radius 1 and nonzero,
so ε = 1 would fail for this lattice; ε = 1/2 works for its points `(a/2, b)`. -/
example : latticePoint (Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.diagonal ![1/2, 1]) (by simp [Matrix.det_diagonal, Fin.prod_univ_two]) : GL (Fin 2) ℝ)
    ![1, 0] = ![1/2, 0] := by
  funext i; fin_cases i <;> simp [latticePoint, Matrix.mulVec_diagonal]

end TuriMath.MahlerCompactness.B
