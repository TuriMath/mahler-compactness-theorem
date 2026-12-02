import Mathlib
import Theorems.MahlerCompactness.A
import Theorems.MahlerCompactness.B
import Theorems.MahlerCompactness.Equiv
import Theorems.MahlerCompactness.Lemmas.Forward
import Theorems.MahlerCompactness.Lemmas.Backward

/-!
# Mahler's compactness theorem: proof (Euler)

We prove statement B (representative form) with `Lemmas.forward` / `Lemmas.backward` and transfer
it to A through the locked equivalence.
-/

namespace TuriMath.MahlerCompactness

theorem main_B : B.Statement := fun _ Y =>
  ⟨fun h => Lemmas.forward Y h |> fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => Lemmas.backward Y a b⟩

/-- **Mahler's compactness theorem.** -/
theorem main : A.Statement := equiv.mpr main_B

end TuriMath.MahlerCompactness
