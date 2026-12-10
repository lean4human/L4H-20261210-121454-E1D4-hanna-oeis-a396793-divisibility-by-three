import Mathlib

def wishpool_target_prop : Prop :=
  ∀ A : PowerSeries ℤ,
    PowerSeries.constantCoeff A = 0 →
    PowerSeries.coeff 1 A = 1 →
    A * A.subst A = (PowerSeries.X : PowerSeries ℤ) ^ 2 + 9 * PowerSeries.X ^ 3 →
    ∀ n : ℕ, 1 < n → (3 : ℤ) ∣ PowerSeries.coeff n A
