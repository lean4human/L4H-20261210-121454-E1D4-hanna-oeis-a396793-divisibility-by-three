-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S1.Recurrence.Residue.IterateProductNineModThree

open PowerSeries
open D5.S1.Recurrence.Invariants.CompositionalIterateCongruence (iterate)

theorem wishpool_solution : wishpool_target_prop := by
  intro A hZero hOne hEquation n hn
  have hSubst : HasSubst A := .of_constantCoeff_zero hZero
  have hIterateTwo : iterate A 2 = A.subst A := by
    simp only [iterate, subst_X hSubst]
  have hIterate : A * iterate A 2 = (X : PowerSeries ℤ) ^ 2 + 9 * X ^ 3 :=
    (congrArg (fun B : PowerSeries ℤ => A * B) hIterateTwo).trans hEquation
  have hSeries : A = D5.S1.Recurrence.Residue.IterateProductNineModThree.generatingSeries :=
    D5.S1.Recurrence.Residue.IterateProductNineModThree.generating_unique A hIterate hZero hOne
  rw [hSeries]
  exact D5.S1.Recurrence.Residue.IterateProductNineModThree.hanna_conjecture n hn
