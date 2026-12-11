-- trureturing-ref: 5c944556f920f3b2806b458e82866ad0544e7b5b
import Target
import D5.S1.Recurrence.Algebraic.PeriodicBoundarySchroder

open D5.S1.Recurrence.Algebraic.PeriodicBoundarySchroder (P f2 f3)

private theorem kurkovPeriodicBoundaryArray_eq (f : ℕ → ℕ) (n : ℕ) :
    ∀ m : ℕ, kurkovPeriodicBoundaryArray f n m = P f n m := by
  induction n with
  | zero =>
    intro m
    simp only [kurkovPeriodicBoundaryArray, P]
  | succ n ihRow =>
    intro m
    refine Nat.strongRecOn m ?_
    intro m ihColumn
    conv_lhs => rw [kurkovPeriodicBoundaryArray]
    conv_rhs => rw [P]
    by_cases h : m ≤ n + 1
    · simpa only [if_pos h] using ihRow m
    · have hm : m - 1 < m := by omega
      simpa only [if_neg h] using
        congrArg₂ Nat.add (ihColumn (m - 1) hm) (ihRow (m + f (m - (n + 1))))

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro n
  simpa only [kurkovPeriodicBoundaryArray_eq, f2, f3] using
    D5.S1.Recurrence.Algebraic.PeriodicBoundarySchroder.result n
