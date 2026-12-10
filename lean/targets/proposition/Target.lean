import Mathlib.Combinatorics.Enumerative.Schroder
import Mathlib.Tactic

/-- The array in Mikhail Kurkov's OEIS A376317. Row zero is identically one. -/
def kurkovPeriodicBoundaryArray (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, m =>
    if m ≤ n + 1 then kurkovPeriodicBoundaryArray f n m
    else
      kurkovPeriodicBoundaryArray f (n + 1) (m - 1) +
        kurkovPeriodicBoundaryArray f n (m + f (m - (n + 1)))
termination_by n m => (n, m)
decreasing_by all_goals simp_wf; omega

def wishpool_target_prop : Prop :=
  ∀ n : ℕ,
    kurkovPeriodicBoundaryArray (fun d => d % 2) (n + 1) (n + 1) =
        Nat.largeSchroder n ∧
    kurkovPeriodicBoundaryArray (fun d => if d % 3 = 0 then 0 else 1) (n + 1) (n + 1) =
        Nat.largeSchroder n
