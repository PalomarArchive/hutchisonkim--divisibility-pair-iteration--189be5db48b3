module
public import Mathlib
@[expose] public section
open Finset
namespace MRS13

/-- The finite set of ordered natural-number pairs `(a, b)` with `1 < a < n`, `1 < b < n`, and `n` dividing `a * b`. -/
def pairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range n).product (range n)).filter (fun ab => 1 < ab.1 ∧ 1 < ab.2 ∧ n ∣ ab.1 * ab.2)
/-- The number of ordered pairs in `pairs n`, defining the divisibility-counting function iterated in this development. -/
def delta (n : ℕ) : ℕ := (pairs n).card
/-- The value after `k` successive applications of `f` to the starting value `x`; at `k = 0` the value is `x`. -/
def orbit (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,x => x
  | k+1,x => f (orbit f k x)
/-- No positive starting natural number returns to itself after a positive number of iterations of `f`. -/
def NoPositiveCycle (f : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0<n → ∀ k : ℕ, 0<k → orbit f k n ≠ n

-- Deliberately unproved challenge statements; not solver proofs.
theorem delta_zero : delta 0 = 0 := by sorry
theorem no_positive_periodic_orbit : NoPositiveCycle delta := by sorry
theorem termination_or_divergence (n : ℕ) :
    (∃ k, orbit delta k n=0) ∨
      ∀ B : ℕ, ∃ N : ℕ, ∀ k≥N, B≤orbit delta k n := by sorry
end MRS13
