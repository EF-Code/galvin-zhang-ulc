import PathCycleULC.Moment

namespace PathCycleULC

def cycleGapCount (d i : ℕ) (r : ℤ) : ℚ :=
  coeff (List.replicate i d) r

theorem cycle_moment_identity (d k : ℕ) (r : ℤ) :
    ((k+1 : ℕ) : ℚ) * moment d (List.replicate k d) r =
      (r : ℚ) * cycleGapCount d (k+1) r := by
  have h₁ := sumMoments_replicate d k [] r
  have h₂ := sumMoments_total (List.replicate (k+1) d) r
  simpa [cycleGapCount] using h₁.symm.trans h₂

/-- Central-rank ULC inequality for cyclic gap counts. The factor
n/i relating marked-gap counts to domination counts is accounted
for by the two rank factors k+1 and k+2. -/
theorem cycle_gap_ulc (d k : ℕ) (r : ℤ) :
    ((k+1 : ℕ) : ℚ) * ((r+1 : ℤ) : ℚ) *
        (cycleGapCount d (k+2) (r+1))^2 ≥
    ((k+2 : ℕ) : ℚ) * ((r+2 : ℤ) : ℚ) *
        cycleGapCount d (k+1) (r+2) * cycleGapCount d (k+3) r := by
  have hp := success_mono d d d d (List.replicate k d) r
  rw [success_moment d d d _ _ le_rfl le_rfl,
      success_moment d d d _ _ le_rfl le_rfl] at hp
  have h1 : moment d (d::List.replicate k d) (r+1) =
      moment d (List.replicate (k+1) d) (r+1) := by simp [List.replicate_succ]
  rw [h1] at hp
  change moment d (List.replicate k d) (r+1+1) * cycleGapCount d (k+3) r ≤
      moment d (List.replicate (k+1) d) (r+1) * cycleGapCount d (k+2) (r+1) at hp
  have hr : r+1+1 = r+2 := by omega
  rw [hr] at hp
  have h := mul_le_mul_of_nonneg_left hp
      (show 0 ≤ ((k+1 : ℕ) : ℚ) * ((k+2 : ℕ) : ℚ) by positivity)
  calc
    _ = ((k+1 : ℕ) : ℚ) * ((k+2 : ℕ) : ℚ) *
        (moment d (List.replicate k d) (r+2) * cycleGapCount d (k+3) r) := by
          linear_combination -(((k+2 : ℕ) : ℚ) * cycleGapCount d (k+3) r) * cycle_moment_identity d k (r+2)
    _ ≤ _ := h
    _ = _ := by
      linear_combination (((k+1 : ℕ) : ℚ) * cycleGapCount d (k+2) (r+1)) * cycle_moment_identity d (k+1) (r+1)

end PathCycleULC
