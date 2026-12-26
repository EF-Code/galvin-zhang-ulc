import PathCycleULC.Cycle
import PathCycleULC.Path

namespace PathCycleULC

/-- Cross-multiplied ultra-log-concavity at every internal rank,
relative to the binomial sequence of degree n. -/
def ULC (n : ℕ) (D : ℕ → ℚ) : Prop :=
  ∀ i : ℕ, 0 < i → i < n →
    (i:ℚ) * ((n:ℚ)-i) * (D i)^2 ≥
      ((i:ℚ)+1) * ((n:ℚ)-i+1) * D (i-1) * D (i+1)

/-- Coefficients obtained from the path gap enumeration. -/
def pathSeq (e f d n i : ℕ) : ℚ :=
  if i = 0 then if n = 0 then 1 else 0
  else pathGapCount e f d (i-1) ((n:ℤ)-i)

/-- Coefficients obtained from the marked cyclic gap enumeration,
with the marked-vertex factor n/i. -/
def cycleSeq (d n i : ℕ) : ℚ :=
  if i = 0 then if n = 0 then 1 else 0
  else (n:ℚ)/(i:ℚ) * cycleGapCount d i ((n:ℤ)-i)

theorem path_seq_ulc (e f d n : ℕ) (he : e ≤ d) (hf : f ≤ d) :
    ULC n (pathSeq e f d n) := by
  intro i hi hin
  cases i with
  | zero => omega
  | succ i =>
    cases i with
    | zero =>
      have hn : n ≠ 0 := by omega
      have h1 : (1:ℚ) ≤ (n:ℚ) := by exact_mod_cast (show 1 ≤ n by omega)
      simp [pathSeq, hn]
      exact mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg _)
    | succ k =>
      let r : ℤ := (n:ℤ)-(k+3:ℕ)
      have h := path_gap_ulc e f d k he hf r
      have hr1 : r+1 = (n:ℤ)-(k+2:ℕ) := by dsimp [r]; omega
      have hr2 : r+2 = (n:ℤ)-(k+1:ℕ) := by dsimp [r]; omega
      simp only [pathSeq, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      rw [hr1, hr2] at h
      dsimp [r] at h
      push_cast at h ⊢
      norm_num [Nat.succ_eq_add_one, add_assoc] at h ⊢
      convert h using 1 <;> ring

theorem cycle_seq_ulc (d n : ℕ) : ULC n (cycleSeq d n) := by
  intro i hi hin
  cases i with
  | zero => omega
  | succ i =>
    cases i with
    | zero =>
      have hn : n ≠ 0 := by omega
      have h1 : (1:ℚ) ≤ (n:ℚ) := by exact_mod_cast (show 1 ≤ n by omega)
      simp [cycleSeq, hn]
      exact mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg _)
    | succ k =>
      let r : ℤ := (n:ℤ)-(k+3:ℕ)
      have h := cycle_gap_ulc d k r
      have hr1 : r+1 = (n:ℤ)-(k+2:ℕ) := by dsimp [r]; omega
      have hr2 : r+2 = (n:ℤ)-(k+1:ℕ) := by dsimp [r]; omega
      rw [hr1, hr2] at h
      dsimp [r] at h
      simp only [cycleSeq, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      push_cast at h ⊢
      have hpos1 : 0 < (k:ℚ)+1 := by positivity
      have hpos2 : 0 < (k:ℚ)+1+1 := by positivity
      have hpos3 : 0 < (k:ℚ)+1+1+1 := by positivity
      have hscaled := mul_le_mul_of_nonneg_left h (sq_nonneg (n:ℚ))
      norm_num [Nat.succ_eq_add_one, add_assoc] at hscaled ⊢
      have hpos : 0 < ((k:ℚ)+1)*((k:ℚ)+2) := by positivity
      apply (mul_le_mul_left hpos).mp
      calc
        _ = (n:ℚ)^2 * (((k:ℚ)+2) * ((n:ℚ)-((k:ℚ)+1)) *
         cycleGapCount d (k+1) ((n:ℤ)-(k+1:ℕ)) *
         cycleGapCount d (k+3) ((n:ℤ)-(k+3:ℕ))) := by
          push_cast
          field_simp
          ring
        _ ≤ (n:ℚ)^2 * (((k:ℚ)+1) * ((n:ℚ)-((k:ℚ)+2)) *
         (cycleGapCount d (k+2) ((n:ℤ)-(k+2:ℕ)))^2) := by
          push_cast
          exact hscaled
        _ = _ := by
          push_cast
          field_simp
          ring

end PathCycleULC
