import PathCycleULC.Gap

open scoped BigOperators
namespace PathCycleULC

/-- Summation over distinguished coordinates of the suffix,
with the other coordinates held as a prefix. -/
def sumMoments (pre : List ℕ) : List ℕ → ℤ → ℚ
  | [], _ => 0
  | a::ds, r => moment a (pre++ds) r + sumMoments (a::pre) ds r

theorem sumMoments_perm_prefix {pre pre' : List ℕ} (h : pre.Perm pre')
    (ds : List ℕ) (r : ℤ) :
    sumMoments pre ds r = sumMoments pre' ds r := by
  induction ds generalizing pre pre' with
  | nil => rfl
  | cons a ds ih =>
    simp only [sumMoments]
    rw [moment_perm a (h.append_right ds), ih (h.cons a)]

theorem moment_cons (a b : ℕ) (ds : List ℕ) (r : ℤ) :
    moment b (a::ds) r =
      ∑ g ∈ Finset.Icc (0 : ℤ) (a:ℤ), moment b ds (r-g) := by
  simp only [moment, coeff, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g hg
  apply Finset.sum_congr rfl
  intro j hj
  congr 2
  omega

theorem sumMoments_cons_prefix (a : ℕ) (pre ds : List ℕ) (r : ℤ) :
    sumMoments (a::pre) ds r =
      ∑ g ∈ Finset.Icc (0 : ℤ) (a:ℤ), sumMoments pre ds (r-g) := by
  induction ds generalizing pre r with
  | nil => simp [sumMoments]
  | cons b ds ih =>
    simp only [sumMoments, List.cons_append, Finset.sum_add_distrib]
    rw [moment_cons]
    rw [sumMoments_perm_prefix (List.Perm.swap a b pre) ds r]
    rw [ih]

theorem sumMoments_total (ds : List ℕ) (r : ℤ) :
    sumMoments [] ds r = (r : ℚ) * coeff ds r := by
  induction ds generalizing r with
  | nil =>
    simp only [sumMoments, coeff]
    split <;> simp_all
  | cons a ds ih =>
    simp only [sumMoments, List.nil_append]
    rw [sumMoments_cons_prefix]
    simp only [ih]
    unfold moment
    rw [← Finset.sum_add_distrib]
    simp only [coeff, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g hg
    push_cast
    ring

theorem sumMoments_replicate (d k : ℕ) (pre : List ℕ) (r : ℤ) :
    sumMoments pre (List.replicate (k+1) d) r =
      ((k+1 : ℕ) : ℚ) * moment d (pre++List.replicate k d) r := by
  induction k generalizing pre with
  | zero => simp [sumMoments]
  | succ k ih =>
    rw [List.replicate_succ, sumMoments, ih]
    have hperm : ((d::pre) ++ List.replicate k d).Perm
        (pre ++ List.replicate (k+1) d) := by
      simp only [List.cons_append, List.replicate_succ]
      exact List.perm_middle.symm
    rw [moment_perm d hperm]
    push_cast
    ring

end PathCycleULC
