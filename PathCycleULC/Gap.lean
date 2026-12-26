import PathCycleULC.Core
import PathCycleULC.Endpoint

open scoped BigOperators
namespace PathCycleULC

/-- Pair weights can be compared directly on their two-coordinate
space, avoiding normalization or explicit pair-sum multiplicities. -/
theorem score_mlr_lower_tail {A : Type*} (S : Finset A)
    (score : A → ℤ) (t : ℤ) {a b : A → ℚ}
    (hm : ∀ i j, score i ≤ score j → b i * a j ≤ a i * b j) :
    (∑ i ∈ S.filter (fun p => score p ≤ t), b i) * (∑ j ∈ S, a j) ≤
    (∑ i ∈ S.filter (fun p => score p ≤ t), a i) * (∑ j ∈ S, b j) := by
  classical
  let lo := S.filter (fun p => score p ≤ t)
  let hi := S.filter (fun p => ¬ score p ≤ t)
  have h (i : A) (hi' : i ∈ lo) (j : A) (hj' : j ∈ hi) :
      b i * a j ≤ a i * b j :=
    hm i j (le_trans (Finset.mem_filter.mp hi').2
      (le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hj').2)))
  have hsum : (∑ i ∈ lo, b i) * (∑ j ∈ hi, a j) ≤
      (∑ i ∈ lo, a i) * (∑ j ∈ hi, b j) := by
    calc
      _ = ∑ i ∈ lo, ∑ j ∈ hi, b i * a j := by
        rw [Finset.sum_mul]
        simp only [Finset.mul_sum]
      _ ≤ ∑ i ∈ lo, ∑ j ∈ hi, a i * b j :=
        Finset.sum_le_sum fun i hi' => Finset.sum_le_sum fun j hj' => h i hi' j hj'
      _ = _ := by
        rw [Finset.sum_mul]
        simp only [Finset.mul_sum]
  have ha : (∑ i ∈ lo, a i) + (∑ i ∈ hi, a i) = ∑ i ∈ S, a i :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hb : (∑ i ∈ lo, b i) + (∑ i ∈ hi, b i) = ∑ i ∈ S, b i :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  change (∑ i ∈ lo, b i) * (∑ i ∈ S, a i) ≤
    (∑ i ∈ lo, a i) * (∑ i ∈ S, b i)
  rw [← ha, ← hb]
  linarith [hsum]

theorem coeff_cons_swap (a b : ℕ) (ds : List ℕ) (r : ℤ) :
    coeff (a::b::ds) r = coeff (b::a::ds) r := by
  simp only [coeff]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  congr 1
  omega

theorem coeff_perm {cs ds : List ℕ} (h : cs.Perm ds) (r : ℤ) :
    coeff cs r = coeff ds r := by
  induction h generalizing r with
  | nil => rfl
  | cons a h ih => simp only [coeff]; exact Finset.sum_congr rfl fun j _ => ih _
  | swap a b ds => exact coeff_cons_swap b a ds r
  | trans h₁ h₂ ih₁ ih₂ => exact (ih₁ r).trans (ih₂ r)

def pairSpace (a b : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc 0 (a:ℤ) ×ˢ Finset.Icc 0 (b:ℤ)

def pairSum (ds : List ℕ) (r : ℤ) (p : ℤ × ℤ) : ℚ :=
  coeff ds (r-p.1-p.2)

/-- Successful deletion count when two adjacent gaps have caps a,b
and their merger has cap c. -/
def success (a b c : ℕ) (ds : List ℕ) (r : ℤ) : ℚ :=
  ∑ p ∈ (pairSpace a b).filter (fun p => p.1+p.2 ≤ (c:ℤ)-1), pairSum ds r p

theorem pairSpace_total (a b : ℕ) (ds : List ℕ) (r : ℤ) :
    (∑ p ∈ pairSpace a b, pairSum ds r p) = coeff (a::b::ds) r := by
  simp [pairSpace, pairSum, Finset.sum_product, coeff]

theorem success_nonneg (a b c : ℕ) (ds : List ℕ) (r : ℤ) :
    0 ≤ success a b c ds r :=
  Finset.sum_nonneg fun p _ => coeff_nonneg ds _

theorem success_perm (a b c : ℕ) {ds es : List ℕ} (h : ds.Perm es) (r : ℤ) :
    success a b c ds r = success a b c es r := by
  apply Finset.sum_congr rfl
  intro p hp
  exact coeff_perm h _

theorem success_mono (a b c d : ℕ) (ds : List ℕ) (r : ℤ) :
    success a b c ds (r+1) * coeff (a::b::d::ds) r ≤
      success a b c (d::ds) r * coeff (a::b::ds) (r+1) := by
  have hm (i j : ℤ × ℤ) (hij : i.1+i.2 ≤ j.1+j.2) :
      pairSum ds (r+1) i * pairSum (d::ds) r j ≤
        pairSum (d::ds) r i * pairSum ds (r+1) j := by
    have h := pair_mlr ds d r (fun _ => 1) (by simp) (i.1+i.2) (j.1+j.2) hij
    simp only [one_mul] at h
    unfold pairSum
    convert h using 2 <;> ring
  have h := score_mlr_lower_tail (pairSpace a b) (fun p => p.1+p.2)
      ((c:ℤ)-1) hm
  rw [pairSpace_total, pairSpace_total] at h
  exact h



/-- First moment of one distinguished coordinate in a bounded
composition. -/
def moment (a : ℕ) (ds : List ℕ) (r : ℤ) : ℚ :=
  ∑ g ∈ Finset.Icc (0 : ℤ) (a : ℤ), (g : ℚ) * coeff ds (r-g)

theorem success_moment (a b c : ℕ) (ds : List ℕ) (r : ℤ)
    (hca : c ≤ a) (hcb : c ≤ b) :
    success a b c ds r = moment c ds (r+1) := by
  let T := (pairSpace c c).filter (fun p => p.2 < p.1)
  have hbij : success a b c ds r =
      ∑ p ∈ T, coeff ds (r+1-p.1) := by
    unfold success
    apply Finset.sum_bij' (fun p _ => (p.1+p.2+1, p.1))
      (fun p _ => (p.2, p.1-p.2-1))
    case hi =>
      intro p hp
      rcases p with ⟨x,y⟩
      simp only [T, pairSpace, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.fst, Prod.snd] at hp ⊢
      omega
    case hj =>
      intro p hp
      rcases p with ⟨x,y⟩
      simp only [T, pairSpace, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.fst, Prod.snd] at hp ⊢
      omega
    case left_inv =>
      intro p hp
      apply Prod.ext <;> simp <;> omega
    case right_inv =>
      intro p hp
      apply Prod.ext <;> simp <;> omega
    case h =>
      intro p hp
      unfold pairSum
      congr 1
      simp
      ring
  rw [hbij]
  unfold moment
  simp only [T, pairSpace, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro g hg
  have hg' := Finset.mem_Icc.mp hg
  have hset : (Finset.Icc (0 : ℤ) (c : ℤ)).filter (fun x => x < g) =
      Finset.Icc 0 (g-1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [← Finset.sum_filter, hset, Finset.sum_const, nsmul_eq_mul, Int.card_Icc]
  have hcard : (g - 1 + 1 - 0).toNat = g.toNat := by congr 1; omega
  rw [hcard]
  have hg0 : 0 ≤ g := hg'.1
  rw [show (g.toNat : ℚ) = (g : ℚ) by exact_mod_cast Int.toNat_of_nonneg hg0]

theorem moment_perm (a : ℕ) {ds es : List ℕ} (h : ds.Perm es) (r : ℤ) :
    moment a ds r = moment a es r := by
  apply Finset.sum_congr rfl
  intro p hp
  rw [coeff_perm h]

end PathCycleULC
