import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Data.Int.Interval

open scoped BigOperators
namespace PathCycleULC

/- Total positivity of order two (including zeros). -/
def TP2 {A B : Type*} [LE A] [LE B] (K : A → B → ℚ) : Prop :=
  ∀ ⦃x x' y y'⦄, x ≤ x' → y ≤ y' →
    K x y' * K x' y ≤ K x y * K x' y'

def compose {A B C : Type*} (S : Finset B) (K : A → B → ℚ)
    (L : B → C → ℚ) (x : A) (z : C) : ℚ :=
  ∑ y ∈ S, K x y * L y z

theorem tp2_compose {A B C : Type*} [LinearOrder A] [LinearOrder B]
    [LinearOrder C] (S : Finset B) {K : A → B → ℚ} {L : B → C → ℚ}
    (hK : TP2 K) (hL : TP2 L) :
    TP2 (compose S K L) := by
  intro x x' z z' hx hz
  let f := fun b : B => K x b * L b z
  let g := fun b : B => K x' b * L b z'
  let p := fun b : B => K x b * L b z'
  let q := fun b : B => K x' b * L b z
  have hsym (i j : B) :
      0 ≤ f i * g j + f j * g i - (p i * q j + p j * q i) := by
    have fac : f i * g j + f j * g i - (p i * q j + p j * q i) =
      (K x i * K x' j - K x j * K x' i) *
        (L i z * L j z' - L i z' * L j z) := by
      dsimp [f, g, p, q]
      ring
    rw [fac]
    rcases le_total i j with hij | hji
    · exact mul_nonneg (sub_nonneg.mpr (hK hx hij)) (sub_nonneg.mpr (hL hij hz))
    · apply mul_nonneg_of_nonpos_of_nonpos
      · exact sub_nonpos.mpr (hK hx hji)
      · have h := hL hji hz
        simpa [mul_comm] using (sub_nonpos.mpr h)
  have hsum : 0 ≤ ∑ i ∈ S, ∑ j ∈ S,
      (f i * g j + f j * g i - (p i * q j + p j * q i)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hsym i j
  have sw (a b : B → ℚ) :
      (∑ i ∈ S, ∑ j ∈ S, a j * b i) = (∑ i ∈ S, a i) * ∑ j ∈ S, b j := by
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, ← Finset.sum_mul]
  have sm (a b : B → ℚ) :
      (∑ i ∈ S, ∑ j ∈ S, a i * b j) = (∑ i ∈ S, a i) * ∑ j ∈ S, b j := by
    simp [← Finset.mul_sum, ← Finset.sum_mul]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, sw, sm] at hsum
  change (∑ i ∈ S, p i) * (∑ j ∈ S, q j) ≤ (∑ i ∈ S, f i) * ∑ j ∈ S, g j
  linarith

/-- A bounded step kernel, with support exactly the interval [x,x+d]. -/
def band (d : ℕ) (x y : ℤ) : ℚ :=
  if x ≤ y ∧ y ≤ x + (d : ℤ) then 1 else 0

theorem band_tp2 (d : ℕ) : TP2 (band d) := by
  intro x x' y y' hx hy
  unfold band
  split_ifs with h1 h2 h3 h4 <;> try norm_num <;> omega

/- Monotone likelihood ratio implies the lower-tail inequality
   after cross multiplication, even when weights vanish. -/
theorem mlr_lower_tail {A : Type*} [LinearOrder A] (S : Finset A)
    {a b : A → ℚ} (t : A)
    (hm : ∀ i j, i ≤ j → b i * a j ≤ a i * b j) :
    (∑ i ∈ S.filter (· ≤ t), b i) * (∑ j ∈ S, a j) ≤
      (∑ i ∈ S.filter (· ≤ t), a i) * (∑ j ∈ S, b j) := by
  classical
  let lo := S.filter (· ≤ t)
  let hi := S.filter (fun i => ¬ i ≤ t)
  have h (i : A) (hi' : i ∈ lo) (j : A) (hj' : j ∈ hi) :
      b i * a j ≤ a i * b j :=
    hm i j (le_trans (Finset.mem_filter.mp hi').2 (le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hj').2)))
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
  change (∑ i ∈ lo, b i) * (∑ i ∈ S, a i) ≤ (∑ i ∈ lo, a i) * (∑ i ∈ S, b i)
  rw [← ha, ← hb]
  linarith [hsum]

/-- Number of bounded integer compositions with specified sum, cast to ℚ. -/
def coeff : List ℕ → ℤ → ℚ
  | [], r => if r = 0 then 1 else 0
  | d :: ds, r => ∑ j ∈ Finset.Icc (0 : ℤ) (d : ℤ), coeff ds (r-j)

theorem coeff_nonneg (ds : List ℕ) (r : ℤ) : 0 ≤ coeff ds r := by
  induction ds generalizing r with
  | nil => simp [coeff]; split <;> norm_num
  | cons d ds ih =>
    exact Finset.sum_nonneg fun j _ => ih (r-j)

theorem coeff_cons_compose (d : ℕ) (ds : List ℕ) (S : Finset ℤ)
    (x y : ℤ) (hS : Finset.Icc x (x + (d : ℤ)) ⊆ S) :
    compose S (band d) (fun a b => coeff ds (b-a)) x y =
      coeff (d :: ds) (y-x) := by
  unfold compose
  rw [coeff]
  rw [← Finset.sum_subset hS (fun z hz hz' => ?_)]
  · calc
      _ = ∑ z ∈ Finset.Icc x (x+(d : ℤ)), coeff ds (y-z) := by
        apply Finset.sum_congr rfl
        intro z hz
        simp [band, Finset.mem_Icc.mp hz]
      _ = ∑ j ∈ Finset.Icc (0 : ℤ) (d : ℤ), coeff ds (y-x-j) := by
        have hm : (Finset.Icc (0 : ℤ) (d : ℤ)).map (addLeftEmbedding x) =
            Finset.Icc x (x+(d : ℤ)) := by
          simpa using Finset.map_add_left_Icc 0 (d : ℤ) x
        rw [← hm, Finset.sum_map]
        apply Finset.sum_congr rfl
        intro j hj
        congr 1
        simp
        ring
  · have h : ¬ (x ≤ z ∧ z ≤ x+(d : ℤ)) := by
      simpa only [Finset.mem_Icc] using hz'
    simp [band, h]

theorem coeff_tp2 (ds : List ℕ) : TP2 (fun x y : ℤ => coeff ds (y-x)) := by
  induction ds with
  | nil =>
    intro x x' y y' hx hy
    simp only [coeff]
    split_ifs <;> try norm_num <;> omega
  | cons d ds ih =>
    intro x x' y y' hx hy
    let S := Finset.Icc x (x'+(d : ℤ))
    have hS : Finset.Icc x (x+(d : ℤ)) ⊆ S := by
      intro z hz
      simp only [S, Finset.mem_Icc] at *
      omega
    have hS' : Finset.Icc x' (x'+(d : ℤ)) ⊆ S := by
      intro z hz
      simp only [S, Finset.mem_Icc] at *
      omega
    have h := tp2_compose S (band_tp2 d) ih hx hy
    rw [coeff_cons_compose d ds S x y' hS,
        coeff_cons_compose d ds S x' y hS',
        coeff_cons_compose d ds S x y hS,
        coeff_cons_compose d ds S x' y' hS'] at h
    exact h

/-- Removing an unmarked bounded coordinate and increasing the sum
by one raises the marked-pair weight in likelihood-ratio order. -/
theorem pair_mlr (ds : List ℕ) (d : ℕ) (r : ℤ) (Q : ℤ → ℚ)
    (hQ : ∀ s, 0 ≤ Q s) (i j : ℤ) (hij : i ≤ j) :
    (Q i * coeff ds (r+1-i)) * (Q j * coeff (d :: ds) (r-j)) ≤
    (Q i * coeff (d :: ds) (r-i)) * (Q j * coeff ds (r+1-j)) := by
  have hs (z : ℤ) (hz : z ∈ Finset.Icc (0 : ℤ) (d : ℤ)) :
      coeff ds (r+1-i) * coeff ds (r-j-z) ≤
      coeff ds (r-i-z) * coeff ds (r+1-j) := by
    have h := coeff_tp2 ds hij
      (show r-z ≤ r+1 by have := (Finset.mem_Icc.mp hz).1; omega)
    convert h using 1 <;> ring
  have hsum : coeff ds (r+1-i) * coeff (d :: ds) (r-j) ≤
      coeff (d :: ds) (r-i) * coeff ds (r+1-j) := by
    simp only [coeff, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum hs
  calc
    _ = (Q i * Q j) * (coeff ds (r+1-i) * coeff (d :: ds) (r-j)) := by ring
    _ ≤ (Q i * Q j) * (coeff (d :: ds) (r-i) * coeff ds (r+1-j)) :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg (hQ i) (hQ j))
    _ = _ := by ring

/-- Cross-multiplied bounded-composition monotonicity theorem. It is
valid also for empty supports, with no division by zero. -/
theorem bounded_pair_lower_tail (ds : List ℕ) (d : ℕ) (r t : ℤ)
    (Q : ℤ → ℚ) (hQ : ∀ s, 0 ≤ Q s) (S : Finset ℤ) :
    (∑ i ∈ S.filter (· ≤ t), Q i * coeff ds (r+1-i)) *
      (∑ j ∈ S, Q j * coeff (d :: ds) (r-j)) ≤
    (∑ i ∈ S.filter (· ≤ t), Q i * coeff (d :: ds) (r-i)) *
      (∑ j ∈ S, Q j * coeff ds (r+1-j)) :=
  mlr_lower_tail S t (pair_mlr ds d r Q hQ)

end PathCycleULC

#print axioms PathCycleULC.tp2_compose
#print axioms PathCycleULC.coeff_tp2
#print axioms PathCycleULC.bounded_pair_lower_tail
