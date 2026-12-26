import PathCycleULC.SimpleGraphs

namespace PathCycleULC

/-- The binomial-normalized definition used in Conjecture 1.8. -/
def BinomialULC (n : ℕ) (D : ℕ → ℚ) : Prop :=
  ∀ i : ℕ, 0 < i → i<n →
    (D i / (n.choose i : ℚ))^2 ≥
      (D (i-1) / (n.choose (i-1) : ℚ)) *
        (D (i+1) / (n.choose (i+1) : ℚ))

theorem ulc_binomial {n : ℕ} {D : ℕ → ℚ} (h : ULC n D) : BinomialULC n D := by
  intro i hi hin
  let a : ℚ := n.choose (i-1)
  let b : ℚ := n.choose i
  let c : ℚ := n.choose (i+1)
  have ha : 0<a := by dsimp [a]; exact_mod_cast Nat.choose_pos (show i-1≤n by omega)
  have hb : 0<b := by dsimp [b]; exact_mod_cast Nat.choose_pos (show i≤n by omega)
  have hc : 0<c := by dsimp [c]; exact_mod_cast Nat.choose_pos (show i+1≤n by omega)
  have h1 : b*(i:ℚ)=a*((n:ℚ)-i+1) := by
    have h' := Nat.choose_succ_right_eq n (i-1)
    rw [show i-1+1=i by omega,show n-(i-1)=n-i+1 by omega] at h'
    have hq : (n.choose i:ℚ)*(i:ℚ) =
        (n.choose (i-1):ℚ)*((n-i+1:ℕ):ℚ) := by exact_mod_cast h'
    rw [Nat.cast_add,Nat.cast_sub (show i≤n by omega),Nat.cast_one] at hq
    exact hq
  have h2 : b*((n:ℚ)-i)=c*((i:ℚ)+1) := by
    have h' := Nat.choose_succ_right_eq n i
    have hq : (n.choose (i+1):ℚ)*((i+1:ℕ):ℚ) =
        (n.choose i:ℚ)*((n-i:ℕ):ℚ) := by exact_mod_cast h'
    rw [Nat.cast_add,Nat.cast_sub (show i≤n by omega),Nat.cast_one] at hq
    exact hq.symm
  have hbin : (i:ℚ)*((n:ℚ)-i)*b^2 =
      a*c*((i:ℚ)+1)*((n:ℚ)-i+1) := by
    calc
      _ = (b*(i:ℚ))*(b*((n:ℚ)-i)) := by ring
      _ = _ := by rw [h1,h2]; ring
  have hp : 0 < (i:ℚ)*((n:ℚ)-i) := by
    apply mul_pos
    · exact_mod_cast hi
    · apply sub_pos.mpr
      exact_mod_cast hin
  change D (i-1)/a * (D (i+1)/c) ≤ (D i/b)^2
  rw [div_mul_div_comm,div_pow]
  apply (div_le_div_iff₀ (mul_pos ha hc) (pow_pos hb 2)).mpr
  apply (mul_le_mul_left hp).mp
  have hh := mul_le_mul_of_nonneg_left (h i hi hin) ((mul_pos ha hc).le)
  calc
    _ = ((i:ℚ)*((n:ℚ)-i)*b^2)*(D (i-1)*D (i+1)) := by ring
    _ = _ := by rw [hbin]; ring
    _ ≤ _ := hh
    _ = _ := by ring

/-- Galvin–Zhang Conjecture 1.8: every finite path power has
ultra-log-concave domination coefficients. -/
theorem galvin_zhang_path (ell n : ℕ) :
    BinomialULC n (dominationCoefficient (pathPower ell n)) :=
  ulc_binomial (path_power_ulc ell n)

/-- Galvin–Zhang Conjecture 1.8: every finite cycle power has
ultra-log-concave domination coefficients. -/
theorem galvin_zhang_cycle (ell n : ℕ) :
    BinomialULC n (dominationCoefficient (cyclePower ell n)) :=
  ulc_binomial (cycle_power_ulc ell n)

#print axioms galvin_zhang_path
#print axioms galvin_zhang_cycle

end PathCycleULC
