import PathCycleULC.Gap

open scoped BigOperators
namespace PathCycleULC

/-- The weighted injection works for any residual gap capacities:
the weight depends only on the sum preserved by the swap. -/
theorem endpoint_success_le (e d : ℕ) (hed : e ≤ d)
    (ds : List ℕ) (r : ℤ) :
    success e d e (d::ds) r ≤ success d d d (e::ds) r := by
  let U := Finset.Icc (0 : ℤ) (e:ℤ) ×ˢ
    (Finset.Icc (0 : ℤ) (d:ℤ) ×ˢ Finset.Icc (0 : ℤ) (d:ℤ))
  let S := U.filter (fun p => p.1+p.2.1 ≤ (e:ℤ)-1)
  let T := U.filter (fun p => p.2.1+p.2.2 ≤ (d:ℤ)-1)
  let f := tripleSwap ((d:ℤ)-e)
  let w := fun p : ℤ × ℤ × ℤ => coeff ds (r-p.1-p.2.1-p.2.2)
  have hmap (p : ℤ × ℤ × ℤ) (hp : p ∈ S) : f p ∈ T := by
    rcases p with ⟨x,y,z⟩
    simp only [S, T, U, f, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.fst, Prod.snd] at hp ⊢
    rcases hp with ⟨⟨hx,hy,hz⟩,hs⟩
    have hh := shiftedSwap_preserves (e:ℤ) (d:ℤ) x y z (by exact_mod_cast hed) hx hz hs
    dsimp at hh
    exact ⟨⟨hh.1,hy,hh.2.1⟩,hh.2.2.2⟩
  have hw (p : ℤ × ℤ × ℤ) (hp : p ∈ S) : w (f p) = w p := by
    rcases p with ⟨x,y,z⟩
    simp only [S, U, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.fst, Prod.snd] at hp
    rcases hp with ⟨⟨hx,hy,hz⟩,hs⟩
    have hh := shiftedSwap_preserves (e:ℤ) (d:ℤ) x y z (by exact_mod_cast hed) hx hz hs
    dsimp at hh
    dsimp [w, f, tripleSwap]
    congr 1
    linarith [hh.2.2.1]
  have hinj := (tripleSwap_involutive ((d:ℤ)-e)).injective
  have hsum : (∑ p ∈ S, w p) ≤ ∑ p ∈ T, w p := by
    calc
      _ = ∑ p ∈ S, w (f p) := Finset.sum_congr rfl fun p hp => (hw p hp).symm
      _ = ∑ p ∈ S.image f, w p := (Finset.sum_image fun _ _ _ _ h => hinj h).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr hmap) (fun p _ _ => coeff_nonneg ds _)
  have hS : (∑ p ∈ S, w p) = success e d e (d::ds) r := by
    simp only [S, U, w, Finset.sum_filter, Finset.sum_product, success, pairSpace, pairSum, coeff]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    split_ifs <;> simp
  have hT : (∑ p ∈ T, w p) = success d d d (e::ds) r := by
    simp only [T, U, w, Finset.sum_filter, Finset.sum_product, success, pairSpace, pairSum, coeff]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y hy
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z hz
    split_ifs <;> try simp
    apply Finset.sum_congr rfl
    intro x hx
    congr 1
    omega
  rwa [hS, hT] at hsum

end PathCycleULC
