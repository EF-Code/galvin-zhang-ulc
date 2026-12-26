import PathCycleULC.Core

open scoped BigOperators
namespace PathCycleULC

/-- Finite set of all bounded compositions, with integer coordinates;
entries are nonnegative because every recursive choice is bounded. -/
def compositions : List ℕ → ℤ → Finset (List ℤ)
  | [], r => if r = 0 then {[]} else ∅
  | d::ds, r => (Finset.Icc (0:ℤ) (d:ℤ)).biUnion
      (fun x => (compositions ds (r-x)).image (List.cons x))

theorem comp_mem (ds : List ℕ) (r : ℤ) (xs : List ℤ) :
    xs ∈ compositions ds r ↔
      List.Forall₂ (fun x (d:ℕ) => 0 ≤ x ∧ x ≤ (d:ℤ)) xs ds ∧ xs.sum = r := by
  induction ds generalizing xs r with
  | nil =>
    cases xs <;> simp [compositions] <;> aesop
  | cons d ds ih =>
    cases xs with
    | nil => simp [compositions]
    | cons x xs =>
      simp only [compositions, Finset.mem_biUnion, Finset.mem_Icc,
        Finset.mem_image, List.cons.injEq, List.forall₂_cons, List.sum_cons]
      constructor
      · rintro ⟨y,hy,ys,hys,heq,heq2⟩
        subst y
        subst ys
        have h := (ih (r-x) xs).mp hys
        exact ⟨⟨hy,h.1⟩,by omega⟩
      · rintro ⟨⟨hx,h⟩,hs⟩
        exact ⟨x,hx,xs,(ih (r-x) xs).mpr ⟨h,by omega⟩,rfl,rfl⟩

theorem compositions_card (ds : List ℕ) (r : ℤ) :
    ((compositions ds r).card : ℚ) = coeff ds r := by
  induction ds generalizing r with
  | nil => simp only [compositions,coeff]; split <;> simp
  | cons d ds ih =>
    simp only [compositions, coeff]
    rw [Finset.card_biUnion]
    · push_cast
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.card_image_of_injective _ List.cons_injective, ih]
    · intro x hx y hy hxy
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      simp only [Finset.mem_image] at hz hz'
      rcases hz with ⟨xs,hxs,rfl⟩
      rcases hz' with ⟨ys,hys,h⟩
      exact hxy (List.cons.inj h).1.symm

end PathCycleULC
