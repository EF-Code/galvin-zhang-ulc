import PathCycleULC.PathCount

namespace PathCycleULC

/-- Cycle distance <= ell, on a word of length n, is the disjunction
of direct and the two wrapped index distances being <= ell. -/
def cycleDominates (ell : ℕ) (w : List Bool) : Prop :=
  ∀ i < w.length, ∃ j : ℕ, w[j]? = some true ∧
    ((i ≤ j+ell ∧ j ≤ i+ell) ∨ i+w.length ≤ j+ell ∨ j+w.length ≤ i+ell)

/-- There is a selected vertex at each outside boundary (indices
-1 and length). Used after fixing the marked start vertex. -/
def coversLR (ell : ℕ) (w : List Bool) : Prop :=
  ∀ i < w.length, covered true ell w i ∨ w.length ≤ i+ell

theorem cycle_anchored (ell : ℕ) (v : List Bool) :
    cycleDominates ell (true::v) ↔ coversLR ell v := by
  unfold cycleDominates coversLR covered
  simp only [List.length_cons, true_and]
  constructor
  · intro h i hi
    rcases h (i+1) (by omega) with ⟨j,hj,hc⟩
    have hjlen : j < v.length+1 := by
      have hh := (List.getElem?_eq_some_iff.mp hj).1
      simpa using hh
    cases j with
    | zero =>
      rcases hc with ⟨ha,hb⟩ | hwrap | hwrap
      · exact Or.inl (Or.inl (by omega))
      · exact Or.inl (Or.inl (by omega))
      · exact Or.inr (by omega)
    | succ j =>
      rw [List.getElem?_cons_succ] at hj
      rcases hc with ⟨ha,hb⟩ | hwrap | hwrap
      · exact Or.inl (Or.inr ⟨j,hj,by omega,by omega⟩)
      · exact Or.inl (Or.inl (by omega))
      · exact Or.inr (by omega)
  · intro h i hi
    cases i with
    | zero => exact ⟨0,rfl,Or.inl ⟨by omega,by omega⟩⟩
    | succ i =>
      rcases h i (by omega) with (hl | ⟨j,hj,ha,hb⟩) | hr
      · exact ⟨0,rfl,Or.inl ⟨by omega,by omega⟩⟩
      · exact ⟨j+1,by simpa using hj,Or.inl ⟨by omega,by omega⟩⟩
      · exact ⟨0,rfl,Or.inr (Or.inr (by omega))⟩

theorem coversLR_zero_run (ell g : ℕ) :
    coversLR ell (List.replicate g false) ↔ g ≤ 2*ell := by
  unfold coversLR covered
  simp only [List.length_replicate, true_and, List.getElem?_replicate]
  constructor
  · intro h
    by_contra hn
    rcases h ell (by omega) with (hh | ⟨j,hj,_,_⟩) | hh
    · omega
    · split at hj <;> simp_all
    · omega
  · intro h i hi
    by_cases hh : i+1 ≤ ell
    · exact Or.inl (Or.inl hh)
    · exact Or.inr (by omega)

theorem coversLR_step (ell g : ℕ) (v : List Bool) :
    coversLR ell (List.replicate g false ++ true::v) ↔
      g ≤ 2*ell ∧ coversLR ell v := by
  simp only [coversLR, covered, List.length_append, List.length_replicate,
    List.length_cons, selected_prefix, true_and]
  constructor
  · intro h
    constructor
    · by_contra hn
      rcases h ell (by omega) with (hh | ⟨j,hj,_,hb⟩) | hh
      · omega
      · rcases hj with hj | ⟨hj,_⟩ <;> omega
      · omega
    · intro t ht
      rcases h (g+1+t) (by omega) with (hl | ⟨j,hj,ha,hb⟩) | hr
      · exact Or.inl (Or.inl (by omega))
      · rcases hj with heq | ⟨hj,hv⟩
        · exact Or.inl (Or.inl (by omega))
        · exact Or.inl (Or.inr ⟨j-g-1,hv,by omega,by omega⟩)
      · exact Or.inr (by omega)
  · rintro ⟨hg,hv⟩ i hi
    by_cases hgi : i ≤ g
    · by_cases hd : g ≤ i+ell
      · exact Or.inl (Or.inr ⟨g,Or.inl rfl,by omega,hd⟩)
      · exact Or.inl (Or.inl (by omega))
    · have ht : i-g-1 < v.length := by omega
      rcases hv (i-g-1) ht with (hl | ⟨j,hj,ha,hb⟩) | hr
      · exact Or.inl (Or.inr ⟨g,Or.inl rfl,by omega,by omega⟩)
      · refine Or.inl (Or.inr ⟨g+1+j,Or.inr ⟨by omega,?_⟩,by omega,by omega⟩)
        simpa only [show g+1+j-g-1=j by omega] using hj
      · exact Or.inr (by omega)

theorem coversLR_render (ell g : ℕ) (gs : List ℕ) :
    coversLR ell (render g gs) ↔ ∀ x ∈ g::gs, x ≤ 2*ell := by
  induction gs generalizing g with
  | nil => simpa [render] using coversLR_zero_run ell g
  | cons h hs ih =>
    simp only [render,coversLR_step,ih,List.mem_cons]
    aesop

/-- A marked vertex at position zero gives exactly the bounded
cyclic gap model, including a single selected vertex. -/
theorem cycle_domination_gap_iff (ell g : ℕ) (gs : List ℕ) :
    cycleDominates ell (true::render g gs) ↔ ∀ x ∈ g::gs, x≤2*ell := by
  rw [cycle_anchored,coversLR_render]

end PathCycleULC
