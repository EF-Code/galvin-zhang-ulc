import PathCycleULC.Word
import PathCycleULC.Sequence

namespace PathCycleULC

/-- The selected vertices of a binary word are exactly its true
positions. Distance in an n-vertex path is absolute index distance.
The flag allows an additional selected vertex immediately to the
left, used only in the recursive proof. -/
def covered (left : Bool) (ell : ℕ) (w : List Bool) (i : ℕ) : Prop :=
  (left = true ∧ i+1 ≤ ell) ∨
    ∃ j : ℕ, w[j]? = some true ∧ i ≤ j+ell ∧ j ≤ i+ell

def covers (left : Bool) (ell : ℕ) (w : List Bool) : Prop :=
  ∀ i < w.length, covered left ell w i

def pathDominates (ell : ℕ) (w : List Bool) : Prop :=
  covers false ell w

theorem selected_prefix (g : ℕ) (v : List Bool) (j : ℕ) :
    (List.replicate g false ++ true::v)[j]? = some true ↔
      j=g ∨ (g<j ∧ v[j-g-1]?=some true) := by
  rw [List.getElem?_append, List.length_replicate]
  by_cases h : j<g
  · simp [h, List.getElem?_replicate, show j ≠ g by omega, show ¬ g<j by omega]
  · simp only [h, if_false, List.getElem?_cons]
    by_cases h' : j=g
    · simp [h', show ¬ g < g by omega]
    · have h0 : j-g ≠ 0 := by omega
      simp [h', h0, show g<j by omega]

theorem covers_zero_run (ell g : ℕ) :
    covers true ell (List.replicate g false) ↔ g ≤ ell := by
  unfold covers covered
  simp only [List.length_replicate, List.getElem?_replicate]
  constructor
  · intro h
    by_contra hn
    have hh := h ell (by omega)
    rcases hh with hh | ⟨j,hj,_,_⟩
    · omega
    · split at hj <;> simp_all
  · intro h i hi
    exact Or.inl ⟨trivial,by omega⟩

theorem covers_step (left : Bool) (ell g : ℕ) (v : List Bool) :
    covers left ell (List.replicate g false ++ true::v) ↔
      (g ≤ if left then 2*ell else ell) ∧ covers true ell v := by
  simp only [covers, covered, List.length_append, List.length_replicate,
    List.length_cons, selected_prefix]
  constructor
  · intro h
    constructor
    · cases left with
      | false =>
        simp
        by_contra hn
        have hh := h 0 (by omega)
        rcases hh with ⟨hh,_⟩ | ⟨j,hj,_,hj'⟩
        · cases hh
        · rcases hj with hj | ⟨hj,_⟩ <;> omega
      | true =>
        simp
        by_contra hn
        have hh := h ell (by omega)
        rcases hh with ⟨_,hh⟩ | ⟨j,hj,_,hj'⟩
        · omega
        · rcases hj with hj | ⟨hj,_⟩ <;> omega
    · intro t ht
      rcases h (g+1+t) (by omega) with ⟨_,hh⟩ | ⟨j,hj,ha,hb⟩
      · exact Or.inl ⟨trivial,by omega⟩
      · rcases hj with heq | ⟨hj,hv⟩
        · exact Or.inl ⟨trivial,by omega⟩
        · exact Or.inr ⟨j-g-1,hv,by omega,by omega⟩
  · rintro ⟨hg,hv⟩ i hi
    by_cases hgi : i ≤ g
    · by_cases hd : g ≤ i+ell
      · exact Or.inr ⟨g,Or.inl rfl,by omega,hd⟩
      · cases left with
        | false => simp at hg; omega
        | true => simp at hg; exact Or.inl ⟨rfl,by omega⟩
    · have ht : i-g-1 < v.length := by omega
      rcases hv (i-g-1) ht with ⟨_,hh⟩ | ⟨j,hj,ha,hb⟩
      · exact Or.inr ⟨g,Or.inl rfl,by omega,by omega⟩
      · refine Or.inr ⟨g+1+j,Or.inr ⟨by omega,?_⟩,by omega,by omega⟩
        simpa only [show g+1+j-g-1=j by omega] using hj

/-- Remaining gaps after a selected vertex: the last has cap ell,
and all strictly interior gaps have cap 2 ell. -/
def tailCaps (ell : ℕ) : ℕ → List ℕ → Prop
  | g, [] => g ≤ ell
  | g, h::hs => g ≤ 2*ell ∧ tailCaps ell h hs

theorem covers_render_tail (ell g : ℕ) (gs : List ℕ) :
    covers true ell (render g gs) ↔ tailCaps ell g gs := by
  induction gs generalizing g with
  | nil => exact covers_zero_run ell g
  | cons h hs ih =>
    simp only [render, covers_step, tailCaps, if_true, ih]

/-- Actual domination, expressed by path distance, is equivalent
to the endpoint and interior gap constraints. -/
theorem path_domination_gap_iff (ell g h : ℕ) (hs : List ℕ) :
    pathDominates ell (render g (h::hs)) ↔ g ≤ ell ∧ tailCaps ell h hs := by
  unfold pathDominates render
  rw [covers_step, covers_render_tail]
  rfl

end PathCycleULC
