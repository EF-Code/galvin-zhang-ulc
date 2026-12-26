import PathCycleULC.CycleCount

namespace PathCycleULC

def cycleClose (ell n i j : ℕ) : Prop :=
  (i ≤ j + ell ∧ j ≤ i + ell) ∨ i + n ≤ j + ell ∨ j + n ≤ i + ell

theorem mod_shift (n i k : ℕ) (hi : i<n) (hk : k<n) :
    (i+k)%n = if i+k<n then i+k else i+k-n := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

theorem close_shift (ell n i j k : ℕ) (hi : i<n) (hj : j<n) (hk : k<n) :
    cycleClose ell n ((i+k)%n) ((j+k)%n) ↔ cycleClose ell n i j := by
  rw [mod_shift n i k hi hk,mod_shift n j k hj hk]
  unfold cycleClose
  split_ifs <;> omega

theorem shift_surj (n k j : ℕ) (hk : k<n) (hj : j<n) :
    ∃ t<n, (t+k)%n=j := by
  by_cases h : k≤j
  · refine ⟨j-k,by omega,?_⟩
    rw [show j-k+k=j by omega,Nat.mod_eq_of_lt hj]
  · refine ⟨j+n-k,by omega,?_⟩
    rw [show j+n-k+k=j+n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

theorem cycle_rotate_forward (ell : ℕ) (w : List Bool) (k : ℕ)
    (hk : k<w.length) (h : cycleDominates ell w) :
    cycleDominates ell (w.rotate k) := by
  intro i hi
  rw [List.length_rotate] at hi
  have hi' : (i+k)%w.length < w.length := Nat.mod_lt _ (by omega)
  rcases h ((i+k)%w.length) hi' with ⟨j,hj,hc⟩
  have hj' := (List.getElem?_eq_some_iff.mp hj).1
  rcases shift_surj w.length k j hk hj' with ⟨t,ht,heq⟩
  refine ⟨t,?_ ,?_⟩
  · rw [List.getElem?_rotate ht,heq]
    exact hj
  · rw [List.length_rotate]
    change cycleClose ell w.length i t
    apply (close_shift ell w.length i t k hi ht hk).mp
    rw [heq]
    exact hc

theorem cycle_rotate_iff (ell : ℕ) (w : List Bool) (k : ℕ)
    (hk : k<w.length) :
    cycleDominates ell (w.rotate k) ↔ cycleDominates ell w := by
  constructor
  · intro h
    by_cases hz : k=0
    · simpa [hz] using h
    · have h' := cycle_rotate_forward ell (w.rotate k) (w.length-k)
          (by rw [List.length_rotate]; omega) h
      rw [List.rotate_rotate,show k+(w.length-k)=w.length by omega,List.rotate_length] at h'
      exact h'
  · exact cycle_rotate_forward ell w k hk

theorem cycleWords_rotate (ell n i k : ℕ) (w : List Bool)
    (hk : k<n) (hw : w ∈ cycleWords ell n i) :
    w.rotate k ∈ cycleWords ell n i := by
  rcases (cycleWords_mem ell n i w).mp hw with ⟨hn,hi,hd⟩
  apply (cycleWords_mem ell n i _).mpr
  refine ⟨by simpa using hn,?_,cycle_rotate_forward ell w k (by omega) hd⟩
  rw [(List.rotate_perm w k).count_eq]
  exact hi

end PathCycleULC
