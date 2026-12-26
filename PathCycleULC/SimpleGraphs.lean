import PathCycleULC.MarkedCycle
import Mathlib.Combinatorics.SimpleGraph.Basic

open scoped BigOperators
namespace PathCycleULC

/-- The ell-th power of the ordinary n-vertex path. -/
def pathPower (ell n : ℕ) : SimpleGraph (Fin n) where
  Adj v u := v ≠ u ∧ v.val ≤ u.val + ell ∧ u.val ≤ v.val + ell
  symm := by intro v u h; exact ⟨h.1.symm,h.2.2,h.2.1⟩
  loopless := by intro v h; exact h.1 rfl

/-- The ell-th power of the ordinary n-vertex cycle. -/
def cyclePower (ell n : ℕ) : SimpleGraph (Fin n) where
  Adj v u := v ≠ u ∧ cycleClose ell n v.val u.val
  symm := by intro v u h; refine ⟨h.1.symm,?_⟩; unfold cycleClose at *; tauto
  loopless := by intro v h; exact h.1 rfl

def dominates {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ v, ∃ u ∈ S, v=u ∨ G.Adj v u

noncomputable def dominatingSets {n : ℕ} (G : SimpleGraph (Fin n)) (i : ℕ) :
    Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter (fun S => S.card=i ∧ dominates G S)

theorem dominatingSets_mem {n : ℕ} (G : SimpleGraph (Fin n)) (i : ℕ)
    (S : Finset (Fin n)) :
    S ∈ dominatingSets G i ↔ S.card=i ∧ dominates G S := by
  classical
  simp [dominatingSets]

def wordOfSet {n : ℕ} (S : Finset (Fin n)) : List Bool :=
  List.ofFn fun v => decide (v ∈ S)

def setOfWord (n : ℕ) (w : List Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun v : Fin n => w[v.val]?=some true)

theorem wordOfSet_len {n : ℕ} (S : Finset (Fin n)) :
    (wordOfSet S).length=n := List.length_ofFn

theorem wordOfSet_get {n : ℕ} (S : Finset (Fin n)) (v : Fin n) :
    (wordOfSet S)[v.val]?=some true ↔ v ∈ S := by
  simp [wordOfSet,List.getElem?_ofFn,v.isLt]

theorem set_word_inverse {n : ℕ} (S : Finset (Fin n)) :
    setOfWord n (wordOfSet S)=S := by
  ext v
  simp [setOfWord,wordOfSet_get]

theorem word_set_inverse {n : ℕ} (w : List Bool) (hn : w.length=n) :
    wordOfSet (setOfWord n w)=w := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i<n
  · rw [wordOfSet,List.getElem?_ofFn,dif_pos hi]
    have hw : i<w.length := by omega
    rw [List.getElem?_eq_getElem hw]
    simp [setOfWord,List.getElem?_eq_getElem hw]
  · rw [wordOfSet,List.getElem?_ofFn,dif_neg hi]
    exact (List.getElem?_eq_none (by omega)).symm

theorem wordOfSet_count {n : ℕ} (S : Finset (Fin n)) :
    (wordOfSet S).count true=S.card := by
  have hset : S.image Fin.val =
      (Finset.range n).filter (fun j => (wordOfSet S)[j]?=some true) := by
    ext j
    simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v.isLt,(wordOfSet_get S v).mpr hv⟩
    · rintro ⟨hj,hs⟩
      exact ⟨⟨j,hj⟩,(wordOfSet_get S ⟨j,hj⟩).mp hs,rfl⟩
  have h := congrArg Finset.card hset
  rw [Finset.card_image_of_injective _ Fin.val_injective,Finset.card_filter] at h
  have hsum := selected_sum (wordOfSet S)
  rw [wordOfSet_len] at hsum
  exact hsum.symm.trans h.symm

theorem path_graph_domination_iff (ell n : ℕ) (S : Finset (Fin n)) :
    dominates (pathPower ell n) S ↔ pathDominates ell (wordOfSet S) := by
  unfold dominates pathDominates covers covered
  simp only [Bool.false_eq_true, false_and, false_or,wordOfSet_len]
  constructor
  · intro h i hi
    rcases h ⟨i,hi⟩ with ⟨u,hu,heq | hadj⟩
    · have hv := congrArg Fin.val heq
      change i = u.val at hv
      exact ⟨u.val,(wordOfSet_get S u).mpr hu,by omega,by omega⟩
    · exact ⟨u.val,(wordOfSet_get S u).mpr hu,hadj.2.1,hadj.2.2⟩
  · intro h v
    rcases h v.val v.isLt with ⟨j,hj,ha,hb⟩
    have ht := (List.getElem?_eq_some_iff.mp hj).1
    rw [wordOfSet_len] at ht
    let u : Fin n := ⟨j,ht⟩
    refine ⟨u,(wordOfSet_get S u).mp hj,?_⟩
    by_cases heq : v=u
    · exact Or.inl heq
    · exact Or.inr ⟨heq,ha,hb⟩

theorem cycle_graph_domination_iff (ell n : ℕ) (S : Finset (Fin n)) :
    dominates (cyclePower ell n) S ↔ cycleDominates ell (wordOfSet S) := by
  unfold dominates cycleDominates
  simp only [wordOfSet_len]
  constructor
  · intro h i hi
    rcases h ⟨i,hi⟩ with ⟨u,hu,heq | hadj⟩
    · have hv := congrArg Fin.val heq
      change i = u.val at hv
      exact ⟨u.val,(wordOfSet_get S u).mpr hu,Or.inl ⟨by omega,by omega⟩⟩
    · exact ⟨u.val,(wordOfSet_get S u).mpr hu,hadj.2⟩
  · intro h v
    rcases h v.val v.isLt with ⟨j,hj,hc⟩
    have ht := (List.getElem?_eq_some_iff.mp hj).1
    rw [wordOfSet_len] at ht
    let u : Fin n := ⟨j,ht⟩
    refine ⟨u,(wordOfSet_get S u).mp hj,?_⟩
    by_cases heq : v=u
    · exact Or.inl heq
    · exact Or.inr ⟨heq,hc⟩

theorem count_word_equiv {n : ℕ} (G : SimpleGraph (Fin n)) (i : ℕ)
    (W : Finset (List Bool)) (P : List Bool → Prop)
    (hW : ∀ w, w∈W ↔ w.length=n ∧ w.count true=i ∧ P w)
    (hG : ∀ S, dominates G S ↔ P (wordOfSet S)) :
    (dominatingSets G i).card = W.card := by
  apply le_antisymm
  · apply Finset.card_le_card_of_injOn wordOfSet
    · intro S hS
      rcases (dominatingSets_mem G i S).mp hS with ⟨hi,hd⟩
      exact (hW _).mpr ⟨wordOfSet_len S,(wordOfSet_count S).trans hi,(hG S).mp hd⟩
    · intro S hS T hT heq
      simpa only [set_word_inverse] using congrArg (setOfWord n) heq
  · apply Finset.card_le_card_of_injOn (setOfWord n)
    · intro w hw
      rcases (hW w).mp hw with ⟨hn,hi,hd⟩
      have h : wordOfSet (setOfWord n w)=w := word_set_inverse w hn
      apply (dominatingSets_mem G i _).mpr
      constructor
      · rw [← wordOfSet_count (setOfWord n w),h]
        exact hi
      · apply (hG _).mpr
        rwa [h]
    · intro w hw v hv heq
      have h1 := word_set_inverse w (hW w |>.mp hw |>.1)
      have h2 := word_set_inverse v (hW v |>.mp hv |>.1)
      simpa only [h1,h2] using congrArg wordOfSet heq

/-- The coefficient of x^i in the graph domination polynomial. -/
noncomputable def dominationCoefficient {n : ℕ} (G : SimpleGraph (Fin n)) (i : ℕ) : ℚ :=
  ((dominatingSets G i).card:ℚ)

theorem path_power_ulc (ell n : ℕ) :
    ULC n (dominationCoefficient (pathPower ell n)) := by
  have h : dominationCoefficient (pathPower ell n) =
      fun i => ((pathWords ell n i).card : ℚ) := by
    funext i
    unfold dominationCoefficient
    rw [count_word_equiv _ _ _ _ (pathWords_mem ell n i) (path_graph_domination_iff ell n)]
  rw [h]
  exact path_power_domination_ulc ell n

theorem cycle_power_ulc (ell n : ℕ) :
    ULC n (dominationCoefficient (cyclePower ell n)) := by
  have h : dominationCoefficient (cyclePower ell n) =
      fun i => ((cycleWords ell n i).card : ℚ) := by
    funext i
    unfold dominationCoefficient
    rw [count_word_equiv _ _ _ _ (cycleWords_mem ell n i) (cycle_graph_domination_iff ell n)]
  rw [h]
  exact cycle_power_domination_ulc ell n

#print axioms path_power_ulc
#print axioms cycle_power_ulc

end PathCycleULC
