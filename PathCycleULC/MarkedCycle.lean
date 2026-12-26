import PathCycleULC.Rotation

open scoped BigOperators
namespace PathCycleULC

theorem selected_sum (w : List Bool) :
    (∑ j ∈ Finset.range w.length, if w[j]?=some true then 1 else 0) =
      w.count true := by
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [List.length_cons,Finset.sum_range_succ',List.count_cons]
    simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,ih]
    cases b <;> simp

noncomputable def markedWords (ell n i : ℕ) : Finset (List Bool × ℕ) :=
  (cycleWords ell n i ×ˢ Finset.range n).filter (fun p => p.1[p.2]?=some true)

theorem markedWords_mem (ell n i : ℕ) (p : List Bool × ℕ) :
    p ∈ markedWords ell n i ↔ p.1 ∈ cycleWords ell n i ∧ p.2<n ∧ p.1[p.2]?=some true := by
  simp only [markedWords,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  tauto

theorem marked_card (ell n i : ℕ) :
    (markedWords ell n i).card = (cycleWords ell n i).card * i := by
  unfold markedWords
  rw [Finset.card_filter,Finset.sum_product]
  calc
    _ = ∑ w ∈ cycleWords ell n i, i := by
      apply Finset.sum_congr rfl
      intro w hw
      rcases (cycleWords_mem ell n i w).mp hw with ⟨hn,hi,_⟩
      rw [← hn,selected_sum,hi]
    _ = _ := by simp [Finset.sum_const,Nat.nsmul_eq_mul]

def markRotate (p : List Bool × ℕ) : List Bool × ℕ :=
  (p.1.rotate p.2,p.2)

def markUnrotate (n : ℕ) (p : List Bool × ℕ) : List Bool × ℕ :=
  (p.1.rotate (n-p.2),p.2)

theorem markRotate_mem (ell n i : ℕ) (p : List Bool × ℕ)
    (hp : p ∈ markedWords ell n i) :
    markRotate p ∈ anchorWords ell n i ×ˢ Finset.range n := by
  rcases (markedWords_mem ell n i p).mp hp with ⟨hw,hj,hmark⟩
  rcases (cycleWords_mem ell n i p.1).mp hw with ⟨hn,_,_⟩
  refine Finset.mem_product.mpr ⟨?_,Finset.mem_range.mpr hj⟩
  apply Finset.mem_filter.mpr
  refine ⟨cycleWords_rotate ell n i p.2 p.1 hj hw,?_⟩
  dsimp [markRotate]
  rw [List.getElem?_rotate (show 0<p.1.length by omega),zero_add,
    Nat.mod_eq_of_lt (by omega)]
  exact hmark

theorem markUnrotate_mem (ell n i : ℕ) (p : List Bool × ℕ)
    (hp : p ∈ anchorWords ell n i ×ˢ Finset.range n) :
    markUnrotate n p ∈ markedWords ell n i := by
  rcases Finset.mem_product.mp hp with ⟨hw,hj⟩
  have hj' := Finset.mem_range.mp hj
  rcases Finset.mem_filter.mp hw with ⟨hc,hmark⟩
  rcases (cycleWords_mem ell n i p.1).mp hc with ⟨hn,_,_⟩
  apply (markedWords_mem ell n i _).mpr
  refine ⟨?_,hj',?_⟩
  · dsimp [markUnrotate]
    by_cases h0 : p.2=0
    · simpa [h0,← hn] using hc
    · exact cycleWords_rotate ell n i (n-p.2) p.1 (by omega) hc
  · dsimp [markUnrotate]
    rw [List.getElem?_rotate (by omega), show p.2+(n-p.2)=n by omega,
      hn,Nat.mod_self]
    exact hmark

theorem marked_anchor_card (ell n i : ℕ) :
    (markedWords ell n i).card = (anchorWords ell n i).card * n := by
  have hcard : (markedWords ell n i).card = (anchorWords ell n i ×ˢ Finset.range n).card := by
    apply le_antisymm
    · apply Finset.card_le_card_of_injOn markRotate
      · exact markRotate_mem ell n i
      · intro p hp q hq h
        rcases p with ⟨w,j⟩
        rcases q with ⟨v,k⟩
        have hj := congrArg Prod.snd h
        dsimp [markRotate] at hj
        subst k
        have hw := congrArg Prod.fst h
        exact Prod.ext (List.rotate_injective j hw) rfl
    · apply Finset.card_le_card_of_injOn (markUnrotate n)
      · exact markUnrotate_mem ell n i
      · intro p hp q hq h
        rcases p with ⟨w,j⟩
        rcases q with ⟨v,k⟩
        have hj := congrArg Prod.snd h
        dsimp [markUnrotate] at hj
        subst k
        have hw := congrArg Prod.fst h
        exact Prod.ext (List.rotate_injective (n-j) hw) rfl
  simpa only [Finset.card_product,Finset.card_range] using hcard

theorem cycle_words_card (ell n k : ℕ) :
    ((cycleWords ell n (k+1)).card : ℚ) = cycleSeq (2*ell) n (k+1) := by
  have h := (marked_card ell n (k+1)).symm.trans (marked_anchor_card ell n (k+1))
  have hq : ((cycleWords ell n (k+1)).card:ℚ) * ((k+1:ℕ):ℚ) =
      ((anchorWords ell n (k+1)).card:ℚ) * (n:ℚ) := by exact_mod_cast h
  rw [anchor_words_card ell n k] at hq
  simp only [cycleSeq,Nat.succ_ne_zero,if_false]
  have hq' := (eq_div_iff (show ((k+1:ℕ):ℚ) ≠ 0 by positivity)).mpr hq
  rw [hq']
  ring

theorem cycleWords_zero_mem (ell n : ℕ) (w : List Bool) :
    w ∈ cycleWords ell n 0 ↔ w=[] ∧ n=0 := by
  rw [cycleWords_mem]
  constructor
  · rintro ⟨hn,hc,hd⟩
    have hr := render_runs w
    have hlen : (runs w).2.length=0 := by
      rw [← render_selected (runs w).1 (runs w).2,hr,hc]
    have hs : (runs w).2=[] := List.length_eq_zero_iff.mp hlen
    rw [hs,render] at hr
    have hg : (runs w).1=0 := by
      by_contra h
      rw [← hr] at hd
      rcases hd 0 (by simp; omega) with ⟨j,hj,_⟩
      rw [List.getElem?_replicate] at hj
      split at hj <;> simp_all
    rw [hg] at hr
    have hw : w=[] := hr.symm
    exact ⟨hw,by simp [hw] at hn; exact hn.symm⟩
  · rintro ⟨rfl,rfl⟩
    simp [cycleDominates]

theorem cycle_words_card_all (ell n i : ℕ) :
    ((cycleWords ell n i).card : ℚ) = cycleSeq (2*ell) n i := by
  cases i with
  | succ i => exact cycle_words_card ell n i
  | zero =>
    by_cases hn : n=0
    · have hset : cycleWords ell n 0 = {[]} := by
        ext w
        simp [cycleWords_zero_mem,hn]
      rw [hset]
      simp [cycleSeq,hn]
    · have hset : cycleWords ell n 0 = ∅ := by
        ext w
        simp [cycleWords_zero_mem,hn]
      rw [hset]
      simp [cycleSeq,hn]

/-- Galvin–Zhang cycle-power ULC under the actual cyclic-distance
domination predicate on indicator words. -/
theorem cycle_power_domination_ulc (ell n : ℕ) :
    ULC n (fun i => ((cycleWords ell n i).card : ℚ)) := by
  have h := cycle_seq_ulc (2*ell) n
  have hh : (fun i => ((cycleWords ell n i).card : ℚ)) =
      cycleSeq (2*ell) n := funext (cycle_words_card_all ell n)
  rwa [hh]

#print axioms cycle_power_domination_ulc

end PathCycleULC
