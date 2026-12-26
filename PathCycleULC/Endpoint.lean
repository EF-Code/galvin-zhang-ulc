import Mathlib.Tactic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval

namespace PathCycleULC

/-- The shifted swap from the endpoint-deletion injection. It is
an involution even on the full integer lattice. -/
def shiftedSwap (c : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  if c ≤ p.2 ∧ 0 ≤ p.1 then (p.2 - c, p.1 + c) else p

theorem shiftedSwap_involutive (c : ℤ) : Function.Involutive (shiftedSwap c) := by
  intro p
  rcases p with ⟨x,z⟩
  by_cases h : c ≤ z ∧ 0 ≤ x
  · have h' : c ≤ x + c ∧ 0 ≤ z - c := by omega
    simp [shiftedSwap, h, h']
  · simp [shiftedSwap, h]

theorem shiftedSwap_preserves (e d x y z : ℤ) (hed : e ≤ d)
    (hx : 0 ≤ x ∧ x ≤ e) 
    (hz : 0 ≤ z ∧ z ≤ d) (hs : x + y ≤ e - 1) :
    let p := shiftedSwap (d-e) (x,z)
    (0 ≤ p.1 ∧ p.1 ≤ e) ∧ (0 ≤ p.2 ∧ p.2 ≤ d) ∧
      p.1 + y + p.2 = x + y + z ∧ y + p.2 ≤ d - 1 := by
  dsimp only
  unfold shiftedSwap
  split <;> simp_all <;> omega



/-- Permute the endpoint gap and second interior gap, keeping the
first interior gap unchanged. -/
def tripleSwap (c : ℤ) (p : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let q := shiftedSwap c (p.1, p.2.2)
  (q.1, p.2.1, q.2)

theorem tripleSwap_involutive (c : ℤ) :
    Function.Involutive (tripleSwap c) := by
  intro p
  rcases p with ⟨x,y,z⟩
  have h := shiftedSwap_involutive c (x,z)
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext h1 (Prod.ext rfl h2)

/-- Uniform bounded triples with fixed sum; the other gaps may be
held fixed, as in the endpoint comparison of the ULC argument. -/
def triples (e d r : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  ((Finset.Icc 0 e) ×ˢ ((Finset.Icc 0 d) ×ˢ (Finset.Icc 0 d))).filter
    (fun p => p.1 + p.2.1 + p.2.2 = r)

theorem endpoint_card_le (e d r : ℤ) (hed : e ≤ d) :
    ((triples e d r).filter (fun p => p.1 + p.2.1 ≤ e - 1)).card ≤
    ((triples e d r).filter (fun p => p.2.1 + p.2.2 ≤ d - 1)).card := by
  apply Finset.card_le_card_of_injOn (tripleSwap (d-e))
  · intro p hp
    rcases p with ⟨x,y,z⟩
    simp only [triples, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Prod.fst, Prod.snd] at hp ⊢
    rcases hp with ⟨⟨⟨hx,hy,hz⟩,hr⟩,hs⟩
    have h := shiftedSwap_preserves e d x y z hed hx hz hs
    dsimp at h
    rcases h with ⟨hx',hz',hr',hs'⟩
    exact ⟨⟨⟨hx',hy,hz'⟩,hr'.trans hr⟩,hs'⟩
  · exact (tripleSwap_involutive (d-e)).injective.injOn

end PathCycleULC

#print axioms PathCycleULC.endpoint_card_le
