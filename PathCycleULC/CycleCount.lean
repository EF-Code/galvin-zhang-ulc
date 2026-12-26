import PathCycleULC.GraphCycle
import Mathlib.Data.List.Rotate

open scoped BigOperators
namespace PathCycleULC

noncomputable def cycleWords (ell n i : ℕ) : Finset (List Bool) := by
  classical
  exact (allWords n).filter (fun w => w.count true=i ∧ cycleDominates ell w)

theorem cycleWords_mem (ell n i : ℕ) (w : List Bool) :
    w ∈ cycleWords ell n i ↔ w.length=n ∧ w.count true=i ∧ cycleDominates ell w := by
  classical
  simp [cycleWords,allWords_mem]

noncomputable def anchorWords (ell n i : ℕ) : Finset (List Bool) :=
  (cycleWords ell n i).filter (fun w => w[0]?=some true)

theorem anchorWords_mem (ell n i : ℕ) (w : List Bool) :
    w ∈ anchorWords ell n i ↔ w.length=n ∧ w.count true=i ∧ cycleDominates ell w ∧ w[0]?=some true := by
  simp only [anchorWords,Finset.mem_filter,cycleWords_mem]
  tauto

theorem replicate_forall (d k : ℕ) (xs : List ℕ) :
    List.Forall₂ (fun x (cap:ℕ) => 0≤x ∧ x≤(cap:ℤ)) (xs.map Int.ofNat) (List.replicate k d) ↔
      xs.length=k ∧ ∀ x ∈ xs, x≤d := by
  induction k generalizing xs with
  | zero => cases xs <;> simp
  | succ k ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      simp only [List.map_cons,List.replicate_succ,List.forall₂_cons,List.length_cons,
        Nat.add_right_cancel_iff, List.mem_cons, Int.ofNat_eq_coe,Int.natCast_nonneg,
        Int.ofNat_le,true_and, ih]
      aesop

theorem anchor_render_comp (ell n k g : ℕ) (gs : List ℕ) :
    (true::render g gs) ∈ anchorWords ell n (k+1) ↔
      (g::gs).map Int.ofNat ∈ compositions (List.replicate (k+1) (2*ell)) ((n:ℤ)-(k+1:ℕ)) := by
  rw [anchorWords_mem, comp_mem, replicate_forall, cast_sum,
    cycle_domination_gap_iff]
  simp only [List.length_cons,render_length, List.count_cons, render_selected,
    beq_self_eq_true, if_true, List.getElem?_cons_zero,true_and, and_true, List.sum_cons]
  constructor
  · rintro ⟨hn,hk,hcap⟩
    exact ⟨⟨by omega,hcap⟩,by omega⟩
  · rintro ⟨⟨hk,hcap⟩,hs⟩
    exact ⟨by omega,by omega,hcap⟩

theorem anchor_comp (ell n k : ℕ) (v : List Bool) :
    (true::v) ∈ anchorWords ell n (k+1) ↔
      pack v ∈ compositions (List.replicate (k+1) (2*ell)) ((n:ℤ)-(k+1:ℕ)) := by
  have h := anchor_render_comp ell n k (runs v).1 (runs v).2
  rw [render_runs] at h
  exact h

def anchorPack (w : List Bool) : List ℤ := pack w.tail

def anchorUnpack (xs : List ℤ) : List Bool := true::unpack xs

theorem anchor_words_card (ell n k : ℕ) :
    ((anchorWords ell n (k+1)).card : ℚ) =
      cycleGapCount (2*ell) (k+1) ((n:ℤ)-(k+1:ℕ)) := by
  let C := compositions (List.replicate (k+1) (2*ell)) ((n:ℤ)-(k+1:ℕ))
  have hcard : (anchorWords ell n (k+1)).card = C.card := by
    apply le_antisymm
    · apply Finset.card_le_card_of_injOn anchorPack
      · intro w hw
        have h := (anchorWords_mem ell n (k+1) w).mp hw
        cases w with
        | nil => simp at h
        | cons b v =>
          cases b with
          | false => simp at h
          | true => exact (anchor_comp ell n k v).mp hw
      · intro w hw v hv h
        have left (w : List Bool) (hw : w ∈ anchorWords ell n (k+1)) :
            anchorUnpack (anchorPack w) = w := by
          have hh := (anchorWords_mem ell n (k+1) w).mp hw
          cases w with
          | nil => simp at hh
          | cons b v => cases b <;> simp_all [anchorPack,anchorUnpack,unpack_pack]
        simpa only [left w hw,left v hv] using congrArg anchorUnpack h
    · apply Finset.card_le_card_of_injOn anchorUnpack
      · intro xs hx
        have hm := (comp_mem _ _ _).mp hx
        have hne : xs ≠ [] := by
          intro heq
          have hl := hm.1.length_eq
          simp [heq] at hl
        have hp := pack_unpack xs hne (comp_nonneg hm.1)
        apply (anchor_comp ell n k _).mpr
        simpa only [hp] using hx
      · intro xs hx ys hy h
        have left (zs : List ℤ) (hz : zs ∈ C) : anchorPack (anchorUnpack zs) = zs := by
          have hm := (comp_mem _ _ _).mp hz
          apply pack_unpack zs
          · intro heq
            have hl := hm.1.length_eq
            simp [heq] at hl
          · exact comp_nonneg hm.1
        simpa only [left xs hx,left ys hy] using congrArg anchorPack h
  rw [hcard]
  unfold C cycleGapCount
  exact compositions_card _ _

end PathCycleULC
