import PathCycleULC.GraphPath

namespace PathCycleULC

/-- All words of length n, i.e. all subsets of the n ordered
vertices via their indicator words. -/
def allWords : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n+1 => ((allWords n).image (List.cons false)) ∪
      ((allWords n).image (List.cons true))

theorem allWords_mem (n : ℕ) (w : List Bool) :
    w ∈ allWords n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [allWords]
  | succ n ih =>
    cases w with
    | nil => simp [allWords]
    | cons b w => cases b <;> simp [allWords, ih]

noncomputable def pathWords (ell n i : ℕ) : Finset (List Bool) := by
  classical
  exact (allWords n).filter (fun w => w.count true=i ∧ pathDominates ell w)

theorem pathWords_mem (ell n i : ℕ) (w : List Bool) :
    w ∈ pathWords ell n i ↔ w.length=n ∧ w.count true=i ∧ pathDominates ell w := by
  classical
  simp [pathWords, allWords_mem]

def pack (w : List Bool) : List ℤ :=
  ((runs w).1::(runs w).2).map Int.ofNat

def unpack (xs : List ℤ) : List Bool :=
  match xs with
  | [] => []
  | x::xs => render x.toNat (xs.map Int.toNat)

theorem pack_render (g : ℕ) (gs : List ℕ) :
    pack (render g gs) = (g::gs).map Int.ofNat := by
  simp [pack,runs_render]

theorem unpack_pack (w : List Bool) : unpack (pack w) = w := by
  simp only [pack, List.map_cons, unpack, Int.toNat_natCast, List.map_map]
  have h : List.map (Int.toNat ∘ Int.ofNat) (runs w).2 = (runs w).2 := by
    have h' : Int.toNat ∘ Int.ofNat = id := by
      funext n
      rfl
    rw [h',List.map_id]
  rw [h]
  change render (runs w).1 (runs w).2 = w
  exact render_runs w

theorem comp_nonneg {xs : List ℤ} {cs : List ℕ}
    (h : List.Forall₂ (fun x (d:ℕ) => 0≤x ∧ x≤(d:ℤ)) xs cs) :
    ∀ x ∈ xs, 0 ≤ x := by
  induction h with
  | nil => simp
  | cons h₁ h₂ ih =>
    intro z hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl|hz
    · exact h₁.1
    · exact ih z hz

theorem pack_unpack (xs : List ℤ) (hne : xs ≠ [])
    (hpos : ∀ x ∈ xs, 0 ≤ x) : pack (unpack xs) = xs := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    simp only [unpack,pack_render,List.map_cons,List.map_map]
    congr 1
    · exact Int.toNat_of_nonneg (hpos x (by simp))
    · have h : List.map (Int.ofNat ∘ Int.toNat) xs = List.map id xs := by
        apply List.map_congr_left
        intro z hz
        exact Int.toNat_of_nonneg (hpos z (by simp [hz]))
      simpa using h

theorem cast_sum (xs : List ℕ) : (xs.map Int.ofNat).sum = (xs.sum : ℤ) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem tail_forall (ell h : ℕ) (hs : List ℕ) :
    List.Forall₂ (fun x (d:ℕ) => 0≤x ∧ x≤(d:ℤ))
      ((h::hs).map Int.ofNat) (List.replicate hs.length (2*ell) ++ [ell]) ↔
        tailCaps ell h hs := by
  induction hs generalizing h with
  | nil => simp [tailCaps, List.forall₂_cons]
  | cons x xs ih =>
    simp only [List.length_cons,List.replicate_succ,List.cons_append,List.map_cons,
      List.forall₂_cons,tailCaps]
    simp only [Int.ofNat_eq_coe, Int.natCast_nonneg, Int.ofNat_le, true_and]
    exact and_congr_right fun _ => ih x

def pathCaps (ell k : ℕ) : List ℕ := ell:: (List.replicate k (2*ell) ++ [ell])

theorem render_path_comp (ell n k g : ℕ) (gs : List ℕ) :
    render g gs ∈ pathWords ell n (k+1) ↔
      (g::gs).map Int.ofNat ∈ compositions (pathCaps ell k) ((n:ℤ)-(k+1:ℕ)) := by
  rw [pathWords_mem, render_length, render_selected, comp_mem]
  cases gs with
  | nil =>
    constructor
    · intro h; simp at h
    · rintro ⟨h,_⟩
      have hh := h.length_eq
      simp [pathCaps] at hh
    -- no selection means no positive-rank composition
  | cons h hs =>
    rw [path_domination_gap_iff]
    constructor
    · rintro ⟨hn,hk,hg,ht⟩
      have hh : hs.length=k := by simp at hk; omega
      constructor
      · unfold pathCaps
        simp only [List.map_cons, List.forall₂_cons, Int.ofNat_eq_coe,
          Int.natCast_nonneg, Int.ofNat_le, true_and]
        refine ⟨hg,?_⟩
        rw [← hh]
        exact (tail_forall ell h hs).mpr ht
      · rw [cast_sum]
        simp only [List.sum_cons] at hn ⊢
        omega
    · rintro ⟨hcap,hsum⟩
      have hh := hcap.length_eq
      simp [pathCaps] at hh
      have hh' : hs.length=k := by omega
      constructor
      · rw [cast_sum] at hsum
        simp only [List.sum_cons, List.length_cons] at hsum ⊢
        omega
      · refine ⟨by simp [hh'],?_⟩
        unfold pathCaps at hcap
        simp only [List.map_cons,List.forall₂_cons,Int.ofNat_eq_coe,
          Int.natCast_nonneg,Int.ofNat_le,true_and] at hcap
        refine ⟨hcap.1,?_⟩
        apply (tail_forall ell h hs).mp
        rw [hh']
        exact hcap.2

theorem path_word_comp (ell n k : ℕ) (w : List Bool) :
    w ∈ pathWords ell n (k+1) ↔
      pack w ∈ compositions (pathCaps ell k) ((n:ℤ)-(k+1:ℕ)) := by
  have h := render_path_comp ell n k (runs w).1 (runs w).2
  rw [render_runs] at h
  exact h

theorem path_words_card (ell n k : ℕ) :
    ((pathWords ell n (k+1)).card : ℚ) = pathSeq ell ell (2*ell) n (k+1) := by
  let C := compositions (pathCaps ell k) ((n:ℤ)-(k+1:ℕ))
  have hcard : (pathWords ell n (k+1)).card = C.card := by
    apply le_antisymm
    · apply Finset.card_le_card_of_injOn pack
      · intro w hw
        exact (path_word_comp ell n k w).mp hw
      · intro w hw v hv h
        simpa only [unpack_pack] using congrArg unpack h
    · apply Finset.card_le_card_of_injOn unpack
      · intro xs hx
        have hm := (comp_mem _ _ _).mp hx
        have hne : xs ≠ [] := by
          intro heq
          have hl := hm.1.length_eq
          simp [heq,pathCaps] at hl
        have hp := pack_unpack xs hne (comp_nonneg hm.1)
        apply (path_word_comp ell n k _).mpr
        simpa only [hp] using hx
      · intro xs hx ys hy h
        have left (zs : List ℤ) (hz : zs ∈ C) : pack (unpack zs) = zs := by
          have hm := (comp_mem _ _ _).mp hz
          apply pack_unpack zs
          · intro heq
            have hl := hm.1.length_eq
            simp [heq,pathCaps] at hl
          · exact comp_nonneg hm.1
        simpa only [left xs hx,left ys hy] using congrArg pack h
  rw [hcard]
  unfold C
  rw [compositions_card]
  simp only [pathSeq, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, pathGapCount, pathCaps]
  simpa using coeff_perm ((List.perm_middle (a:=ell) (l₁:=List.replicate k (2*ell)) (l₂:=[])).cons ell) ((n:ℤ)-(k+1:ℕ))



theorem pathWords_zero_mem (ell n : ℕ) (w : List Bool) :
    w ∈ pathWords ell n 0 ↔ w=[] ∧ n=0 := by
  rw [pathWords_mem]
  constructor
  · rintro ⟨hn,hc,hd⟩
    have hr := render_runs w
    have hlen : (runs w).2.length = 0 := by
      rw [← render_selected (runs w).1 (runs w).2,hr,hc]
    have hs : (runs w).2=[] := List.length_eq_zero_iff.mp hlen
    rw [hs,render] at hr
    have hg : (runs w).1=0 := by
      by_contra h
      rw [← hr] at hd
      rcases hd 0 (by simp; omega) with hleft | ⟨j,hj,_,_⟩
      · exact Bool.false_ne_true hleft.1
      · rw [List.getElem?_replicate] at hj
        split at hj <;> simp_all
    rw [hg] at hr
    have hw : w=[] := hr.symm
    exact ⟨hw,by simp [hw] at hn; exact hn.symm⟩
  · rintro ⟨rfl,rfl⟩
    simp [pathDominates,covers]

theorem path_words_card_all (ell n i : ℕ) :
    ((pathWords ell n i).card : ℚ) = pathSeq ell ell (2*ell) n i := by
  cases i with
  | succ i => exact path_words_card ell n i
  | zero =>
    by_cases hn : n=0
    · have hset : pathWords ell n 0 = {[]} := by
        ext w
        simp [pathWords_zero_mem,hn]
      rw [hset]
      simp [pathSeq,hn]
    · have hset : pathWords ell n 0 = ∅ := by
        ext w
        simp [pathWords_zero_mem,hn]
      rw [hset]
      simp [pathSeq,hn]

/-- Galvin–Zhang path-power ULC, in the natural indicator-word
representation of subsets of a finite ordered path. The domination
predicate uses actual graph distances, not the gap formula. -/
theorem path_power_domination_ulc (ell n : ℕ) :
    ULC n (fun i => ((pathWords ell n i).card : ℚ)) := by
  have h := path_seq_ulc ell ell (2*ell) n (by omega) (by omega)
  have hh : (fun i => ((pathWords ell n i).card : ℚ)) =
      pathSeq ell ell (2*ell) n := funext (path_words_card_all ell n)
  rwa [hh]

#print axioms path_power_domination_ulc

end PathCycleULC
