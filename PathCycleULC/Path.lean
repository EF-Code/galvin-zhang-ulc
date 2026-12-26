import PathCycleULC.Moment
import PathCycleULC.WeightedEndpoint

namespace PathCycleULC

def pathGapCount (e f d m : ℕ) (r : ℤ) : ℚ :=
  coeff (e::f::List.replicate m d) r

/-- m is the number of remaining interior gaps after designating
one interior and one endpoint gap. -/
def leftSuccess (e f d m : ℕ) (r : ℤ) : ℚ :=
  success e d e (f::List.replicate m d) r

/-- m is the number of remaining interior gaps after designating
two interior gaps. -/
def insideSuccess (e f d m : ℕ) (r : ℤ) : ℚ :=
  success d d d (e::f::List.replicate m d) r

theorem path_count_swap (e f d m : ℕ) (r : ℤ) :
    pathGapCount e f d m r = pathGapCount f e d m r :=
  coeff_cons_swap e f _ r

theorem left_mono (e f d k : ℕ) (r : ℤ) :
    leftSuccess e f d k (r+1) * pathGapCount e f d (k+2) r ≤
      leftSuccess e f d (k+1) r * pathGapCount e f d (k+1) (r+1) := by
  have h := success_mono e d e d (f::List.replicate k d) r
  have h1 : coeff (e::d::d::f::List.replicate k d) r =
      pathGapCount e f d (k+2) r := by
    unfold pathGapCount
    simp only [List.replicate_succ]
    apply coeff_perm
    apply List.Perm.cons
    exact (List.perm_middle (a:=f) (l₁:=[d,d]) (l₂:=List.replicate k d))
  have h2 : coeff (e::d::f::List.replicate k d) (r+1) =
      pathGapCount e f d (k+1) (r+1) := by
    unfold pathGapCount
    simp only [List.replicate_succ]
    exact coeff_perm ((List.Perm.swap f d _).cons e) _
  have h3 : success e d e (d::f::List.replicate k d) r =
      leftSuccess e f d (k+1) r := by
    unfold leftSuccess
    simp only [List.replicate_succ]
    exact success_perm e d e (List.Perm.swap f d _) r
  rw [h1,h2,h3] at h
  exact h

theorem inside_mono (e f d k : ℕ) (r : ℤ) :
    insideSuccess e f d k (r+1) * pathGapCount e f d (k+3) r ≤
      insideSuccess e f d (k+1) r * pathGapCount e f d (k+2) (r+1) := by
  have h := success_mono d d d d (e::f::List.replicate k d) r
  have hp : (d::e::f::List.replicate k d).Perm (e::f::d::List.replicate k d) :=
    (List.perm_middle (a:=d) (l₁:=[e,f]) (l₂:=List.replicate k d)).symm
  have h1 : coeff (d::d::d::e::f::List.replicate k d) r =
      pathGapCount e f d (k+3) r := by
    unfold pathGapCount
    simp only [List.replicate_succ]
    apply coeff_perm
    exact ((List.Perm.swap e d _).cons d |>.cons d).trans
      (((List.perm_middle (a:=e) (l₁:=[d,d]) (l₂:=d::f::List.replicate k d))).trans
        (List.perm_middle (a:=f) (l₁:=[d,d,d]) (l₂:=List.replicate k d) |>.cons e))
  have h2 : coeff (d::d::e::f::List.replicate k d) (r+1) =
      pathGapCount e f d (k+2) (r+1) := by
    unfold pathGapCount
    simp only [List.replicate_succ]
    apply coeff_perm
    exact (List.perm_middle (a:=e) (l₁:=[d,d]) (l₂:=f::List.replicate k d)).trans
      ((List.perm_middle (a:=f) (l₁:=[d,d]) (l₂:=List.replicate k d)).cons e)
  have h3 : success d d d (d::e::f::List.replicate k d) r =
      insideSuccess e f d (k+1) r := by
    unfold insideSuccess
    simpa only [List.replicate_succ] using success_perm d d d hp r
  rw [h1,h2,h3] at h
  exact h

theorem left_le_inside (e f d k : ℕ) (he : e ≤ d) (r : ℤ) :
    leftSuccess e f d (k+1) r ≤ insideSuccess e f d k r := by
  have h := endpoint_success_le e d he (f::List.replicate k d) r
  have h1 : success e d e (d::f::List.replicate k d) r =
      leftSuccess e f d (k+1) r := by
    unfold leftSuccess
    simp only [List.replicate_succ]
    exact success_perm e d e (List.Perm.swap f d _) r
  rwa [h1] at h

theorem inside_swap (e f d k : ℕ) (r : ℤ) :
    insideSuccess e f d k r = insideSuccess f e d k r :=
  success_perm d d d (List.Perm.swap f e _) r

theorem path_deletion_identity (e f d k : ℕ) (he : e ≤ d) (hf : f ≤ d) (r : ℤ) :
    (k : ℚ) * insideSuccess e f d (k-1) r +
      leftSuccess e f d k r + leftSuccess f e d k r =
        ((r+1 : ℤ):ℚ) * pathGapCount e f d k (r+1) := by
  unfold leftSuccess insideSuccess pathGapCount
  rw [success_moment d d d _ _ le_rfl le_rfl,
      success_moment e d e _ _ le_rfl he,
      success_moment f d f _ _ le_rfl hf]
  have h := sumMoments_total (e::f::List.replicate k d) (r+1)
  simp only [sumMoments, List.nil_append, List.singleton_append] at h
  cases k with
  | zero =>
    simp [sumMoments] at h ⊢
    exact h
  | succ k =>
    rw [sumMoments_replicate d k [f,e]] at h
    have hs : moment d ([f,e]++List.replicate k d) (r+1) =
        moment d (e::f::List.replicate k d) (r+1) :=
      moment_perm d (List.Perm.swap e f _) _
    rw [hs] at h
    simp only [Nat.add_sub_cancel] 
    linarith

/-- Rank weighting inequality, separate from all combinatorics. -/
theorem weight_mix (k : ℕ) (Al Ah Bl Bh L H : ℚ)
    (hL : 0 ≤ L)
    (hA : 0 < k → Al*H ≤ Ah*L)
    (hB : Bl*H ≤ Bh*L)
    (hBh : Bh ≤ 2*Ah) :
    ((k:ℚ)+3) * ((k:ℚ)*Al+Bl)*H ≤
      ((k:ℚ)+2)*(((k:ℚ)+1)*Ah+Bh)*L := by
  have hk : 0 ≤ (k:ℚ) := by positivity
  have hAc : (k:ℚ) * (Al*H) ≤ (k:ℚ) * (Ah*L) := by
    cases k with
    | zero => simp
    | succ k => exact mul_le_mul_of_nonneg_left (hA (by omega)) hk
  have hsum := add_le_add hAc hB
  have h₁ := mul_le_mul_of_nonneg_left hsum (show 0 ≤ (k:ℚ)+3 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hBh hL
  nlinarith only [h₁,h₂]

/-- ULC of the path gap coefficients at central selected rank k+2,
including the boundary where the lower rank has no interior deletions. -/
theorem path_gap_ulc (e f d k : ℕ) (he : e ≤ d) (hf : f ≤ d) (r : ℤ) :
    ((k+2 : ℕ):ℚ) * ((r+1 : ℤ):ℚ) * (pathGapCount e f d (k+1) (r+1))^2 ≥
    ((k+3 : ℕ):ℚ) * ((r+2 : ℤ):ℚ) *
      pathGapCount e f d k (r+2) * pathGapCount e f d (k+2) r := by
  let L := pathGapCount e f d (k+1) (r+1)
  let H := pathGapCount e f d (k+2) r
  let Al := insideSuccess e f d (k-1) (r+1)
  let Ah := insideSuccess e f d k r
  let Bl := leftSuccess e f d k (r+1) + leftSuccess f e d k (r+1)
  let Bh := leftSuccess e f d (k+1) r + leftSuccess f e d (k+1) r
  have hA : 0 < k → Al*H ≤ Ah*L := by
    intro hk
    dsimp [Al,Ah,H,L]
    cases k with
    | zero => omega
    | succ n => simpa only [Nat.add_sub_cancel] using inside_mono e f d n r
  have hl := left_mono e f d k r
  have hr := left_mono f e d k r
  rw [path_count_swap f e d (k+2) r, path_count_swap f e d (k+1) (r+1)] at hr
  have hB : Bl*H ≤ Bh*L := by
    dsimp [Bl,Bh,L,H]
    simpa only [add_mul] using add_le_add hl hr
  have hBh : Bh ≤ 2*Ah := by
    have h1 := left_le_inside e f d k he r
    have h2 := left_le_inside f e d k hf r
    rw [inside_swap f e d k r] at h2
    dsimp [Bh,Ah]
    linarith
  have h := weight_mix k Al Ah Bl Bh L H (coeff_nonneg _ _) hA hB hBh
  have hlow := path_deletion_identity e f d k he hf (r+1)
  have hhigh := path_deletion_identity e f d (k+1) he hf r
  change (k:ℚ) * Al + leftSuccess e f d k (r+1) + leftSuccess f e d k (r+1) =
    ((r+1+1:ℤ):ℚ) * pathGapCount e f d k (r+1+1) at hlow
  have hlow' : (k:ℚ)*Al + Bl = ((r+2:ℤ):ℚ)*pathGapCount e f d k (r+2) := by
    dsimp [Bl]
    have heq : r+1+1=r+2 := by omega
    rw [← heq]
    linarith only [hlow]
  have hhigh' : ((k:ℚ)+1)*Ah + Bh = ((r+1:ℤ):ℚ)*L := by
    dsimp [Ah,Bh,L]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hhigh
    linarith only [hhigh]
  rw [hlow',hhigh'] at h
  dsimp [L,H] at h
  push_cast at h ⊢
  nlinarith only [h]

end PathCycleULC
