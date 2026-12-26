import PathCycleULC.Composition

namespace PathCycleULC

/-- The first component is the leading gap, the list comprises
the gaps after successive selected vertices. -/
def runs : List Bool → ℕ × List ℕ
  | [] => (0,[])
  | false::w => let p := runs w; (p.1+1,p.2)
  | true::w => let p := runs w; (0,p.1::p.2)

def render : ℕ → List ℕ → List Bool
  | g, [] => List.replicate g false
  | g, h::hs => List.replicate g false ++ true :: render h hs

theorem runs_replicate_false (g : ℕ) (w : List Bool) :
    runs (List.replicate g false ++ w) = ((runs w).1+g,(runs w).2) := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [List.replicate_succ, List.cons_append, runs, ih]
    simp
    omega

theorem runs_render (g : ℕ) (gs : List ℕ) :
    runs (render g gs) = (g,gs) := by
  induction gs generalizing g with
  | nil =>
    simpa [render, runs] using runs_replicate_false g []
  | cons h hs ih =>
    simp only [render, runs_replicate_false, runs, ih]
    simp

theorem render_runs (w : List Bool) :
    render (runs w).1 (runs w).2 = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false =>
      simp only [runs, render]
      -- The tail gap list determines which render equation applies.
      cases h : (runs w).2 with
      | nil =>
        rw [h] at ih
        simp only [render] at ih ⊢
        rw [List.replicate_succ, ih]
      | cons g gs =>
        rw [h] at ih
        simp only [render] at ih ⊢
        rw [List.replicate_succ, List.cons_append, ih]
    | true =>
      simp [runs, render, ih]

theorem render_length (g : ℕ) (gs : List ℕ) :
    (render g gs).length = g + gs.sum + gs.length := by
  induction gs generalizing g with
  | nil => simp [render]
  | cons h hs ih =>
    simp only [render, List.length_append, List.length_replicate,
      List.length_cons, List.sum_cons, ih]
    omega

theorem false_run_count (g : ℕ) : (List.replicate g false).count true = 0 := by
  induction g with
  | zero => rfl
  | succ g ih => simp [List.replicate_succ, ih]

theorem render_selected (g : ℕ) (gs : List ℕ) :
    (render g gs).count true = gs.length := by
  induction gs generalizing g with
  | nil => simp [render, false_run_count]
  | cons h hs ih =>
    simp [render, List.count_append, ih, false_run_count]

/-- Each binary word has a unique gap representation, including
the all-zero and empty words. -/
def gapEquiv : List Bool ≃ ℕ × List ℕ where
  toFun := runs
  invFun p := render p.1 p.2
  left_inv := render_runs
  right_inv p := runs_render p.1 p.2

end PathCycleULC
