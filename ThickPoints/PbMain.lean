import ThickPoints.PbConcat
import ThickPoints.PbGlue

/-! Chaining along a curve (step P2a). The steps P2b, P2c are in `PbConcat.lean`, `PbGlue.lean`. -/

set_option autoImplicit false
noncomputable section
open Filter Topology Set
open PositiveQMetric
open scoped unitInterval NNReal

namespace ThickPoints.Pb

/-- **Chaining along a curve**, general form: metric space, target any topological space, and the set `G x y` may depend on both points of the short pair.
For every time `u` there are the two ends `s ≤ u ≤ s'` of a short piece of `P`: both within `δ` of `P u` and of each other, and `P' u ∈ G (P s) (P s')`. -/
theorem exists_chain {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y] (P : C(I, X)) (δ : ℝ) (f : X → Y) (G : X → X → Set Y) (hδ : 0 < δ)
    (h : ∀ x ∈ range P, ∀ y ∈ range P, dist x y ≤ δ → ∃ γ : Path (f x) (f y), ∀ t, γ t ∈ G x y) :
    ∃ P' : C(I, Y), P' 0 = f (P 0) ∧ P' 1 = f (P 1) ∧
      ∀ u, ∃ s s', s ≤ u ∧ u ≤ s' ∧ dist (P u) (P s) ≤ δ ∧ dist (P u) (P s') ≤ δ ∧ dist (P s) (P s') ≤ δ ∧ P' u ∈ G (P s) (P s') := by
  obtain ⟨τ, hτ, hP⟩ := exists_step P hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / τ)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hNτ : 1 / (N : ℝ) ≤ τ := by
    rw [div_lt_iff₀ hτ] at hN; rw [div_le_iff₀ hN0]; linarith
  let a : ℕ → I := fun n => projIcc 0 1 zero_le_one ((n : ℝ) / N)
  have ha : ∀ n : ℕ, (a n : ℝ) = min (1 : ℝ) ((n : ℝ) / N) := fun n => by
    simp only [a, coe_projIcc]; exact max_eq_right (le_min zero_le_one (by positivity))
  have hstep : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) / N = n / N + 1 / N := fun n => by push_cast; ring
  have hs : ∀ n, dist (P (a n)) (P (a (n + 1))) ≤ δ := fun n => by
    refine (hP _ _ ?_).le
    refine le_trans ?_ hNτ
    rw [ha, ha, hstep]
    have h1N : (0 : ℝ) < 1 / N := by positivity
    rw [abs_le]
    constructor <;> rcases min_cases 1 ((n : ℝ) / N) with ⟨e, _⟩ | ⟨e, _⟩ <;> rcases min_cases 1 ((n : ℝ) / N + 1 / N) with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e, e'] <;> linarith
  choose β hβ using fun n => h _ ⟨a n, rfl⟩ _ ⟨a (n + 1), rfl⟩ (hs n)
  obtain ⟨R, hR, hR'⟩ := exists_concat (z := fun n => f (P (a n))) β
  have ha0 : a 0 = 0 := Subtype.ext (by rw [ha]; simp)
  have haN : a N = 1 := Subtype.ext (by rw [ha, div_self hN0.ne']; simp)
  let ν : I → ℝ≥0 := fun u => ⟨(N : ℝ) * u, mul_nonneg hN0.le u.2.1⟩
  have hν : Continuous ν := (continuous_const.mul continuous_subtype_val).subtype_mk _
  refine ⟨R.comp ⟨ν, hν⟩, ?_, ?_, fun u => ?_⟩
  · show R (ν 0) = _
    rw [show ν 0 = ((0 : ℕ) : ℝ≥0) from NNReal.eq (show (N : ℝ) * ((0 : I) : ℝ) = ((0 : ℕ) : ℝ≥0) by simp), hR, ha0]
  · show R (ν 1) = _
    rw [show ν 1 = (N : ℝ≥0) from NNReal.eq (show (N : ℝ) * ((1 : I) : ℝ) = (N : ℝ≥0) by simp), hR, haN]
  · have eν : (ν u : ℝ) = N * u := rfl
    have h1 := Nat.floor_le ((zero_le : 0 ≤ ν u))
    have h2 := (Nat.lt_floor_add_one (ν u)).le
    obtain ⟨s, -, hs'⟩ := hR' _ _ h1 h2
    set n := ⌊ν u⌋₊
    have h1' : (n : ℝ) ≤ N * u := by have := NNReal.coe_le_coe.2 h1; rw [eν] at this; simpa using this
    have h2' : (N : ℝ) * u ≤ n + 1 := by have := NNReal.coe_le_coe.2 h2; rw [eν] at this; simpa using this
    have h3 : (n : ℝ) / N ≤ u := by rw [div_le_iff₀ hN0]; linarith
    have h4 : (u : ℝ) ≤ n / N + 1 / N := by rw [← add_div, le_div_iff₀ hN0]; linarith
    have hu1 := u.2.2
    have l1 : a n ≤ u := by rw [← Subtype.coe_le_coe, ha]; exact (min_le_right _ _).trans h3
    have l2 : u ≤ a (n + 1) := by rw [← Subtype.coe_le_coe, ha, hstep]; exact le_min hu1 h4
    have l1' : (a n : ℝ) ≤ u := l1
    have l2' : (u : ℝ) ≤ a (n + 1) := l2
    refine ⟨a n, a (n + 1), l1, l2, (hP _ _ ?_).le, (hP _ _ ?_).le, hs n, ?_⟩
    · rw [abs_of_nonneg (by linarith), ha, min_eq_right (h3.trans hu1)]; linarith
    · rw [abs_of_nonpos (by linarith), ha, hstep]; linarith [min_le_right 1 ((n : ℝ) / N + 1 / N)]
    · show R (ν u) ∈ _
      rw [hs']; exact hβ n s

/-- **Step P2a**: chaining along a curve. -/
theorem main_P2a : RT4.StP2a := by
  intro d P δ f G hδ h
  obtain ⟨P', h0, h1, h'⟩ := exists_chain P δ f (fun x _ => G x) hδ fun x hx y hy hxy => h x hx y hy (by rwa [← dist_eq_norm])
  refine ⟨P', h0, h1, fun u => ?_⟩
  obtain ⟨s, -, -, -, hs, -, -, hG⟩ := h' u
  exact ⟨s, by rwa [← dist_eq_norm], hG⟩

end ThickPoints.Pb
