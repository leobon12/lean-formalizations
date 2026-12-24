import ChargeContinuity.SkelSTpl

/-!
# `StS1`, deterministic part (paper, page 39)

If every point `(x,y)` of the support with `F(x,y) ≤ e^k` has `x', y' ∈ U` within `η` with `G(x',y') ≤ (1+2ε)F(x,y) + η`, then
`sup_{epi F} f ≤ sup_{epi G} f + L(2ε + η + e^{-k})` for a test function with Lipschitz constant `L`.
-/

set_option autoImplicit false
noncomputable section
open Set
open PositiveQMetric
open scoped ENNReal NNReal

namespace ChargeContinuity.S1
open ChargeContinuity.Skel

variable {d : ℕ}

theorem phi_le_one (l : ℝ≥0∞) : phi l ≤ 1 := by unfold phi; linarith [ENNReal.toReal_nonneg (a := (1 + l)⁻¹)]

theorem phi_nonneg (l : ℝ≥0∞) : 0 ≤ phi l := by
  have : ((1 + l)⁻¹).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono (by simp) (ENNReal.inv_le_one.2 (le_self_add : (1 : ℝ≥0∞) ≤ 1 + l))
  unfold phi; linarith

theorem phi_mono {l m : ℝ≥0∞} (h : l ≤ m) : phi l ≤ phi m := by
  have : ((1 + m)⁻¹).toReal ≤ ((1 + l)⁻¹).toReal :=
    ENNReal.toReal_mono (by simp) (ENNReal.inv_le_inv.2 (by gcongr))
  unfold phi; linarith

/-- large values of `F` give heights near `1` -/
theorem phi_large {l : ℝ≥0∞} {k : ℝ} (h : ENNReal.ofReal (Real.exp k) ≤ l) : 1 - Real.exp (-k) ≤ phi l := by
  have h1 : ((1 + l)⁻¹).toReal ≤ (ENNReal.ofReal (Real.exp k))⁻¹.toReal :=
    ENNReal.toReal_mono (by simp [Real.exp_pos]) (ENNReal.inv_le_inv.2 (h.trans le_add_self))
  rw [ENNReal.toReal_inv (ENNReal.ofReal _), ENNReal.toReal_ofReal (Real.exp_pos k).le, ← Real.exp_neg] at h1
  unfold phi; linarith

/-- a test function is bounded on every epigraph -/
theorem bddAbove {U : Set (Space d)} {f : Space d × Space d × ℝ → ℝ} (hf : IsTest U f) (F : Space d → Space d → ℝ≥0∞) : BddAbove (f '' epiS U F) := by
  obtain ⟨C, hC⟩ := hf.lipschitz
  obtain ⟨Q, hQ, -, hs⟩ := hf.support
  obtain ⟨M, hM⟩ := ((hQ.prod (hQ.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))).image hC.continuous).bddAbove
  refine ⟨max M 0, ?_⟩
  rintro _ ⟨e, he, rfl⟩
  by_cases h0 : f e = 0
  · rw [h0]; exact le_max_right _ _
  · exact (hM ⟨e, ⟨(hs e h0).1, (hs e h0).2, he.2.2.1⟩, rfl⟩).trans (le_max_left _ _)

theorem yt_nonneg {U : Set (Space d)} {f : Space d × Space d × ℝ → ℝ} (hf : IsTest U f) (F : Space d → Space d → ℝ≥0∞) : 0 ≤ Yt U f F :=
  Real.sSup_nonneg (by rintro _ ⟨e, -, rfl⟩; exact hf.nonneg e)

/-- **one direction** -/
theorem yt_le {U Q : Set (Space d)} {f : Space d × Space d × ℝ → ℝ} (hf : IsTest U f) (hs : ∀ e, f e ≠ 0 → e.1 ∈ Q ∧ e.2.1 ∈ Q)
    {L : ℝ≥0} (hL : LipschitzWith L f) {F G : Space d → Space d → ℝ≥0∞} {ε η k : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (h : ∀ x ∈ Q, ∀ y ∈ Q, F x y ≤ ENNReal.ofReal (Real.exp k) → ∃ x' ∈ U, ∃ y' ∈ U, ‖x - x'‖ + ‖y - y'‖ ≤ η ∧
      G x' y' ≤ ENNReal.ofReal (1 + ε + ε) * F x y + ENNReal.ofReal η) :
    Yt U f F ≤ Yt U f G + L * (2 * ε + η + Real.exp (-k)) := by
  have hk := (Real.exp_pos (-k)).le
  have hG := yt_nonneg hf G
  have key : ∀ e e' : Space d × Space d × ℝ, e' ∈ epiS U G → dist e e' ≤ 2 * ε + η + Real.exp (-k) → f e ≤ Yt U f G + L * (2 * ε + η + Real.exp (-k)) := by
    intro e e' he' hd
    have h1 : f e' ≤ Yt U f G := le_csSup (bddAbove hf G) ⟨e', he', rfl⟩
    have h2 : f e - f e' ≤ L * dist e e' := (le_abs_self _).trans (by simpa [Real.dist_eq] using hL.dist_le_mul e e')
    have h3 : (L : ℝ) * dist e e' ≤ L * (2 * ε + η + Real.exp (-k)) := by gcongr
    linarith
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨⟨x, y, a⟩, ⟨hx, hy, ha, hp⟩, rfl⟩
  dsimp only at hx hy ha hp
  by_cases h0 : f (x, y, a) = 0
  · rw [h0]; positivity
  obtain ⟨hxQ, hyQ⟩ := hs _ h0
  rcases le_or_gt (F x y) (ENNReal.ofReal (Real.exp k)) with hF | hF
  · obtain ⟨x', hx', y', hy', hd, hGF⟩ := h x hxQ y hyQ hF
    have hφ : phi (G x' y') ≤ a + 2 * ε + η := by
      have h1 := phi_mono hGF
      have h2 := SkelS.phi_le (F x y) (α := ε + ε) (by positivity) hη
      rw [← add_assoc] at h2
      linarith
    refine key _ (x', y', min 1 (a + 2 * ε + η)) ⟨hx', hy', ⟨le_min zero_le_one (by linarith [ha.1]), min_le_left _ _⟩, le_min (phi_le_one _) hφ⟩ ?_
    have hxn := norm_nonneg (x - x'); have hyn := norm_nonneg (y - y')
    rw [Prod.dist_eq, Prod.dist_eq, max_le_iff, max_le_iff]
    refine ⟨by rw [dist_eq_norm]; dsimp only; linarith, by rw [dist_eq_norm]; dsimp only; linarith, ?_⟩
    dsimp only
    rw [Real.dist_eq, abs_le]
    constructor
    · linarith [min_le_right 1 (a + 2 * ε + η)]
    · have : a ≤ min 1 (a + 2 * ε + η) := le_min ha.2 (by linarith)
      linarith
  · have hφ : 1 - Real.exp (-k) ≤ a := (phi_large hF.le).trans hp
    refine key _ (x, y, 1) ⟨hx, hy, ⟨zero_le_one, le_rfl⟩, phi_le_one _⟩ ?_
    rw [Prod.dist_eq, Prod.dist_eq, max_le_iff, max_le_iff]
    refine ⟨by simp only [dist_self]; positivity, by simp only [dist_self]; positivity, ?_⟩
    dsimp only
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [ha.2]

end ChargeContinuity.S1
