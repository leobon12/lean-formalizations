import AlmostSureLFPP.ExqPath
import SupercriticalLQGUniqueness.B2.Final.Assembly3
import SupercriticalLQGUniqueness.Exponent.Median.Bridge
import SupercriticalLQGUniqueness.Exponent.AnnularRecursion.Slope

/-!
# The exponent in the plane, part 5: shell crossings for the white-noise field

The images `aff c s '' cbox 0 a`, `aff c s '' lsph 0 b` are compact connected sets in the open set `aff c s '' obox 0 (2b)`; so (4.1), (4.2) of Ding–Gwynne give, for the crossing between them and the field `φ_{0,n}`,
the bounds `2^{-(1-ψq±η)n}` up to a small probability (`noise_cross`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open LQGMetric.DDDF (crossLenIn phiMN)
open LQGMetric.WhiteNoise (IsWhiteNoise WNSpace)
open SupercriticalLQGUniqueness SupercriticalLQGUniqueness.Exponent
open scoped ENNReal

namespace AlmostSureLFPP.Exq

/-! ### The sets -/

def affHomeo (c : ℂ) {s : ℝ} (hs : 0 < s) : Space 2 ≃ₜ ℂ where
  toFun := aff c s
  invFun := affInv c s
  left_inv := affInv_aff c hs
  right_inv := aff_affInv c hs
  continuous_toFun := continuous_aff c s
  continuous_invFun := (contDiff_affInv c s).continuous

theorem cbox_eq {a : ℝ} (ha : 0 ≤ a) : cbox (0 : Space 2) a = WithLp.toLp 2 '' Metric.closedBall (0 : Fin 2 → ℝ) a := by
  ext x
  simp only [mem_image, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg ha, Real.norm_eq_abs]
  exact ⟨fun h => ⟨x.ofLp, fun i => by simpa using h i, rfl⟩, fun ⟨y, hy, e⟩ i => by subst e; simpa using hy i⟩

theorem obox_eq {a : ℝ} (ha : 0 < a) : obox (0 : Space 2) a = WithLp.toLp 2 '' Metric.ball (0 : Fin 2 → ℝ) a := by
  ext x
  simp only [mem_image, mem_ball_zero_iff, pi_norm_lt_iff ha, Real.norm_eq_abs]
  exact ⟨fun h => ⟨x.ofLp, fun i => by simpa using h i, rfl⟩, fun ⟨y, hy, e⟩ i => by subst e; simpa using hy i⟩

theorem lsph_eq {a : ℝ} (ha : 0 < a) : lsph (0 : Space 2) a = WithLp.toLp 2 '' Metric.sphere (0 : Fin 2 → ℝ) a := by
  change cbox 0 a \ obox 0 a = _
  rw [cbox_eq ha.le, obox_eq ha, ← image_sdiff (WithLp.toLp_injective 2), Metric.closedBall_sdiff_ball]

theorem isConnected_cbox {a : ℝ} (ha : 0 < a) : IsConnected (cbox (0 : Space 2) a) := by
  rw [cbox_eq ha.le]
  exact ((convex_closedBall _ _).isConnected ⟨0, by simp [ha.le]⟩).image _ (PiLp.continuous_toLp 2 _).continuousOn

theorem isConnected_obox {a : ℝ} (ha : 0 < a) : IsConnected (obox (0 : Space 2) a) := by
  rw [obox_eq ha]
  exact ((convex_ball _ _).isConnected ⟨0, by simp [ha]⟩).image _ (PiLp.continuous_toLp 2 _).continuousOn

theorem isConnected_lsph {a : ℝ} (ha : 0 < a) : IsConnected (lsph (0 : Space 2) a) := by
  rw [lsph_eq ha]
  refine (isConnected_sphere ?_ _ ha.le).image _ (PiLp.continuous_toLp 2 _).continuousOn
  rw [← Module.finrank_eq_rank]
  simp

theorem nontrivial_cbox {a : ℝ} (ha : 0 < a) : (cbox (0 : Space 2) a).Nontrivial := by
  refine ⟨0, fun i => by simp [ha.le], WithLp.toLp 2 fun _ => a, fun i => by simp [abs_of_pos ha], fun h => ?_⟩
  have := congrArg (fun x : Space 2 => x 0) h
  simp at this
  exact ha.ne this

theorem nontrivial_lsph {a : ℝ} (ha : 0 < a) : (lsph (0 : Space 2) a).Nontrivial := by
  refine ⟨WithLp.toLp 2 fun _ => a, ⟨fun i => by simp [abs_of_pos ha], fun h => ?_⟩, WithLp.toLp 2 fun _ => -a, ⟨fun i => by simp [abs_of_pos ha], fun h => ?_⟩, fun h => ?_⟩
  · have := h 0; simp [abs_of_pos ha] at this
  · have := h 0; simp [abs_of_pos ha] at this
  · have := congrArg (fun x : Space 2 => x 0) h
    simp at this
    linarith

theorem cbox_subset_obox {a b : ℝ} (hab : a < b) : cbox (0 : Space 2) a ⊆ obox 0 b := fun _ hx i => (hx i).trans_lt hab

/-- The open set in which the paths run. -/
def win (c : ℂ) {s : ℝ} (hs : 0 < s) (r : ℝ) : TopologicalSpace.Opens ℂ := ⟨aff c s '' obox 0 r, (affHomeo c hs).isOpenMap _ (HigherDimLFPP.DGZ.isOpen_obox _ _)⟩

/-! ### Measurability of the crossing in an open window -/

theorem crossLenIn_window (ξ : ℝ) (f : ℂ → ℝ) (c : ℂ) {s : ℝ} (hs : 0 < s) (r : ℝ) (A B : Set ℂ) :
    crossLenIn ξ f (aff c s '' obox 0 r) A B = ⨅ n : ℕ, crossLenIn ξ f (aff c s '' cbox 0 (r - 1 / ((n : ℝ) + 1))) A B := by
  refine le_antisymm (le_iInf fun n => ?_) ?_
  · refine le_iInf₂ fun z hz => le_iInf₂ fun w hw => le_iInf fun ⟨P, hP, hPU⟩ => ?_
    have hlt : r - 1 / ((n : ℝ) + 1) < r := sub_lt_self _ (by positivity)
    exact iInf₂_le_of_le z hz (iInf₂_le_of_le w hw (iInf_le_of_le ⟨P, hP, fun t ht => image_mono (cbox_subset_obox hlt) (hPU t ht)⟩ le_rfl))
  · refine le_iInf₂ fun z hz => le_iInf₂ fun w hw => le_iInf fun ⟨P, hP, hPU⟩ => ?_
    -- the image of the path is compact, so it lies in a smaller closed box
    have hcQ : ContinuousOn (fun t => affInv c s (P t)) (Icc 0 1) := (contDiff_affInv c s).continuous.comp_continuousOn hP.continuousOn
    have hK := isCompact_Icc.image_of_continuousOn hcQ
    have hm : ∀ t ∈ Icc (0 : ℝ) 1, affInv c s (P t) ∈ obox (0 : Space 2) r := fun t ht => by
      obtain ⟨x, hx, e⟩ := hPU t ht
      rw [← e, affInv_aff c hs]; exact hx
    let F : Space 2 → ℝ := fun x => ‖WithLp.ofLp x‖
    have hF : Continuous F := (PiLp.continuous_ofLp 2 _).norm
    obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn ⟨_, mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)⟩ hF.continuousOn
    have hr : F x₀ < r := by
      obtain ⟨t, ht, rfl⟩ := hx₀
      have h1 := hm t ht
      have hr0 : 0 < r := (abs_nonneg _).trans_lt (h1 0)
      exact (pi_norm_lt_iff hr0).2 fun i => by simpa using h1 i
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hr)
    refine iInf_le_of_le n (iInf₂_le_of_le z hz (iInf₂_le_of_le w hw (iInf_le_of_le ⟨P, hP, fun t ht => ⟨affInv c s (P t), fun i => ?_, aff_affInv c hs _⟩⟩ le_rfl)))
    have h2 : F (affInv c s (P t)) ≤ F x₀ := hmax (mem_image_of_mem _ ht)
    have h3 := norm_le_pi_norm (WithLp.ofLp (affInv c s (P t))) i
    rw [Real.norm_eq_abs] at h3
    simp only [PiLp.zero_apply, sub_zero]
    linarith

theorem measurable_crossLenIn_window (ξ : ℝ) (c : ℂ) {s : ℝ} (hs : 0 < s) (r : ℝ) (A B : Set ℂ) :
    Measurable fun f : C(ℂ, ℝ) => crossLenIn ξ (fun x => f x) (aff c s '' obox 0 r) A B := by
  simp only [crossLenIn_window ξ _ c hs r A B]
  exact Measurable.iInf fun n => LQGMetric.DDDF.measurable_crossLenIn (Y := fun x (f : C(ℂ, ℝ)) => f x) (((isCompact_cbox (d := 2) _ _).image (continuous_aff c s)))
    (fun f => f.continuous) (fun x => (continuous_eval_const x).measurable)

end AlmostSureLFPP.Exq
