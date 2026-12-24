import ThickPoints.SkelRT3
import NonposCharge.Proofs.S05Mta
import NonposCharge.Proofs.S08Clo
import NonposCharge.Proofs.S11ProfRoutes
import NonposCharge.Proofs.S16CntGeo
import NonposCharge.Proofs.S16PolExp
import NonposCharge.Proofs.S06InsLevel
import NonposCharge.Proofs.S06TamExt

/-! Step E3b: routes and chains for one `ξ`, almost surely for all large `n`. From E3a (one outcome) by the tail of the good depth and Borel-Cantelli, on an extension of the probability space which carries mesh points. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open scoped unitInterval NNReal ENNReal

namespace ThickPoints.Oc

open ThickPoints.RT3 NonposCharge.Proofs

variable {d : ℕ} [NeZero d]

/-- The conclusion of E3b at one outcome, for one `n`, on the ball of radius `R`. -/
def Routes {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ξ C : ℝ) (q : ℕ) (R : ℝ) (n : ℕ) (ω : Ω) : Prop :=
  ∃ p : Space d → Space d, ∀ x, ‖x‖ ≤ R →
    ‖p x - x‖ ≤ disp C q n ∧
    (∀ y, ‖y‖ ≤ R → ‖x - y‖ ≤ (2 : ℝ)⁻¹ ^ n →
      JoinedIn (Tube (fun m z => -S.H 0 m z ω) (-charge K ξ) (2 * n / ξ) C q (2 * n) n x) (p x) (p y)) ∧
    JoinedIn (⋃ k ∈ Icc n (2 * n), Tube (fun m z => -S.H 0 m z ω) (-charge K ξ) (2 * n / ξ) C q (2 * n) k x) x (p x)

theorem Routes.mono {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} {ξ C : ℝ} {q : ℕ} {R R' : ℝ} (hR : R ≤ R') {n : ℕ} {ω : Ω}
    (h : Routes S ξ C q R' n ω) : Routes S ξ C q R n ω := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun x hx => ⟨(hp x (hx.trans hR)).1, fun y hy => (hp x (hx.trans hR)).2.1 y (hy.trans hR), (hp x (hx.trans hR)).2.2⟩⟩

omit [NeZero d] in
/-- A geometry whose core contains a given ball. -/
theorem exists_geo (R : ℝ) : ∃ G : Geometry d, ∀ x : Space d, ‖x‖ ≤ R → x ∈ G.core := by
  set r := max R 0
  have hr : 0 ≤ r := le_max_right _ _
  obtain ⟨G, -, hG⟩ := S16Cnt.exists_geometry (isCompact_closedBall (0 : Space d) r)
    ⟨⟨0, Metric.mem_closedBall_self hr⟩, (convex_closedBall (0 : Space d) r).isPreconnected⟩ Metric.isOpen_ball Metric.isBounded_ball
    ⟨⟨0, Metric.mem_ball_self (by linarith : 0 < r + 1)⟩, (convex_ball (0 : Space d) (r + 1)).isPreconnected⟩
    (Metric.closedBall_subset_ball (by linarith))
  exact ⟨G, fun x hx => hG (mem_closedBall_zero_iff.2 (hx.trans (le_max_left _ _)))⟩

/-- E3b on one ball. -/
theorem ae_routes (h : StE3a) (hd : 3 ≤ d) : ∃ (C : ℝ) (q : ℕ), ∀ (K : NoiseKernel d) {ξ : ℝ}, 0 < ξ → charge K ξ ≤ 0 → ∀ (R : ℝ) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} (S : Setup K P), ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, Routes S ξ C q R n ω := by
  obtain ⟨P₀, hP₀⟩ := good_routes hd
  obtain ⟨C, q, hE⟩ := h hd P₀ hP₀
  refine ⟨C, q, fun K ξ hξ hq R Ω _ P S => ?_⟩
  obtain ⟨G, hG⟩ := exists_geo (d := d) R
  obtain ⟨-, ⟨Cb, K₀, _, hCb, hprof⟩, -⟩ := normalizers_comparable.{0, 0, 0, 0} hd K hξ hq
  obtain ⟨RK, hRK⟩ := exists_isKernelRadius K
  obtain ⟨_, -, htail⟩ := good_depth_tail.{0} hd RK
  obtain ⟨C₀, hC₀, htail⟩ := htail K hRK ξ hξ hq G K₀ P₀ hP₀
  obtain ⟨c, C', hc, hC', htail⟩ := htail C₀ le_rfl
  obtain ⟨m₁, hm₁⟩ := hE K hξ hq G C₀ Cb hC₀ hCb
  obtain ⟨Ω', _, P', e, he, ⟨X⟩, hP⟩ := S06Tam.exists_mesh S ξ
  set S' := S06Tam.pull S he
  -- the bad events are summable
  have hsum : ∑' n : ℕ, P' {ω | ¬ X.depth ⟨G, C₀, P₀, m₁, fun t => Cb * S'.a ξ t⟩ ((2 * (n + m₁) : ℕ) : ℝ≥0) ω ≤ ((n + m₁ : ℕ) : ℕ∞)} ≠ ∞ := by
    have hs := summable_exp_log hc C' 0
    simp only [zero_mul, Real.exp_zero, one_mul] at hs
    have hs' := (summable_nat_add_iff m₁).2 hs
    refine ne_top_of_le_ne_top hs'.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun n => ?_)
    exact (htail m₁ X univ _ (hprof S').1 _ (mem_univ _) (n + m₁) (Nat.le_add_left _ _) (by exact_mod_cast (by omega : n + m₁ ≤ 2 * (n + m₁)))).1
  have hBC := measure_limsup_atTop_eq_zero hsum
  have hdepth : ∀ᵐ ω ∂P', ∀ᶠ n : ℕ in atTop, X.depth ⟨G, C₀, P₀, m₁, fun t => Cb * S'.a ξ t⟩ ((2 * n : ℕ) : ℝ≥0) ω ≤ (n : ℕ∞) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hBC] with ω hω
    rw [mem_limsup_iff_frequently_mem, not_frequently] at hω
    obtain ⟨N, hN⟩ := eventually_atTop.1 hω
    refine eventually_atTop.2 ⟨N + m₁, fun n hn => ?_⟩
    have := not_not.1 (hN (n - m₁) (by omega))
    rwa [Nat.sub_add_cancel (by omega : m₁ ≤ n)] at this
  have hsplit : ∀ᵐ ω ∂P', ∀ n k : ℕ, k ≤ 2 * n → ∀ y, S'.H 0 (2 * n) y ω = S'.H 0 k y ω + S'.H k (2 * n) y ω := by
    refine ae_all_iff.2 fun n => ?_
    filter_upwards [ae_band_split hd S' ((2 * n : ℕ) : ℝ≥0)] with ω hω k hk y
    have := hω k (by exact_mod_cast hk) y
    push_cast at this
    exact this
  have hmain : ∀ᵐ ω ∂P', ∀ᶠ n : ℕ in atTop, Routes S ξ C q R n (e ω) := by
    filter_upwards [hdepth, hsplit] with ω h1 h2
    filter_upwards [h1, eventually_ge_atTop 1] with n hn hn1
    obtain ⟨p, hp⟩ := hm₁ m₁ le_rfl S' X ω n hn1 (h2 n) hn
    exact ⟨p, fun x hx => ⟨(hp x (hG x hx)).1, fun y hy => (hp x (hG x hx)).2.1 y (hG y hy), (hp x (hG x hx)).2.2⟩⟩
  -- back to the given space: an inequality of outer measures
  exact le_antisymm ((hP _).trans (le_of_eq hmain)) zero_le

/-- Stronger form of E3b: one event for all radii. -/
theorem ae_routes_all (h : StE3a) (hd : 3 ≤ d) : ∃ (C : ℝ) (q : ℕ), ∀ (K : NoiseKernel d) {ξ : ℝ}, 0 < ξ → charge K ξ ≤ 0 → ∀ {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} (S : Setup K P), ∀ᵐ ω ∂P, ∀ R : ℝ, ∀ᶠ n : ℕ in atTop, Routes S ξ C q R n ω := by
  obtain ⟨C, q, H⟩ := ae_routes h hd
  refine ⟨C, q, fun K ξ hξ hq Ω _ P S => ?_⟩
  filter_upwards [ae_all_iff.2 fun N : ℕ => H K hξ hq N S] with ω hω R
  obtain ⟨N, hN⟩ := exists_nat_ge R
  exact (hω N).mono fun n hn => hn.mono hN

/-- **E3b**, from E3a. -/
theorem main_E3b (h : StE3a) : StE3b := fun hd => ae_routes h hd

end ThickPoints.Oc
