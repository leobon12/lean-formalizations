import ThickPoints.MeDefs
import ThickPoints.VaNear

/-!
# Step H11a: the probabilistic part

`refl ρ (z) = ρ(-z)`, so that `(h ∗ ρ_ε)(x) = ⟨h, ε^{-d} (refl ρ)((· - x)/ε)⟩` is an average `h (sc (refl ρ) ε x)` of `VaSc`; there `sup_tail` and `near_prob` hold for every
smooth density, radial or not. `ae_near_smoothed`: almost surely all these averages are within `θn` of one reference average. `ae_close`: almost surely `Close ρ ρ' (h ω)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric hiding Test
open HigherDimLQGMetric (IsWholeSpaceLGF DistRd)
open ThickPoints.Va
open StrongConfluence (PinDensity)

namespace ThickPoints.Me

variable {d : ℕ}

/-- `z ↦ ρ(-z)`. -/
def refl (ρ : SmoothDensity d) : PinDensity (Space d) where
  toFun :=
    { toFun := fun y => ρ.toTest (-y)
      contDiff' := ρ.toTest.contDiff.comp contDiff_neg
      hasCompactSupport' := ρ.toTest.hasCompactSupport.comp_homeomorph (Homeomorph.neg _)
      tsupport_subset' := subset_univ _ }
  nonneg := fun x => ρ.nonneg (-x)
  mass := by
    change ∫ x, ρ.toTest (-x) = 1
    rw [integral_neg_eq_self (fun x => ρ.toTest x)]; exact ρ.mass

theorem smoothed_eq (ρ : SmoothDensity d) (ε : Scale) (g : Distribution d) (x : Space d) : smoothed ρ ε g x = g (sc (refl ρ) ε.1 x) := by
  unfold smoothed
  congr 1
  refine TestFunction.ext fun y => ?_
  rw [sc_apply _ ε.2]
  change (ε.1 ^ d)⁻¹ * ρ.toTest (ε.1⁻¹ • (x - y)) = (ε.1 ^ d)⁻¹ * ρ.toTest (-(ε.1⁻¹ • (y - x)))
  rw [← smul_neg, neg_sub]

/-- Almost surely all averages against `φ` at radii and distances of order `2^{-n}` are within `θn` of the reference average. -/
theorem ae_near_sc (hd : 2 ≤ d) (φ : PinDensity (Space d)) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P) :
    ∀ᵐ ω ∂P, Near (fun g r y => g (sc φ r y)) (h ω) :=
  ae_near (F := fun g r y => g (sc φ r y)) (fun R C₀ {_ _} hc₀ hθ =>
    near_prob (fun g r y => g (sc φ r y)) (fun N w g s u hs => affineComp_sc φ (by positivity) hs w u g) (fun a b R ha => by
      obtain ⟨c, C, hc, hC, H⟩ := sup_tail (d := d) (by omega) φ b R ha
      exact ⟨c, C, hc, hC, fun {Ω _ P f} hf v hv => H hf v hv⟩) R C₀ 1 hc₀ hθ) hh

/-- For one distribution the averages are bounded over compact sets of radii and centres. -/
theorem bounded_sc (φ : PinDensity (Space d)) {a : ℝ} (b R : ℝ) (ha : 0 < a) (g : DistRd d) :
    ∃ K : ℝ, ∀ s ∈ Icc a b, ∀ u : Space d, ‖u‖ ≤ R → |g (sc φ s u)| ≤ K := by
  have : CompactSpace (Icc a b ×ˢ Metric.closedBall (0 : Space d) R : Set (ℝ × Space d)) :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.prod (isCompact_closedBall _ _))
  obtain ⟨K, hK⟩ := (isCompact_range (continuous_sc φ (b := b) (R := R) ha g).abs).bddAbove
  exact ⟨K, fun s hs u hu => hK ⟨⟨(s, u), hs, by simpa using hu⟩, rfl⟩⟩

/-- A sequence of bounded sets (possibly empty) of numbers which is eventually below `θn` for every `θ > 0` has an upper bound `e(n) = o(n)`. -/
theorem exists_little_o (A : ℕ → Set ℝ) (hA : ∀ n, BddAbove (A n)) (h : ∀ θ : ℝ, 0 < θ → ∀ᶠ n : ℕ in atTop, ∀ v ∈ A n, v ≤ θ * n) :
    ∃ e : ℕ → ℝ, Tendsto (fun n => e n / n) atTop (𝓝 0) ∧ ∀ n, ∀ v ∈ A n, v ≤ e n := by
  have hb : ∀ n, BddAbove (insert 0 (A n)) := fun n => (hA n).insert 0
  refine ⟨fun n => sSup (insert 0 (A n)), ?_, fun n v hv => le_csSup (hb n) (mem_insert_of_mem _ hv)⟩
  have h0 : ∀ n, 0 ≤ sSup (insert 0 (A n)) := fun n => le_csSup (hb n) (mem_insert _ _)
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  filter_upwards [h (η / 2) (by positivity), eventually_gt_atTop 0] with n hn hn0
  have hn1 : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have h1 : sSup (insert 0 (A n)) ≤ η / 2 * n := csSup_le (insert_nonempty _ _) fun v hv => by
    rcases hv with rfl | hv
    · positivity
    · exact hn v hv
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (h0 n) hn1.le), div_lt_iff₀ hn1]
  nlinarith [mul_pos hη hn1]

/-- The deterministic half. -/
theorem close_of_near {ρ ρ' : SmoothDensity d} {g : Distribution d} (h : Near (fun g r y => g (sc (refl ρ) r y)) g) (h' : Near (fun g r y => g (sc (refl ρ') r y)) g) :
    Close ρ ρ' g := by
  intro r c C hc
  let A : ℕ → Set ℝ := fun n => {v | ∃ (ε ε' : Scale) (x y : Space d), ‖x‖ ≤ r ∧ ‖x - y‖ ≤ C * (2 : ℝ)⁻¹ ^ n ∧ ε.1 ∈ Icc (c * (2 : ℝ)⁻¹ ^ n) (C * (2 : ℝ)⁻¹ ^ n) ∧
    ε'.1 ∈ Icc (c * (2 : ℝ)⁻¹ ^ n) (C * (2 : ℝ)⁻¹ ^ n) ∧ |smoothed ρ ε g x - smoothed ρ' ε' g y| = v}
  suffices hs : (∀ n, BddAbove (A n)) ∧ ∀ θ : ℝ, 0 < θ → ∀ᶠ n : ℕ in atTop, ∀ v ∈ A n, v ≤ θ * n by
    obtain ⟨e, he, H⟩ := exists_little_o A hs.1 hs.2
    exact ⟨e, he, fun n ε ε' x y h1 h2 h3 h4 => H n _ ⟨ε, ε', x, y, h1, h2, h3, h4, rfl⟩⟩
  refine ⟨fun n => ?_, fun θ hθ => ?_⟩
  · have hp : (0 : ℝ) < 2⁻¹ ^ n := by positivity
    obtain ⟨K, hK⟩ := bounded_sc (refl ρ) (C * (2 : ℝ)⁻¹ ^ n) r (mul_pos hc hp) g
    obtain ⟨K', hK'⟩ := bounded_sc (refl ρ') (C * (2 : ℝ)⁻¹ ^ n) (r + C * (2 : ℝ)⁻¹ ^ n) (mul_pos hc hp) g
    refine ⟨K + K', ?_⟩
    rintro v ⟨ε, ε', x, y, h1, h2, h3, h4, rfl⟩
    rw [smoothed_eq, smoothed_eq]
    have h5 : ‖y‖ ≤ r + C * (2 : ℝ)⁻¹ ^ n := by
      have := norm_sub_le x (x - y)
      rw [sub_sub_cancel] at this
      linarith
    exact (abs_sub _ _).trans (add_le_add (hK _ h3 x h1) (hK' _ h4 y h5))
  · filter_upwards [h r (max C 0) c (θ / 2) hc (by positivity), h' r (max C 0) c (θ / 2) hc (by positivity)] with n hn hn'
    rintro v ⟨ε, ε', x, y, h1, h2, h3, h4, rfl⟩
    have hp : (0 : ℝ) < 2⁻¹ ^ n := by positivity
    have hC : C * (2 : ℝ)⁻¹ ^ n ≤ max C 0 * (2 : ℝ)⁻¹ ^ n := mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le
    have hx := StrongConfluence.Gbd.mem_cbox_of_norm_le h1
    have e1 := hn x hx (fun _ => false) x (by rw [NonposCharge.Proofs.supD_self]; positivity) ε.1 ⟨h3.1, h3.2.trans hC⟩
    have e2 := hn' x hx (fun _ => false) y ((NonposCharge.Proofs.Occ.supD_le_norm x y).trans ((norm_sub_rev y x).le.trans (h2.trans hC))) ε'.1 ⟨h4.1, h4.2.trans hC⟩
    rw [smoothed_eq, smoothed_eq]
    rw [abs_le] at e1 e2 ⊢
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

/-- **H11a, in the stronger form**: comparable radii, nearby points. -/
theorem ae_close (hd : 2 ≤ d) (ρ ρ' : SmoothDensity d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Distribution d} (hh : IsLogField h P) :
    ∀ᵐ ω ∂P, Close ρ ρ' (h ω) := by
  filter_upwards [ae_near_sc hd (refl ρ) hh, ae_near_sc hd (refl ρ') hh] with ω h1 h2 using close_of_near h1 h2

end ThickPoints.Me
