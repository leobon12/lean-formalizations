import AlmostSureLFPP.CubMdl
import AlmostSureLFPP.MnhAe

/-!
# Step CUb, part 6: the field model is a multi-level model

Here nothing is truncated: `φ t = h ∗ κ_ε`, `U t = h ∗ κ'_ε - h ∗ κ_ε` for all `t`, `G = univ`. Locality is exact (pairings with test functions of mean zero), the count is `Mnh.count_bound` (J6 at one centre).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsWholeSpaceLGF fieldSigma0 wnsComplete TestRd0)
open AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Cub
variable {d : ℕ}

theorem meas_pair {Ω : Type} [MeasurableSpace Ω] {h : Ω → Distribution d} {V : Set (Space d)} {φ₁ φ₂ : Test d} (h1 : tsupport (φ₁ : Space d → ℝ) ⊆ V) (h2 : tsupport (φ₂ : Space d → ℝ) ⊆ V) (hi : ∫ x, φ₁ x = ∫ x, φ₂ x) :
    Measurable[fieldSigma0 h V] fun ω => h ω φ₁ - h ω φ₂ := by
  have h0 : ∫ x, (φ₁ - φ₂) x = 0 := by
    have e : ∀ x, (φ₁ - φ₂) x = φ₁ x - φ₂ x := fun x => rfl
    simp only [e]
    rw [integral_sub (φ₁.continuous.integrable_of_hasCompactSupport φ₁.hasCompactSupport) (φ₂.continuous.integrable_of_hasCompactSupport φ₂.hasCompactSupport), hi, sub_self]
  have hs : tsupport ((φ₁ - φ₂ : Test d) : Space d → ℝ) ⊆ V := (tsupport_sub (φ₁ : Space d → ℝ) φ₂).trans (union_subset h1 h2)
  have h3 : Measurable[fieldSigma0 h V] fun ω (ψ : {φ : TestRd0 d // tsupport (φ.1 : Space d → ℝ) ⊆ V}) => h ω ψ.1.1 := Measurable.of_comap_le le_rfl
  have h4 := (measurable_pi_apply (⟨⟨φ₁ - φ₂, h0⟩, hs⟩ : {φ : TestRd0 d // tsupport (φ.1 : Space d → ℝ) ⊆ V})).comp h3
  exact (congrArg (Measurable[fieldSigma0 h V]) (funext fun ω => (map_sub (h ω) φ₁ φ₂))).mp h4

/-- the σ-algebra of the level `(y,s)` in the field model -/
abbrev fLoc {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Distribution d) (e : ℝ) (y : Space d) (s : ℕ) : MeasurableSpace Ω := wnsComplete (fieldSigma0 h (Mnh.lshl y (1 / 8 * rs e s) (11 * rs e s))) P

theorem ring_room {e : ℝ} {y x : Space d} {s : ℕ} {t : ℝ} (ht : t ≤ rs e s / 100) (hr : 0 < rs e s) (hx : x ∈ ring e y s) : cbox x t ⊆ Mnh.lshl y (1 / 8 * rs e s) (11 * rs e s) := fun w hw => by
  refine ⟨fun i => ?_, fun hn => hx.2 fun i => ?_⟩
  · have h1 := abs_add_le (w i - x i) (x i - y i)
    rw [sub_add_sub_cancel] at h1
    linarith [hw i, hx.1 i]
  · have h1 := abs_add_le (x i - w i) (w i - y i)
    rw [sub_add_sub_cancel, abs_sub_comm (x i) (w i)] at h1
    linarith [hw i, hn i]

theorem fld_count (hd : 1 ≤ d) {A₀ : ℝ} (hA : 0 ≤ A₀) : ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsWholeSpaceLGF h P → ∀ (e : ℝ), 0 < e →
    ∀ (y : Space d) (w : ℕ) (J : Finset ℕ) (F : ℕ → Set Ω), w ≤ 8 * J.card → (∀ s ∈ J, MeasurableSet[fLoc P h e y s] (F s) ∧ P (F s)ᶜ ≤ ENNReal.ofReal p₀) →
      P {ω | J.card < 4 * {s | s ∈ J ∧ ω ∉ F s}.ncard} ≤ ENNReal.ofReal (1 * (2 : ℝ) ^ (-(A₀ * w))) := by
  classical
  obtain ⟨p, h0, h1, H⟩ := Mnh.count_bound (d := d) hd (a := 1 / 8) (b := 11) (δ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (8 * A₀)
  refine ⟨1 - p, by linarith, fun {Ω} _ P _ h hh e he y w J F hJ hF => ?_⟩
  set f : ℕ → ℤ := fun s => -(s : ℤ)
  have hf : Function.Injective f := fun a b h => by simpa [f] using h
  have hcard : (J.image f).card = J.card := Finset.card_image_of_injective _ hf
  have hrad : ∀ s : ℕ, Mnh.rad e (f s) = rs e s := fun s => by rw [Mnh.rad_neg_natCast, rs, mul_comm]
  have H1 := H P h hh y e he (J.image f) (fun j => F j.natAbs) (fun j hj => by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hj
    have e1 : (f s).natAbs = s := by simp [f]
    rw [e1, hrad]
    exact (hF s hs).1.2) fun j hj => by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hj
    have e1 : (f s).natAbs = s := by simp [f]
    rw [e1]
    have h3 : 1 ≤ P (F s) + P (F s)ᶜ := by rw [← measure_univ (μ := P), ← union_compl_self (F s)]; exact measure_union_le _ _
    have h4 : ENNReal.ofReal p + ENNReal.ofReal (1 - p) = 1 := by rw [← ENNReal.ofReal_add h0 (by linarith)]; norm_num
    have h5 := h3.trans (add_le_add_right (hF s hs).2 _)
    rw [← h4] at h5
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h5
  refine (measure_mono fun ω hω => ?_).trans (H1.trans (ENNReal.ofReal_le_ofReal ?_))
  · have e1 : {s | s ∈ J ∧ ω ∉ F s}.ncard = ((J.image f).filter fun j => ω ∉ F j.natAbs).card := by
      have e2 : (J.image f).filter (fun j => ω ∉ F j.natAbs) = (J.filter fun s => ω ∉ F s).image f := by
        ext j; simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨s, hs, rfl⟩, h⟩; exact ⟨s, ⟨hs, by simpa [f] using h⟩, rfl⟩
        · rintro ⟨s, ⟨hs, h⟩, rfl⟩; exact ⟨⟨s, hs, rfl⟩, by simpa [f] using h⟩
      rw [e2, Finset.card_image_of_injective _ hf, ← ncard_coe_finset]
      congr 1; ext s; simp
    have h3 : (J.card : ℝ) < 4 * ({s | s ∈ J ∧ ω ∉ F s}.ncard : ℝ) := by exact_mod_cast hω
    rw [e1] at h3
    change 1 / 4 * ((J.image f).card : ℝ) < _
    rw [hcard]; linarith
  · rw [one_mul, hcard]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have h3 : (w : ℝ) ≤ 8 * J.card := by exact_mod_cast hJ
    nlinarith

theorem fld_mdl {A₀ p₀ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d} (hh : IsWholeSpaceLGF h P) {κ κ' : Mollifier d} {ρ₀ ψ : ℝ} (hκ : tsupport κ.1 ⊆ Metric.closedBall 0 ρ₀) (hκ' : tsupport κ'.1 ⊆ Metric.closedBall 0 ρ₀)
    {e : ℝ} (he : 0 < e) {ε : Scale} (hε : ε.1 ≤ e) (hρ : 0 ≤ ρ₀) {i₀ T : ℕ} (hi : 10 ≤ i₀) (hiρ : 100 * ρ₀ ≤ 2 ^ i₀) {lB π₀ : ℝ} (hl : 0 ≤ lB)
    (hcount : ∀ (y : Space d) (w : ℕ) (J : Finset ℕ) (F : ℕ → Set Ω), w ≤ 8 * J.card → (∀ s ∈ J, MeasurableSet[fLoc P h e y s] (F s) ∧ P (F s)ᶜ ≤ ENNReal.ofReal p₀) →
      P {ω | J.card < 4 * {s | s ∈ J ∧ ω ∉ F s}.ncard} ≤ ENNReal.ofReal (1 * (2 : ℝ) ^ (-(A₀ * w))))
    (hC : ∀ y s, i₀ ≤ s → s < T → P {ω | ¬ Contact (pathMet ψ (mollifiedField κ ε (h ω))) y (rs e s) lB} ≤ ENNReal.ofReal (p₀ / 2))
    (hU : ∀ z, P {ω | ∃ x ∈ cbox z (e / 2), 3 / 4 < |mollifiedField κ' ε (h ω) x - mollifiedField κ ε (h ω) x|} ≤ ENNReal.ofReal π₀) :
    Mdl P ψ e i₀ T (fun _ ω => mollifiedField κ ε (h ω)) (fun _ ω => mollifiedField κ' ε (h ω) - mollifiedField κ ε (h ω)) (fun _ _ _ => univ) (fLoc P h e) lB 0 0 p₀ A₀ 1 π₀ := by
  have hroom : ∀ s, i₀ ≤ s → ρ₀ * ε.1 ≤ rs e s / 100 := fun s hs => by
    have h1 : (2 : ℝ) ^ i₀ ≤ 2 ^ s := pow_le_pow_right₀ one_le_two hs
    have h2 : ρ₀ * ε.1 ≤ ρ₀ * e := mul_le_mul_of_nonneg_left hε hρ
    unfold rs; nlinarith
  have hsupp : ∀ (κ : Mollifier d), tsupport κ.1 ⊆ Metric.closedBall 0 ρ₀ → ∀ y s, i₀ ≤ s → ∀ x ∈ ring e y s, tsupport (mollifierTest κ ε x : Space d → ℝ) ⊆ Mnh.lshl y (1 / 8 * rs e s) (11 * rs e s) := fun κ hκ y s hs x hx =>
    (mollifierTest_tsupport_subset_cbox κ hκ ε x).trans (ring_room (hroom s hs) (rs_pos he s) hx)
  have hmeas : ∀ (κ κ' : Mollifier d), tsupport κ.1 ⊆ Metric.closedBall 0 ρ₀ → tsupport κ'.1 ⊆ Metric.closedBall 0 ρ₀ → ∀ y s, i₀ ≤ s → ∀ x ∈ ring e y s, ∀ x₀ ∈ ring e y s,
      Measurable[fLoc P h e y s] fun ω => mollifiedField κ ε (h ω) x - mollifiedField κ' ε (h ω) x₀ := fun κ κ' hκ hκ' y s hs x hx x₀ hx₀ => by
    refine HigherDimLQGMetric.measurable_wnsComplete_of_ae_eq ?_ (meas_pair (h := h) (hsupp κ hκ y s hs x hx) (hsupp κ' hκ' y s hs x₀ hx₀) ?_) (ae_eq_refl _)
    · exact ((HigherDimLQGMetric.measurable_distOn_apply (mollifierTest κ ε x)).comp hh.measurable).sub ((HigherDimLQGMetric.measurable_distOn_apply (mollifierTest κ' ε x₀)).comp hh.measurable)
    · rw [integral_mollifierTest, integral_mollifierTest]
  exact
  { he := he
    i₀_ge := hi
    hM := le_rfl
    hθ := le_rfl
    hθi := by positivity
    hlB := hl
    oscφ := fun _ _ _ _ z _ k _ => ⟨0, fun x _ => by simp⟩
    oscU := fun _ _ _ _ x _ => by simp
    locφ := fun y s hs _ x hx x₀ hx₀ => hmeas κ κ hκ hκ y s hs x hx x₀ hx₀
    locU := fun y s hs _ x hx => hmeas κ' κ hκ' hκ y s hs x hx x hx
    count := fun y t a w J F _ _ _ _ _ hw hF => by simpa only [mem_univ, and_true] using hcount y w J F hw hF
    probC := hC
    probU := fun t z _ _ => hU z }

end AlmostSureLFPP.Cub
