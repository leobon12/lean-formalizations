import NonposCharge.Proofs.S16RooFld
import NonposCharge.Proofs.S16Ins
import NonposCharge.Proofs.S16Neg
import NonposCharge.Proofs.S16Til
import NonposCharge.Proofs.S02Lip

/-!
# Proposition 16.21 (`prop:rootavg`): average distance of tilted points

The Cauchy-Schwarz and Jensen inequalities of the text are replaced by `ab ≤ a² + b²` and `abc ≤ a² + b⁴ + c⁴` under the integrals.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

namespace S16Roo

theorem mul_le_sq (x y : ℝ≥0∞) : x * y ≤ x ^ 2 + y ^ 2 := by
  rcases le_total x y with h | h
  · exact (mul_le_mul' h le_rfl).trans ((sq y).symm.le.trans le_add_self)
  · exact (mul_le_mul' le_rfl h).trans ((sq x).symm.le.trans le_self_add)

/-- `xyz ≤ x² + y⁴ + z⁴`. -/
theorem mul_mul_le (x y z : ℝ≥0∞) : x * (y * z) ≤ x ^ 2 + (y ^ 4 + z ^ 4) := by
  refine (mul_le_sq x (y * z)).trans (add_le_add le_rfl ?_)
  calc (y * z) ^ 2 = y ^ 2 * z ^ 2 := mul_pow _ _ _
    _ ≤ (y ^ 2) ^ 2 + (z ^ 2) ^ 2 := mul_le_sq _ _
    _ = _ := by rw [← pow_mul, ← pow_mul]

theorem rpow_le_one_add {u : ℝ≥0∞} {r' r : ℝ} (h0 : 0 ≤ r') (h : r' ≤ r) : u ^ r' ≤ 1 + u ^ r := by
  rcases le_total u 1 with hu | hu
  · exact (ENNReal.rpow_le_one hu h0).trans le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_le hu h).trans le_add_self

variable {d : ℕ}

/-- `|f - g| ≤ N` on the support gives `ν^f ≤ e^{2bN} ν^g`. -/
theorem lintegral_tilted_le {ν : Measure (Space d)} [IsProbabilityMeasure ν] {F : Finset (Space d)} (hF : ν (F : Set (Space d))ᶜ = 0) {b N : ℝ} (hb : 0 ≤ b)
    {f g : C(Space d, ℝ)} (h : ∀ x ∈ F, |f x - g x| ≤ N) (φ : Space d → ℝ≥0∞) :
    ∫⁻ x, φ x ∂(ν.tilted fun u => -b * f u) ≤ ENNReal.ofReal (Real.exp (2 * b * N)) * ∫⁻ x, φ x ∂(ν.tilted fun u => -b * g u) := by
  have hF' : ∀ᵐ x ∂ν, x ∈ F := mem_ae_iff.2 hF
  have hf := integrable_exp_finsupp hF b f
  have hg := integrable_exp_finsupp hF b g
  have pf := integral_exp_pos hf
  have pg := integral_exp_pos hg
  have h1 : ∀ x ∈ F, Real.exp (-b * f x) ≤ Real.exp (b * N) * Real.exp (-b * g x) := fun x hx => by
    rw [← Real.exp_add]
    have := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (h x hx)) hb
    exact Real.exp_le_exp.2 (by linarith)
  have h2 : ∀ x ∈ F, Real.exp (-b * g x) ≤ Real.exp (b * N) * Real.exp (-b * f x) := fun x hx => by
    rw [← Real.exp_add]
    have := mul_le_mul_of_nonneg_left (le_of_abs_le (h x hx)) hb
    exact Real.exp_le_exp.2 (by linarith)
  have h3 : ∫ x, Real.exp (-b * g x) ∂ν ≤ Real.exp (b * N) * ∫ x, Real.exp (-b * f x) ∂ν := by
    rw [← integral_const_mul]
    exact integral_mono_ae hg (hf.const_mul _) (hF'.mono h2)
  rw [lintegral_tilted, lintegral_tilted, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (hF'.mono fun x hx => ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  rw [← mul_div_assoc, div_le_div_iff₀ pf pg]
  calc Real.exp (-b * f x) * ∫ x, Real.exp (-b * g x) ∂ν
      ≤ (Real.exp (b * N) * Real.exp (-b * g x)) * (Real.exp (b * N) * ∫ x, Real.exp (-b * f x) ∂ν) :=
        mul_le_mul (h1 x hx) h3 pg.le (by positivity)
    _ = _ := by rw [show 2 * b * N = b * N + b * N by ring, Real.exp_add]; ring

theorem IsSpread.mono {I : Finset (Fin d)} {A A' t : ℝ} (h : A ≤ A') {ν : Measure (Space d)} (hν : IsSpread I A t ν) : IsSpread I A' t ν :=
  ⟨hν.1, hν.2, fun a ϱ hϱ => (hν.3 a ϱ hϱ).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right h (pow_nonneg ((Real.rpow_pos_of_pos two_pos _).le.trans hϱ) _)))⟩

/-- A finite support inside a set which carries the measure. -/
theorem exists_support {I : Finset (Fin d)} {A t : ℝ} {ν : Measure (Space d)} (hν : IsSpread I A t ν) {K₁ : Set (Space d)} (h : ν K₁ᶜ = 0) :
    ∃ F : Finset (Space d), ν (F : Set (Space d))ᶜ = 0 ∧ ∀ x ∈ F, x ∈ K₁ := by
  classical
  obtain ⟨F, hF⟩ := hν.finite_support
  refine ⟨F.filter (· ∈ K₁), measure_mono_null (t := (F : Set (Space d))ᶜ ∪ K₁ᶜ) (fun x hx => ?_) (measure_union_null hF h), fun x hx => (Finset.mem_filter.1 hx).2⟩
  by_contra hn
  simp only [mem_union, mem_compl_iff, not_or, not_not] at hn
  exact hx (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hn.1, hn.2⟩))

variable [NeZero d] {K : NoiseKernel d}

/-- One outcome: from `h_t = H_t + G` to `H_t`, with `N ≥ sup_Ω |G|`. -/
theorem outcome_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0) {ξ b : ℝ} (hξ : 0 ≤ ξ) (hb : 0 ≤ b) (c : ℝ≥0∞)
    {ν₁ ν₂ : Measure (Space d)} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] {F₁ F₂ : Finset (Space d)} (h₁ : ν₁ (F₁ : Set (Space d))ᶜ = 0)
    (h₂ : ν₂ (F₂ : Set (Space d))ᶜ = 0) {U : Set (Space d)} (hU₁ : ∀ x ∈ F₁, x ∈ U) (hU₂ : ∀ x ∈ F₂, x ∈ U) {r r' : ℝ} (hr' : 0 ≤ r') (hr : r' ≤ r) {ω : Ω} {N : ℝ}
    (hN : ∀ x ∈ U, |S.G ω x| ≤ N) :
    ∫⁻ x, ∫⁻ y, (c * weightedDistanceIn ξ (S.ht t ω) U x y) ^ r' ∂(ν₂.tilted fun u => -b * S.ht t ω u) ∂(ν₁.tilted fun u => -b * S.ht t ω u) ≤
      1 + (ENNReal.ofReal (Real.exp (2 * (4 * b + ξ * r) * N)) +
        ∫⁻ x, ∫⁻ y, (c * weightedDistanceIn ξ (S.sharp t ω) U x y) ^ (2 * r) ∂(ν₂.tilted fun u => -b * S.sharp t ω u) ∂(ν₁.tilted fun u => -b * S.sharp t ω u)) := by
  have hr0 := hr'.trans hr
  have hdiff : ∀ x ∈ U, |S.ht t ω x - S.sharp t ω x| ≤ N := fun x hx => by
    rw [Setup.ht, ContinuousMap.add_apply, add_sub_cancel_left]; exact hN x hx
  have p1 : IsProbabilityMeasure (ν₁.tilted fun u => -b * S.ht t ω u) := isProbabilityMeasure_tilted (integrable_exp_finsupp h₁ b _)
  have p2 : IsProbabilityMeasure (ν₂.tilted fun u => -b * S.ht t ω u) := isProbabilityMeasure_tilted (integrable_exp_finsupp h₂ b _)
  have p3 : IsProbabilityMeasure (ν₁.tilted fun u => -b * S.sharp t ω u) := isProbabilityMeasure_tilted (integrable_exp_finsupp h₁ b _)
  have p4 : IsProbabilityMeasure (ν₂.tilted fun u => -b * S.sharp t ω u) := isProbabilityMeasure_tilted (integrable_exp_finsupp h₂ b _)
  have hD : ∀ x y, weightedDistanceIn ξ (S.ht t ω) U x y ≤ ENNReal.ofReal (Real.exp (ξ * N)) * weightedDistanceIn ξ (S.sharp t ω) U x y := fun x y => by
    have h := weightedSetDistanceIn_le_of_abs_le hξ hdiff {x} {y}
    simpa only [weightedSetDistanceIn_singleton] using h
  set E := ENNReal.ofReal (Real.exp (2 * b * N)) with hE
  set D : Space d → Space d → ℝ≥0∞ := fun x y => c * weightedDistanceIn ξ (S.sharp t ω) U x y with hDdef
  have hE0 : E ≠ ∞ := ENNReal.ofReal_ne_top
  have hpt : ∀ x y, E * (E * (c * weightedDistanceIn ξ (S.ht t ω) U x y) ^ r) ≤
      ENNReal.ofReal (Real.exp (2 * (4 * b + ξ * r) * N)) + D x y ^ (2 * r) := fun x y => by
    have h1 : (c * weightedDistanceIn ξ (S.ht t ω) U x y) ^ r ≤ ENNReal.ofReal (Real.exp (ξ * r * N)) * D x y ^ r := by
      refine (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (hD x y)) hr0).trans (le_of_eq ?_)
      rw [mul_left_comm, ENNReal.mul_rpow_of_nonneg _ _ hr0, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
      congr 3; ring
    calc E * (E * (c * weightedDistanceIn ξ (S.ht t ω) U x y) ^ r)
        ≤ E * (E * (ENNReal.ofReal (Real.exp (ξ * r * N)) * D x y ^ r)) := by gcongr
      _ = ENNReal.ofReal (Real.exp ((4 * b + ξ * r) * N)) * D x y ^ r := by
          rw [← mul_assoc, ← mul_assoc, hE, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add]
          congr 3; ring
      _ ≤ _ := mul_le_sq _ _
      _ = _ := by
          rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          congr 1
          · congr 2; push_cast; ring
          · congr 1; push_cast; ring
  calc _ ≤ ∫⁻ x, ∫⁻ y, (1 + (c * weightedDistanceIn ξ (S.ht t ω) U x y) ^ r) ∂(ν₂.tilted fun u => -b * S.ht t ω u) ∂(ν₁.tilted fun u => -b * S.ht t ω u) :=
        lintegral_mono fun x => lintegral_mono fun y => rpow_le_one_add hr' hr
    _ = 1 + ∫⁻ x, ∫⁻ y, (c * weightedDistanceIn ξ (S.ht t ω) U x y) ^ r ∂(ν₂.tilted fun u => -b * S.ht t ω u) ∂(ν₁.tilted fun u => -b * S.ht t ω u) := by
        simp only [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ 1 + E * ∫⁻ x, E * ∫⁻ y, (c * weightedDistanceIn ξ (S.ht t ω) U x y) ^ r ∂(ν₂.tilted fun u => -b * S.sharp t ω u) ∂(ν₁.tilted fun u => -b * S.sharp t ω u) := by
        refine add_le_add le_rfl ((lintegral_tilted_le h₁ hb (fun x hx => hdiff x (hU₁ x hx)) _).trans (mul_le_mul' le_rfl (lintegral_mono fun x => ?_)))
        exact lintegral_tilted_le h₂ hb (fun x hx => hdiff x (hU₂ x hx)) _
    _ = 1 + ∫⁻ x, ∫⁻ y, E * (E * (c * weightedDistanceIn ξ (S.ht t ω) U x y) ^ r) ∂(ν₂.tilted fun u => -b * S.sharp t ω u) ∂(ν₁.tilted fun u => -b * S.sharp t ω u) := by
        simp only [lintegral_const_mul' _ _ hE0]
    _ ≤ 1 + ∫⁻ x, ∫⁻ y, (ENNReal.ofReal (Real.exp (2 * (4 * b + ξ * r) * N)) + D x y ^ (2 * r)) ∂(ν₂.tilted fun u => -b * S.sharp t ω u)
          ∂(ν₁.tilted fun u => -b * S.sharp t ω u) := by
        gcongr with x y; exact hpt x y
    _ = _ := by simp only [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]; rfl

end S16Roo

open S16Roo in
/-- **Proposition 16.21** (`prop:rootavg`). -/
theorem tilted_average_distance {d : ℕ} [NeZero d] (hd : 3 ≤ d) {K : NoiseKernel d} {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (G : Geometry d)
    {K₁ K₂ : Set (Space d)} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hK₁G : K₁ ⊆ G.core) (hK₂G : K₂ ⊆ G.core) (hdisj : Disjoint K₁ K₂)
    {I₁ I₂ : Finset (Fin d)} (hI₁ : I₁.Nonempty) (hI : I₁.card = I₂.card) {b : ℝ} (hb : 0 ≤ b) (hqb : -charge K ξ < b) (hb2 : b ^ 2 < 2 * I₁.card)
    {A : ℝ} (hA : 1 ≤ A) :
    ∃ r ∈ Ioc (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧ ∀ r' ∈ Ioc (0 : ℝ) r, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0)
      (ν₁ ν₂ : Measure (Space d)), IsSpread I₁ A t ν₁ → IsSpread I₂ A t ν₂ → ν₁ K₁ᶜ = 0 → ν₂ K₂ᶜ = 0 →
        ∫⁻ ω, ∫⁻ x, ∫⁻ y, (ENNReal.ofReal (S.a ξ t)⁻¹ * weightedDistanceIn ξ (S.ht t ω) G.dom x y) ^ r'
          ∂(ν₂.tilted fun u => -b * S.ht t ω u) ∂(ν₁.tilted fun u => -b * S.ht t ω u) ∂P ≤ ENNReal.ofReal C := by
  -- the constants
  obtain ⟨δ₀, hδ₀, hdis⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ x ∈ K₁, ∀ y ∈ K₂, δ₀ ≤ ‖x - y‖ := by
    obtain ⟨δ, hδ, h⟩ := hdisj.exists_cthickenings hK₁ hK₂.isClosed
    refine ⟨δ, hδ, fun x hx y hy => not_lt.1 fun hlt => ?_⟩
    exact disjoint_left.1 h (Metric.mem_cthickening_of_dist_le y x δ K₁ hx (by rw [dist_comm, dist_eq_norm]; exact hlt.le))
      (Metric.self_subset_cthickening K₂ hy)
  obtain ⟨R, hR⟩ := G.isBounded_dom.subset_closedBall (0 : Space d)
  have hbox : ∀ x ∈ G.core, x ∈ cbox (0 : Space d) (max A R) := fun x hx i => by
    have h1 : ‖x‖ ≤ R := by simpa using hR (G.core_subset hx)
    rw [PiLp.zero_apply, sub_zero]
    exact ((PiLp.norm_apply_le x i).trans h1).trans (le_max_right _ _)
  have hA' : 1 ≤ max A R := hA.trans (le_max_left _ _)
  have hI₂ : I₂.Nonempty := Finset.card_pos.1 (hI ▸ hI₁.card_pos)
  obtain ⟨p, hp, Cp, hCp, hmom⟩ := inserted_moments hd hξ hq G hb (by linarith)
  obtain ⟨C₁, hC₁, hM₁⟩ := tilted_mass_negative_moments hd K hI₁ hb hb2 hA' (v := 4) (by norm_num)
  obtain ⟨C₂, hC₂, hM₂⟩ := tilted_mass_negative_moments hd K hI₂ hb (hI ▸ hb2) hA' (v := 4) (by norm_num)
  obtain ⟨Ct, hCt, htilt⟩ := two_point_tilting_general hd K hb hδ₀
  obtain ⟨CG, hCG, hG⟩ := exists_G_moment hd K G.isBounded_dom.isCompact_closure (q := 2 * (4 * b + ξ * (p / 4))) (by have := hp.1; positivity)
  refine ⟨p / 4, ⟨by linarith [hp.1], by linarith [hp.2]⟩, 1 + (CG + Ct * (Cp + (C₁ + C₂))), by positivity,
    fun r' hr' {Ω _ P} S t ν₁ ν₂ hν₁ hν₂ hs₁ hs₂ => ?_⟩
  have := S.isProbabilityMeasure
  have := hν₁.isProbabilityMeasure
  have := hν₂.isProbabilityMeasure
  obtain ⟨F₁, hF₁, hF₁K⟩ := exists_support hν₁ hs₁
  obtain ⟨F₂, hF₂, hF₂K⟩ := exists_support hν₂ hs₂
  obtain ⟨N, hNm, hNG, hNmom⟩ := hG S
  have hcomp : ∀ {K' : Set (Space d)} {ν : Measure (Space d)}, K' ⊆ G.core → ν K'ᶜ = 0 → ν (cbox 0 (max A R))ᶜ = 0 := fun h1 h2 =>
    measure_mono_null (compl_subset_compl.2 fun x hx => hbox x (h1 hx)) h2
  -- the masses
  have hMm : ∀ {ν : Measure (Space d)} {F : Finset (Space d)}, ν (F : Set (Space d))ᶜ = 0 → Measurable (S.massM b t ν) := fun {ν F} h =>
    (measurable_tiltM b t h).comp (S.measurable_sharp t)
  have e4 : ∀ m : ℝ≥0∞, m⁻¹ ^ 4 = m ^ (-4 : ℝ) := fun m => by
    rw [ENNReal.rpow_neg, ← ENNReal.inv_rpow]; exact_mod_cast (ENNReal.rpow_natCast m⁻¹ 4).symm
  -- the tilting
  set Φ : C(Space d, ℝ) → Space d → Space d → ℝ≥0∞ := fun f x y => (ENNReal.ofReal (S.a ξ t)⁻¹ * weightedDistanceIn ξ f G.dom x y) ^ (2 * (p / 4)) with hΦ
  have hΦm : ∀ x ∈ F₁, ∀ y ∈ F₂, Measurable fun f => Φ f x y := fun x hx y hy => by
    have h := measurable_dist_sub hd hξ (Or.inl G.isOpen_dom : OpenOrConvex G.dom) (continuous_const (y := (0 : ℝ)))
      (G.core_subset (hK₁G (hF₁K x hx))) (G.core_subset (hK₂G (hF₂K y hy)))
    simp only [sub_zero] at h
    exact (h.const_mul _).pow_const _
  have hpair : ∀ x ∈ F₁, ∀ y ∈ F₂, ∫⁻ ω, Φ (S.insertedB b t x y ω) x y / (S.massM b t ν₁ ω * S.massM b t ν₂ ω) ∂P ≤ ENNReal.ofReal (Cp + (C₁ + C₂)) := by
    intro x hx y hy
    have hpt : ∀ ω, Φ (S.insertedB b t x y ω) x y / (S.massM b t ν₁ ω * S.massM b t ν₂ ω) ≤
        (ENNReal.ofReal (S.a ξ t)⁻¹ * weightedDistanceIn ξ (S.insertedB b t x y ω) G.dom x y) ^ p + (S.massM b t ν₁ ω ^ (-4 : ℝ) + S.massM b t ν₂ ω ^ (-4 : ℝ)) := by
      intro ω
      have hp1 : S.massM b t ν₁ ω ≠ 0 ∧ S.massM b t ν₁ ω ≠ ∞ := tiltM_pos hF₁ b t (S.sharp t ω)
      rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hp1.1) (Or.inl hp1.2), ← e4, ← e4]
      refine (mul_mul_le _ _ _).trans (add_le_add (le_of_eq ?_) le_rfl)
      rw [hΦ, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      congr 1; push_cast; ring
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_right (g := fun ω => S.massM b t ν₁ ω ^ (-4 : ℝ) + S.massM b t ν₂ ω ^ (-4 : ℝ)) _ (((hMm hF₁).pow_const _).add ((hMm hF₂).pow_const _)), lintegral_add_left ((hMm hF₁).pow_const _),
      ENNReal.ofReal_add hCp.le (by positivity), ENNReal.ofReal_add hC₁.le hC₂.le]
    exact add_le_add (hmom S t x (hK₁G (hF₁K x hx)) y (hK₂G (hF₂K y hy))) (add_le_add
      (hM₁ S t ν₁ (IsSpread.mono (le_max_left _ _) hν₁) (hcomp hK₁G hs₁)) (hM₂ S t ν₂ (IsSpread.mono (le_max_left _ _) hν₂) (hcomp hK₂G hs₂)))
  have hZ : ∫⁻ ω, ∫⁻ x, ∫⁻ y, Φ (S.sharp t ω) x y ∂(ν₂.tilted fun u => -b * S.sharp t ω u) ∂(ν₁.tilted fun u => -b * S.sharp t ω u) ∂P ≤
      ENNReal.ofReal (Ct * (Cp + (C₁ + C₂))) := by
    refine (htilt S t ν₁ ν₂ F₁ F₂ hF₁ hF₂ (fun x hx y hy => hdis x (hF₁K x hx) y (hF₂K y hy)) Φ hΦm).trans ?_
    rw [ENNReal.ofReal_mul hCt.le]
    refine mul_le_mul' le_rfl ?_
    have hF₁' : ∀ᵐ x ∂ν₁, x ∈ F₁ := mem_ae_iff.2 hF₁
    have hF₂' : ∀ᵐ y ∂ν₂, y ∈ F₂ := mem_ae_iff.2 hF₂
    calc _ ≤ ∫⁻ _, ∫⁻ _, ENNReal.ofReal (Cp + (C₁ + C₂)) ∂ν₂ ∂ν₁ :=
          lintegral_mono_ae (hF₁'.mono fun x hx => lintegral_mono_ae (hF₂'.mono fun y hy => hpair x hx y hy))
      _ = _ := by simp only [lintegral_const, measure_univ, mul_one]
  -- the end
  refine (lintegral_mono_ae (hNG.mono fun ω hω => outcome_le S t hξ.le hb (ENNReal.ofReal (S.a ξ t)⁻¹) hF₁ hF₂
    (fun x hx => G.core_subset (hK₁G (hF₁K x hx))) (fun x hx => G.core_subset (hK₂G (hF₂K x hx))) hr'.1.le hr'.2 fun x hx => hω x (subset_closure hx))).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_add_left (hNm.const_mul _).exp.ennreal_ofReal, lintegral_const, measure_univ, mul_one,
    ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_add hCG.le (by positivity)]
  exact add_le_add le_rfl (add_le_add hNmom hZ)

end NonposCharge.Proofs
