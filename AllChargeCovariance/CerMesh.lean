import AllChargeCovariance.CerNeg
import NonposCharge.Defs.S05
import NonposCharge.Proofs.S06MomDet
import NonposCharge.Proofs.S09CertLow

/-!
# The certificate for `q > 0`: the cut of the unit certificate for `q > 0`

The mesh of `NonposCharge` (`LabelData`, `IsRoutePoly`: these do not know the metric) is used with the edges `edgeCost` of the metric `D̄` itself: internal distances in the box `obox 0 R₁` of the metric
at the vertex, with the levels `H_k` removed.

* `EdgeFinite` (only here `q > 0` is used): an edge is almost surely finite.
* `EdgeLocal`: an edge at the vertex `z`, level `k`, is a function of the noise near `z` of the scales `≤ 2^{-k}`.
* `MeshTail`: with probability close to `1` the event `MeshGood` holds from the level `M` on.
* `MeshCert`: deterministic, `MeshGood` implies the certificate.
* `unitCertificate_of_mesh`: assembly.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric PositiveQMetric.S01 HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd LAdj)
open NonposCharge NonposCharge.Proofs
open scoped NNReal ENNReal

namespace AllChargeCovariance.Cer
open NonposCharge.Proofs.Sys14 S10Loc S10Lim S10Can S10Scl S10Lcl

variable {d : ℕ}

/-- The cost of the edge from `z` to `z + 2^{-k} u`: the distance of `0` and `u` in `obox 0 R₁`, for the metric `D^{z,k}(x,y) = 2^k κ_k^{-1} (e^{-ξ η_k} · D)(z + 2^{-k}x, z + 2^{-k}y)`. -/
def edgeCost (ξ : ℝ) (κ : ℕ → PosReal) (η : ℕ → Space d → ℝ) (E : ExtMetric (Space d)) (k : ℕ) (z u : Space d) : ℝ≥0∞ :=
  NonposCharge.intDist (zoomMet ξ (κ k) (η k) z k E) (obox 0 (rOne d)) 0 u

/-- `vtx k n' - vtx k n = 2^{-k} levVec n n'`. -/
def levVec (n n' : Zd d) : Space d := latPt (meshL d) (n' - n)

/-- `vtx (k+1) (child n) - vtx k n = 2^{-k} intVec`. -/
def intVec (d : ℕ) : Space d := latPt (meshL d / 2) (child 0)

/-- The labels with these edges and the constant threshold `T`, in `Ω = obox 0 18`. -/
def meshLab (ξ : ℝ) (κ : ℕ → PosReal) (η : ℕ → Space d → ℝ) (E : ExtMetric (Space d)) (T : ℝ) (top : ℕ) : LabelData d where
  dom := obox 0 18
  top := top
  level k n n' := edgeCost ξ κ η E k (vtx k n) (levVec n n')
  inter k n := edgeCost ξ κ η E k (vtx k n) (intVec d)
  thr _ := ENNReal.ofReal T

/-- The good event from the level `M` on: small clusters of bad vertices, small oscillation of the levels at distance `poly(k) 2^{-k}`, and `|η_k| ≤ C₁ k`. -/
structure MeshGood (ξ : ℝ) (κ : ℕ → PosReal) (P₀ : Polynomial ℝ) (T C₁ : ℝ) (M : ℕ) (η : ℕ → Space d → ℝ) (E : ExtMetric (Space d)) : Prop where
  clusters : ∀ k : ℕ, M ≤ k → (meshLab ξ κ η E T (k + 1)).eventR k
  osc : ∀ k : ℕ, M ≤ k → ∀ x ∈ obox (0 : Space d) 18, ∀ y ∈ obox (0 : Space d) 18, (∀ i, |x i - y i| ≤ 16 * P₀.eval (k : ℝ) * (2 : ℝ) ^ (-(k : ℝ))) →
    |η k x - η k y| ≤ Real.log 2 / (200 * ξ) * k
  sup : ∀ k : ℕ, M ≤ k → ∀ x ∈ cbox (0 : Space d) 18, |η k x| ≤ C₁ * k

/-- The lower bound (C2) for all pairs of points. -/
def LowAt (ξ q c : ℝ) (M : ℕ) (η : ℕ → Space d → ℝ) (E : ExtMetric (Space d)) : Prop :=
  ∀ l : ℕ, M ≤ l → ∀ x ∈ cbox (0 : Space d) 16, ∀ y, y ∉ obox x ((2 : ℝ) ^ (2 - (l : ℝ))) → ENNReal.ofReal (c⁻¹ * uFun ξ q η l x) ≤ E (x, y)

variable [NeZero d]

/-- **Part 1.** An edge is almost surely finite. -/
def EdgeFinite (K : NoiseKernel d) (X : Distribution d → LSCMetric (Space d)) : Prop :=
  ∀ u ∈ obox (0 : Space d) (rOne d), ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ᵐ ω ∂P, NonposCharge.intDist (S.barMet X ω) (obox 0 (rOne d)) 0 u < ∞

/-- **Part 2.** An edge is a function of the noise near the vertex. -/
def EdgeLocal (K : NoiseKernel d) (ξ : ℝ) (X : Distribution d → LSCMetric (Space d)) : Prop :=
  ∀ R : ℝ, IsKernelRadius K R → ∀ u ∈ obox (0 : Space d) (rOne d), ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ) (z : Space d),
    ∃ Y : Ω → ℝ≥0∞, Measurable[noiseBlockSigma P S.W (noiseBox (obox z (rOne d * (2 : ℝ) ^ (-(k : ℝ)))) (R * (2 : ℝ) ^ (-(k : ℝ))) 0 ((2 : ℝ) ^ (-(k : ℝ))))] Y ∧
      ∀ᵐ ω ∂P, edgeCost ξ (kapX K ξ) (S.levels ω) (S.barMet X ω) k z u = Y ω

/-- **Part 3.** The good event has probability close to `1` for large `M`, for all setups. -/
def MeshTail (K : NoiseKernel d) (ξ : ℝ) (X : Distribution d → LSCMetric (Space d)) : Prop :=
  ∀ P₀ : Polynomial ℝ, IsRoutePoly d P₀ → ∃ T C₁ : ℝ, 0 < T ∧ 0 < C₁ ∧ ∀ p : ℝ, 0 < p → ∃ M : ℕ, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
    P {ω | ¬ MeshGood ξ (kapX K ξ) P₀ T C₁ M (S.levels ω) (S.barMet X ω)} ≤ ENNReal.ofReal p

/-- **Part 4.** Deterministic: the good event and the lower bound give the certificate. -/
def MeshCert (K : NoiseKernel d) (ξ : ℝ) : Prop :=
  ∀ P₀ : Polynomial ℝ, IsRoutePoly d P₀ → ∀ T C₁ c : ℝ, 0 < T → 0 < C₁ → 0 < c → ∀ M : ℕ, ∃ L : ℕ, ∀ (η : ℕ → Space d → ℝ) (E : ExtMetric (Space d)), (∀ l, Continuous (η l)) →
    IsLocallyRegular E → MeshGood ξ (kapX K ξ) P₀ T C₁ M η E → LowAt ξ (charge K ξ) c M η E → Certified ξ (charge K ξ) L ⊤ η E E

variable {K : NoiseKernel d} {ξ : ℝ} {X : Distribution d → LSCMetric (Space d)}

theorem level_zero {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ω : Ω) (x : Space d) : S.levels ω 0 x = 0 := by
  simpa [Setup.levels] using S.band_self 0 x ω

/-- The label `(0,0)`. -/
theorem label_zero {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ω : Ω) (E : ExtMetric (Space d)) :
    labelEta (S.levels ω) 0 0 = S.levels ω ∧ labelMet ξ (kapX K ξ) (S.levels ω) E 0 0 = E := by
  have e0 := level_zero S ω 0
  constructor
  · funext l x; simp only [labelEta, e0, CharP.cast_eq_zero, neg_zero, Real.rpow_zero, one_smul, zero_add, sub_zero]
  · refine ExtMetric.ext fun ⟨x, y⟩ => ?_
    have hk : ((kapX K ξ 0 : PosReal) : ℝ) = 1 := by change (2 : ℝ) ^ (chi K ξ * ((0 : ℕ) : ℝ)) = 1; simp
    rw [labelMet_apply, e0, hk]; simp

/-- (C2) at the label `(0,0)`, for all setups. -/
theorem low_tail (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongExpMetric ξ (charge K ξ) X) : ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ, 0 < p → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), P {ω | ¬ LowAt ξ (charge K ξ) c M (S.levels ω) (S.barMet X ω)} ≤ ENNReal.ofReal p := by
  obtain ⟨Ω₀, _, P₀, ⟨S₀⟩⟩ := Setup.exists_probabilitySpace (d := d) (by omega) K
  obtain ⟨B, hB⟩ := exists_bar hd hξ hX S₀
  obtain ⟨Cs, -, h⟩ := bounds_self hd hξ hX hB
  obtain ⟨C, hC, h⟩ := h 1 le_rfl
  refine ⟨C, hC, fun p hp => ?_⟩
  have ht : Tendsto (fun M : ℕ => C * (2 : ℝ) ^ (-(1 * (M : ℝ)))) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul C
    rw [mul_zero] at h1
    refine h1.congr fun M => ?_
    rw [one_mul, Real.rpow_neg two_pos.le, Real.rpow_natCast, one_div, inv_pow]
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (ht.eventually (eventually_lt_nhds hp))
  refine ⟨max 1 M₀, fun M hM {Ω _ P} S => ?_⟩
  refine prob_le_noise hB S (fun f D => LowAt ξ (charge K ξ) C M f D) ?_
  refine le_trans (measure_mono ?_) ((h 0 M ((le_max_left _ _).trans hM)).trans (ENNReal.ofReal_le_ofReal (hM₀ M ((le_max_right _ _).trans hM)).le))
  intro w hw h'
  refine hw fun l hl x hx y hy => ?_
  have g := ((h' l hl).2 x hx y hy).1
  have e := label_zero (ξ := ξ) (setup₀ S₀) w (B w)
  rw [levels_setup₀] at e
  change _ ≤ labelMet ξ (kapX K ξ) _ _ 0 0 (x, y) at g
  rw [e.1, e.2] at g
  exact g

/-- **Assembly.** -/
theorem unitCertificate_of_mesh (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongExpMetric ξ (charge K ξ) X) (h3 : MeshTail K ξ X) (h4 : MeshCert K ξ) : UnitCertificate K ξ X := by
  intro p₀ hp₀
  obtain ⟨P₀, hP₀⟩ := good_routes hd
  obtain ⟨T, C₁, hT, hC₁, h3⟩ := h3 P₀ hP₀
  obtain ⟨c, hc, hlow⟩ := low_tail hd hξ hX
  obtain ⟨M₁, h1⟩ := h3 (p₀ / 2) (half_pos hp₀)
  obtain ⟨M₂, h2⟩ := hlow (p₀ / 2) (half_pos hp₀)
  obtain ⟨L, hL⟩ := h4 P₀ hP₀ T C₁ c hT hC₁ hc (max M₁ M₂)
  refine ⟨L, fun {Ω _ P} S => ?_⟩
  have h := (measure_union_le (μ := P) _ _).trans (add_le_add (h1 S) (h2 (max M₁ M₂) (le_max_right _ _) S))
  rw [← ENNReal.ofReal_add (half_pos hp₀).le (half_pos hp₀).le, add_halves] at h
  refine (measure_mono_ae ?_).trans h
  filter_upwards [ae_isLocallyRegular_barMet hd hξ hX S] with ω hreg hw
  by_contra hno
  rw [mem_union, not_or] at hno
  have g1 := not_not.1 hno.1
  refine hw ?_
  change Certified _ _ _ _ _ _ _
  rw [(label_zero (ξ := ξ) S ω (S.barMet X ω)).1, (label_zero S ω (S.barMet X ω)).2]
  exact hL _ _ (fun l => S.continuous_H l.cast_nonneg ω) hreg ⟨fun k hk => g1.clusters k ((le_max_left _ _).trans hk),
    fun k hk => g1.osc k ((le_max_left _ _).trans hk), fun k hk => g1.sup k ((le_max_left _ _).trans hk)⟩ (not_not.1 hno.2)

end AllChargeCovariance.Cer
