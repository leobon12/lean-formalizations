import StrongConfluence.LfpLimit
import StrongConfluence.LfpWeyl

/-!
# Limits of LFPP: (M1) and (M2) for the limit assignment

For `Good ξ a reg u μ`, `μ` the law of the field pinned by `ρ`: the clauses `measurable`, `length`, `curves`, `component`, `add_const`, `add_smooth` of `IsExponentialMetric` for `limD ξ a reg u`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric NonposCharge AllChargeCovariance
open scoped Distributions ENNReal

namespace StrongConfluence.Lfp

variable {d : ℕ} {ξ : ℝ} {a : ℝ → ℝ} {reg : ℝ → Dist (Space d) → C(Space d, ℝ)} {u : ℕ → ℝ} {ρ : PinDensity (Space d)} {μ : Measure (Dist (Space d))}

theorem law_eq (hμ : IsPinnedField ρ id μ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Dist (Space d)} (hh : IsPinnedField ρ h P) : P.map h = μ := by
  rw [Pin.law_unique ρ hh hμ, Measure.map_id]

theorem ae_field (hμ : IsPinnedField ρ id μ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Dist (Space d)} (hh : IsPinnedField ρ h P) {p : Dist (Space d) → Prop} (hp : ∀ᵐ g ∂μ, p g) :
    ∀ᵐ ω ∂P, p (h ω) := ae_of_ae_map (measurable_field hh).aemeasurable (by rw [law_eq hμ hh]; exact hp)

theorem pairHomeo_one (p : Space d × Space d) : pairHomeo one_pos (0 : Space d) p = p := by
  obtain ⟨x, y⟩ := p; rw [pairHomeo_apply]; simp

theorem lfppEpi_add_const (ξ A : ℝ) {φ ψ : C(Space d, ℝ)} {c : ℝ} (h : ∀ x, ψ x = φ x + c) (p : Space d × Space d) :
    lfppEpi ξ A ψ p = ENNReal.ofReal (Real.exp (ξ * c)) * lfppEpi ξ A φ (pairHomeo one_pos (0 : Space d) p) := by
  rw [pairHomeo_one, lfppEpi_apply, lfppEpi_apply, lfpp_add_const ξ h, mul_left_comm]

/-- adding a constant to a field for which the regularization commutes with it -/
theorem limD_add_const {g : Dist (Space d)} {c : ℝ} (h : ∀ n x, reg (u n) (addF g fun _ => c) x = reg (u n) g x + c)
    (hconv : Tendsto (fun n => approx ξ a reg (u n) g) atTop (𝓝 (limD ξ a reg u g).toEpigraph)) (p : Space d × Space d) :
    limD ξ a reg u (addF g fun _ => c) p = ENNReal.ofReal (Real.exp (ξ * c)) * limD ξ a reg u g p := by
  rw [limD_eq (tendsto_simMetric hconv (Real.exp_pos (ξ * c)) one_pos 0 (s := fun _ => ENNReal.ofReal (Real.exp (ξ * c))) tendsto_const_nhds fun n p => lfppEpi_add_const ξ _ (h n) p)]
  change _ * limD ξ a reg u g (pairHomeo one_pos 0 p) = _
  rw [pairHomeo_one]

theorem mul_weyl_le {α : Type*} (D : ExtMetric α) (w : α → ℝ) {c : ℝ} (hc : 0 < c) (p : α × α) : ENNReal.ofReal c * weyl D w p ≤ weyl D (fun x => c * w x) p := by
  refine le_weyl fun P a b hP hL ha hb => ?_
  rw [← show (P a, P b) = p from Prod.ext ha hb]
  refine (mul_le_mul' le_rfl (weyl_le D w hP hL)).trans (le_of_eq ?_)
  unfold arcIntegral
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun t => (ENNReal.ofReal_mul hc.le).symm

theorem weyl_const_mul {α : Type*} (D : ExtMetric α) (w : α → ℝ) {c : ℝ} (hc : 0 < c) (p : α × α) : weyl D (fun x => c * w x) p = ENNReal.ofReal c * weyl D w p := by
  refine le_antisymm ?_ (mul_weyl_le D w hc p)
  have h := mul_weyl_le D (fun x => c * w x) (inv_pos.2 hc) p
  simp only [inv_mul_cancel_left₀ hc.ne'] at h
  rw [ENNReal.ofReal_inv_of_pos hc] at h
  rwa [mul_comm, ← div_eq_mul_inv, ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top, mul_comm] at h

variable (hreg : IsRegularization reg) (hμ : IsPinnedField ρ id μ) (G : Good ξ a reg u μ)
include hreg hμ G

theorem ae_reg_const [IsProbabilityMeasure μ] (c : ℝ) : ∀ᵐ g ∂μ, ∀ n x, reg (u n) (addF g fun _ => c) x = reg (u n) g x + c :=
  ae_all_iff.2 fun n => hreg.add_const (u n) (G.pos n) μ id hμ.field (fun _ => c) measurable_const

/-- (M2) for constants -/
theorem clause_const [IsProbabilityMeasure μ] {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Dist (Space d)) (hh : IsPinnedField ρ h P) (c : ℝ) :
    ∀ᵐ ω ∂P, ∀ x y : Space d, limD ξ a reg u (addF (h ω) fun _ => c) (x, y) = ENNReal.ofReal (Real.exp (ξ * c)) * limD ξ a reg u (h ω) (x, y) := by
  filter_upwards [ae_field hμ hh (ae_reg_const hreg hμ G c), ae_field hμ hh G.conv] with ω h1 h2 x y using limD_add_const h1 h2 (x, y)

/-- **(M2) for smooth functions**: the shifted field after repinning has equivalent law, hence both converge jointly to the assigned metrics, including the constant factor for the pin. -/
theorem clause_smooth [IsProbabilityMeasure μ] (hd : 2 ≤ d) (hξ : 0 < ξ) (ha : ∀ ε, 0 < ε → 0 < a ε) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Dist (Space d))
    (hh : IsPinnedField ρ h P) (f : 𝓓((⊤ : Opens (Space d)), ℝ)) :
    ∀ᵐ ω ∂P, ∀ x y : Space d, limD ξ a reg u (addF (h ω) f) (x, y) = weyl (limD ξ a reg u (h ω)).toExtMetric (fun z => Real.exp (ξ * f z)) (x, y) := by
  obtain ⟨fε, hfε, hsm⟩ := hreg.add_smooth f
  set c := pair ρ f
  let k : Ω → Dist (Space d) := fun ω => addF (addF (h ω) f) fun _ => -c
  have hkm : Measurable k := by
    let F : C(Space d, ℝ) := ⟨f, f.contDiff.continuous⟩
    exact (HigherDimLQGMetric.measurable_addConst_left (-c)).comp ((HigherDimLQGMetric.measurable_addFun_left F).comp (measurable_field hh))
  have hk : ∀ {p : Dist (Space d) → Prop}, (∀ᵐ g ∂μ, p g) → ∀ᵐ ω ∂P, p (k ω) := fun hp => by
    refine ae_of_ae_map hkm.aemeasurable ((shift_ac hd ρ f hh).ae_le ?_)
    rw [law_eq hμ hh]; exact hp
  have hback : ∀ ω, (addF (k ω) fun _ => c) = addF (h ω) f := fun ω => by rw [addF_add_const, neg_add_cancel, addF_zero]
  filter_upwards [ae_field hμ hh G.conv, hk G.conv, hk G.length, hk (ae_reg_const hreg hμ G c), ae_all_iff.2 fun n => hsm (u n) (G.pos n) P h hh.field] with ω h1 h2 h3 h4 h5 x y
  have h6 : ∀ n z, reg (u n) (k ω) z = reg (u n) (h ω) z + fε (u n) z - c := fun n z => by
    have := h4 n z
    rw [hback, h5 n z] at this
    linarith
  have h7 := weyl_of_limits hξ (fun n => ha _ (G.pos n)) h1 h2 (f := fun z => f z - c) (f.contDiff.continuous.sub continuous_const) (fun ε hε => by
    filter_upwards [G.zero.eventually (Metric.tendstoUniformly_iff.1 hfε ε hε)] with n hn z
    have h8 := (hn z).le
    rw [dist_comm, Real.dist_eq] at h8
    rw [h6, show reg (u n) (h ω) z + fε (u n) z - c - reg (u n) (h ω) z - (f z - c) = fε (u n) z - f z by ring]
    exact h8) h3 (x, y)
  rw [← hback, limD_add_const h4 h2, h7, ← weyl_const_mul _ _ (Real.exp_pos _)]
  congr 1
  funext z
  rw [← Real.exp_add]; congr 1; ring

omit hreg in
/-- (M1), finite rectifiable curves are Euclidean continuous: also without the length -/
theorem clause_curves {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Dist (Space d)) (hh : IsPinnedField ρ h P) :
    ∀ᵐ ω ∂P, ∀ (γ : ℝ → Space d) (s t : ℝ), (limD ξ a reg u (h ω)).toExtMetric.IsCurve γ s t → (limD ξ a reg u (h ω)).toExtMetric.len γ s t ≠ ∞ → ContinuousOn γ (Icc s t) := by
  filter_upwards [ae_field hμ hh G.conv] with ω h1 γ s t hγ _ using (barrier h1).continuousOn hγ.2

omit hreg in
theorem clause_measurable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Dist (Space d)) (hh : IsPinnedField ρ h P) : AEMeasurable (fun ω => limD ξ a reg u (h ω)) P := by
  have h1 := G.meas
  rw [← law_eq hμ hh] at h1
  exact h1.comp_aemeasurable (measurable_field hh).aemeasurable

end StrongConfluence.Lfp
