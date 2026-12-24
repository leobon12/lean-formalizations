import AlmostSureLFPP.SkelD2
import AlmostSureLFPP.NerNrm

/-!
# Step D3 (points), `d ≥ 3`

`high`: Theorem 1.2 of `PositiveQMetric` has the convergence of the point distance for its own unit `a_ε` and its own metric `D₀`. If also `m_ε⁻¹ T_ε → D`, then along subsequences `a_ε/m_ε` converges to some `c ∈ (0,∞)` (crossing costs, `Ner.crs_bounds`) and `D = c D₀`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge AllChargeCovariance
open HigherDimLQGMetric (normLGFLaw IsNormalizedLGF)
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal

namespace AlmostSureLFPP.Pdi
variable {d : ℕ}

/-- epigraph convergence passes to subsequences -/
theorem epi_comp {ψ : ℝ} {c : ℕ → ℝ} {f : ℕ → C(Space d, ℝ)} {D : LSCMetric (Space d)} (h : Assembly.EpiConverges (fun n p => ENNReal.ofReal (c n) * lfppDist ψ (f n) p) D) {s : ℕ → ℕ} (hs : StrictMono s) :
    Assembly.EpiConverges (fun n p => ENNReal.ofReal (c (s n)) * lfppDist ψ (f (s n)) p) D :=
  Skel.tendsto_scT.2 ((Skel.tendsto_scT.1 h).comp hs.tendsto_atTop)

/-- two limits of the same metrics with different units -/
theorem limit_le {ψ : ℝ} {b b' ρ : ℕ → ℝ} {f : ℕ → C(Space d, ℝ)} {D D' : LSCMetric (Space d)} (h : Assembly.EpiConverges (fun n p => ENNReal.ofReal (b n) * lfppDist ψ (f n) p) D)
    (h' : Assembly.EpiConverges (fun n p => ENNReal.ofReal (b' n) * lfppDist ψ (f n) p) D') (hρ : ∀ n, 0 ≤ ρ n) (hb : ∀ n, b n = ρ n * b' n) {c : ℝ} (hc : 0 < c) (hl : Tendsto ρ atTop (𝓝 c)) (p : Space d × Space d) :
    D p ≤ ENNReal.ofReal c * D' p := by
  obtain ⟨z, hz, h2⟩ := h'.2 p
  refine (h.1 z p hz).trans (le_of_eq (Tendsto.liminf_eq ?_))
  have h3 := ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal hl) (.inl (ENNReal.ofReal_pos.2 hc).ne') h2 (.inr ENNReal.ofReal_ne_top)
  refine h3.congr fun n => ?_
  change ENNReal.ofReal (ρ n) * (ENNReal.ofReal (b' n) * _) = ENNReal.ofReal (b n) * _
  rw [← mul_assoc, ← ENNReal.ofReal_mul (hρ n), hb]

/-- **D3 for `d ≥ 3`.** -/
theorem high (hd : 3 ≤ d) {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hch : Skel.IsCh d ψ q) (hq : 0 < q) (hD : IsLQGMetric ψ q D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) (ϱ : Mollifier d) (m : Scale → ℝ) (hm : ∀ ε, 0 < m ε)
    (H : Skel.ConvP P ψ m (fun ε ω => mollifiedField ϱ ε (h ω)) fun ω => D (h ω)) : Skel.NConv P ψ m (fun ε ω => mollifiedField ϱ ε (h ω)) (fun ω => D (h ω)) pointPair := by
  have hne : NeZero d := ⟨by omega⟩
  have hψ : 0 < ψ := Skel.psi_pos hD
  obtain ⟨K⟩ := Nzr.nonempty_noiseKernel (d := d) (by omega)
  have hK : setCharge K ψ = q := by
    rcases hch with ⟨-, h1⟩ | ⟨h1, -⟩
    · exact h1 K
    · omega
  subst hK
  let p : Assembly.Parameters := ⟨d, hd, ⟨ψ, hψ⟩, ϱ⟩
  have hQ : setCharge K ψ = Assembly.Q p := AllChargeCovariance.ST.setCharge_eq_Q p K hq
  have hu : STMTREC.upperExponent p = ((Assembly.Q p : ℝ) : EReal) := StatementProvider.upperExponentBody_eq p
  have hu0 : 0 < STMTREC.upperExponent p := by rw [hu]; exact_mod_cast hQ ▸ hq
  obtain ⟨q, hq1, -, -, D₀, hD₀, -, hJ, hR, -, -, -⟩ := StatementProvider.theorem12 hu0
  have hqQ : q.1 = setCharge K ψ := (EReal.coe_injective (hq1.symm.trans hu)).trans hQ.symm
  have hs : IsStrongMetric ψ (setCharge K ψ) D₀ := by
    have hS : Assembly.Strong p D₀ := ⟨hQ ▸ hq, hD₀.1, by unfold Assembly.ExactCovariance; rw [← hQ, ← hqQ]; exact hD₀.2⟩
    have h1 := (S01.strong_iff_isStrongAssignment p D₀).1 hS
    rw [← hQ] at h1
    exact (AllChargeCovariance.ST.isStrongMetric_iff_of_pos hd K hψ hq D₀).2 h1
  have hD' : IsLQGMetric ψ (setCharge K ψ) D₀ := .higher hψ hd hs
  set a : Scale → ℝ := Assembly.a p with ha'
  have ha : ∀ ε, 0 < a ε := PositiveQMetric.S11.a_pos (p := p)
  intro ε hε
  obtain ⟨s₁, hs₁, H1⟩ := H ε hε
  obtain ⟨s₂, hs₂, H2⟩ := hJ P h hh (fun n => ε (s₁ n)) (hε.comp hs₁.tendsto_atTop)
  obtain ⟨s₃, hs₃, H3⟩ := hR P h hh (fun n => ε (s₁ (s₂ n))) ((hε.comp hs₁.tendsto_atTop).comp hs₂.tendsto_atTop)
  let e : ℕ → Scale := fun n => ε (s₁ (s₂ (s₃ n)))
  have E1 : ∀ᵐ ω ∂P, Assembly.EpiConverges (fun n p => ENNReal.ofReal (m (e n))⁻¹ * lfppDist ψ (mollifiedField ϱ (e n) (h ω)) p) (D (h ω)) := H1.mono fun ω h1 =>
    epi_comp (c := fun n => (m (ε (s₁ n)))⁻¹) (f := fun n => mollifiedField ϱ (ε (s₁ n)) (h ω)) h1 (hs₂.comp hs₃)
  have E2 : ∀ᵐ ω ∂P, Assembly.EpiConverges (fun n p => ENNReal.ofReal (a (e n))⁻¹ * lfppDist ψ (mollifiedField ϱ (e n) (h ω)) p) (D₀ (h ω)) := H2.mono fun ω h1 =>
    epi_comp (c := fun n => (a (ε (s₁ (s₂ n))))⁻¹) (f := fun n => mollifiedField ϱ (ε (s₁ (s₂ n))) (h ω)) h1.1 hs₃
  -- the ratio of the units has a positive limit along a subsequence
  have hfin : ∀ {D : Distribution d → LSCMetric (Space d)}, IsLQGMetric ψ (setCharge K ψ) D → ∀ᵐ ω ∂P, crossT (D (h ω)) 1 2 < ∞ := fun {D} hD => by
    filter_upwards [Nzr.ae_shell_lt_top P h (by omega) hD hh one_pos] with ω h4
    refine lt_of_le_of_lt ?_ h4
    rw [shell, mul_one]
    exact iInf₂_mono fun x _ => iInf₂_mono fun y _ => AllChargeCovariance.Plane.le_intDist_self (D (h ω)).toExtMetric univ x y
  obtain ⟨l', M', hl', hbd⟩ : ∃ l' M' : ℝ, 0 < l' ∧ ∀ᶠ n in atTop, a (e n) / m (e n) ∈ Icc l' M' := by
    obtain ⟨ω, h1, h2, h3, h4⟩ := (E1.and (E2.and ((hfin hD).and (hfin hD')))).exists
    obtain ⟨l, u, hl, hu, h5⟩ := Ner.crs_bounds (fun n => inv_pos.2 (hm _)) h1 h3
    obtain ⟨l', u', hl', hu', h6⟩ := Ner.crs_bounds (fun n => inv_pos.2 (ha _)) h2 h4
    refine ⟨l / (2 * u'), 2 * u / l', by positivity, ?_⟩
    filter_upwards [h5, h6] with n h5 h6
    have hx : ∀ X : ℝ≥0∞, X ≤ 2 * X := fun X => by rw [two_mul]; exact le_self_add
    have h7 := Ner.ratio_le (hm (e n)) (ha (e n)) hu' h5.1 (hx _) h6.2
    have h8 := Ner.ratio_le (ha (e n)) (hm (e n)) hu h6.1 (hx _) h5.2
    have := hm (e n)
    constructor
    · rw [div_le_div_iff₀ (by positivity) this]; linarith
    · rw [div_le_div_iff₀ this hl']; linarith
  obtain ⟨c, hc, s₄, hs₄, hlim⟩ := isCompact_Icc.tendsto_subseq' hbd.frequently
  have hc0 : 0 < c := hl'.trans_le hc.1
  refine ⟨s₁ ∘ s₂ ∘ s₃ ∘ s₄, hs₁.comp (hs₂.comp (hs₃.comp hs₄)), ?_⟩
  filter_upwards [E1, E2, H3] with ω h1 h2 h3
  have h1' := epi_comp h1 hs₄
  have h2' := epi_comp h2 hs₄
  have hr : ∀ n, (m (e (s₄ n)))⁻¹ = a (e (s₄ n)) / m (e (s₄ n)) * (a (e (s₄ n)))⁻¹ := fun n => by have := (ha (e (s₄ n))).ne'; field_simp
  have hr' : ∀ n, (a (e (s₄ n)))⁻¹ = (a (e (s₄ n)) / m (e (s₄ n)))⁻¹ * (m (e (s₄ n)))⁻¹ := fun n => by have := (ha (e (s₄ n))).ne'; have := (hm (e (s₄ n))).ne'; field_simp
  have h4 : ∀ x y, (D (h ω)).toExtMetric (x, y) = ENNReal.ofReal c * (D₀ (h ω)).toExtMetric (x, y) := fun x y => by
    refine le_antisymm (limit_le h1' h2' (fun n => (div_pos (ha _) (hm _)).le) hr hc0 hlim (x, y)) ?_
    have h5 := limit_le h2' h1' (fun n => (inv_pos.2 (div_pos (ha _) (hm _))).le) hr' (inv_pos.2 hc0) (hlim.inv₀ hc0.ne') (x, y)
    refine (mul_le_mul_right h5 _).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul hc0.le, mul_inv_cancel₀ hc0.ne', ENNReal.ofReal_one, one_mul]; rfl
  have hcube : HigherDimLFPP.cube d = obox (0 : Space d) 2 := Set.ext fun z => forall_congr' fun i => by simp
  have h5 : pointPair (AllChargeCovariance.intDist (D (h ω)).toExtMetric) = ENNReal.ofReal c * Assembly.reference D₀ (h ω) := by
    rw [Nzr.intDist_of_eq hc0 h4]
    change _ * AllChargeCovariance.intDist (D₀ (h ω)).toExtMetric _ _ _ = _ * AllChargeCovariance.intDist (D₀ (h ω)).toExtMetric _ _ _
    rw [show HigherDimLFPP.cube p.d = obox (0 : Space d) 2 from hcube]
  rw [h5]
  have h6 := ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal hlim) (.inl (ENNReal.ofReal_pos.2 hc0).ne') (h3.comp hs₄.tendsto_atTop) (.inr ENNReal.ofReal_ne_top)
  refine h6.congr fun n => ?_
  have h7 : ENNReal.ofReal (internalPointDistance p.ξ.1 p.ρ (e (s₄ n)) (h ω)) = pointPair (weightedDistanceIn ψ (mollifiedField ϱ (e (s₄ n)) (h ω))) := by
    rw [← lfppDistanceIn_cube_eq, show HigherDimLFPP.cube p.d = obox (0 : Space d) 2 from hcube]; rfl
  change ENNReal.ofReal (a (e (s₄ n)) / m (e (s₄ n))) * (ENNReal.ofReal (a (e (s₄ n)))⁻¹ * ENNReal.ofReal (internalPointDistance p.ξ.1 p.ρ (e (s₄ n)) (h ω))) = _
  rw [h7, ← mul_assoc, ← ENNReal.ofReal_mul (div_pos (ha _) (hm _)).le, ← hr]
  rfl

end AlmostSureLFPP.Pdi
