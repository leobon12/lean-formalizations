import ConformalDimension.Main.Prop72ProofLocal

/-!
# Proof of Proposition 7.2, step 3: the expectation at one root (packet PC7; blueprint C §C.7.3.5)

`lintegral_rootG_le`: for a root `x ∈ B̄(0, k)` at which PC4b's identification of the rooted metric and the
identification of the environment metric (`ae_ae_envMetric_eq`) hold, the expectation of the `N`-th integrand of the
rooting identity at the rooted inputs is at most `η^{−p j₀} · E₀q(0) · e^{ξγB_*}T · (I + 1) · B`, where `B` bounds the
moments of Proposition 5.1 at level `N`, uniformly in `R₀ > 0` and `|f| ≤ 1`, and properness of the environment metric
holds `P₀`-a.s. The pointwise inequality is `rootG_rooted_le`; the integration uses the law `P₀` of `Env(W^x)` (PB5's
`map_envMap_wnTranslate`) and (7.1) (PB12's `lintegral_indicator_jInt_le`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ConformalDimension.Prop72Proof

open HigherDimLQGMetric GMCTilings.Normalizer ConformalDimension.Rooting ConformalDimension.Chaos
  ConformalDimension.Field
open HigherDimLFPP (Rd WN IsWhiteNoise)
open ConformalDimension.Graph (vWeight vWeight_le_one eta_le_vWeight vWeight_nonneg)
open ConformalDimension.Hull (rScale vWeightM standingSet)

variable {d : ℕ} [NeZero d]

/-- The bound of the `N`-th term at one root, as a function of the environment:
`Ψ(e) = Σ_{i ≤ I} (∏_{j=1}^N v_j^{(b)}(envMetric(e, f), 0; Λ b^i))^p` (Borel weights). -/
def envPsi (D : DistRd d → ContMetric d) (γ a ξ : ℝ) (f : C(Rd d, ℝ)) (α ζ η b p Λ : ℝ) (I N : ℕ)
    (e : Radial.envSpace d) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range (I + 1),
    ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 N, vWeightM α ζ η (Λ * b ^ i) b (j : ℤ) (envMetric D γ a ξ e f, 0)) ^ p)

theorem measurable_envPsi (hd0 : 0 < d) {D : DistRd d → ContMetric d} (hD : Measurable D) (γ a ξ : ℝ)
    (f : C(Rd d, ℝ)) (α ζ η b p Λ : ℝ) (I N : ℕ) : Measurable (envPsi D γ a ξ f α ζ η b p Λ I N) := by
  refine Finset.measurable_sum _ fun i _ => ?_
  have h1 := Hull.measurable_prodPow_vWeightM (d := d) hd0 α ζ η (Λ * b ^ i) b p (Finset.Icc 1 N)
  have h2 : Measurable fun e : Radial.envSpace d => (envMetric D γ a ξ e f, (0 : Rd d)) :=
    (measurable_envMetric hD γ a ξ f).prodMk measurable_const
  exact h1.comp h2

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {H : ℝ → Rd d → Ω → ℝ}
  {γ ξ Q a : ℝ} {D : DistRd d → ContMetric d}

/-- **The pointwise bound at a good `(ω, ϑ)`** (blueprint C §C.7.3.4–§C.7.3.5): the integrand at the rooted inputs is at
most `η^{−p j₀} 1{J₀(Env(W^x)) ≤ e^{ξγB_*}T} Ψ(Env(W^x))`. -/
theorem rootG_rooted_le (hd : 2 ≤ d) (hξ : 0 < ξ) {k N₀ T : ℕ} (hN₀ : 0 < N₀)
    (hN₀K : ∀ x ∈ Metric.closedBall (0 : Rd d) k, ∀ z : Rd d, ‖z‖ ≤ 3 / (N₀ : ℝ) →
      |γ * (LBMHigherDim.sphLog d (x + z) - LBMHigherDim.sphLog d x)| ≤ 1)
    {Δ : ℝ} (hΔ : ∀ x ∈ Metric.closedBall (0 : Rd d) k, |deltaR d γ x| ≤ Δ) (hT : 0 < T)
    {α ζ η b p : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hζ : 0 ≤ ζ) (hη : 0 < η) (hη1 : η ≤ 1) (hb : 1 < b)
    (hp : 0 < p) {j₀ : ℕ} (hj₀ : 64 * rScale α 1 ((j₀ : ℤ) - 1) < 1 / (T : ℝ))
    {I : ℕ} (hI : lamP ξ Δ T ≤ lamM d ξ γ Δ T * b ^ (I + 1)) (N : ℕ) (x : Rd d) (ω : Ω)
    (ϑ : UnitAddCircle)
    (hid : envMetric D γ a ξ (envMap P (wnTranslate W x) a (ω, ϑ)) (fTil hd γ x) =
      transl x (D (addFun (hbar P W ω + insF γ x) (gX hd γ a ξ P W x (fTil hd γ x) ω))))
    (hlw : (D (hbar P W ω + insF γ x)).IsLength ∧ ∀ (f : C(Rd d, ℝ)) (z w : Rd d),
      weylScale ξ f (D (hbar P W ω + insF γ x)) z w =
        ENNReal.ofReal ((D (addFun (hbar P W ω + insF γ x) f)).1 (z, w)))
    (hpr : ProperSpace (D (hbar P W ω + insF γ x)).Space)
    (hprop : ProperSpace (envMetric D γ a ξ (envMap P (wnTranslate W x) a (ω, ϑ)) (fTil hd γ x)).Space)
    (hloc : ((hbar P W ω + insF γ x, (bandC H ω + γ • cTYx x, coarseC P W ω + γ • cZx d x)), x) ∈
        locSet D ξ γ a Q T (1 / (N₀ : ℝ)) →
      (T : ℝ)⁻¹ ≤ Radial.jInt ξ (envMap P (wnTranslate W x) a (ω, ϑ)) 0 ∧
      Radial.jInt ξ (envMap P (wnTranslate W x) a (ω, ϑ)) 0 ≤ Real.exp (ξ * γ * bStar d) * T ∧
      |kappaX γ a P W x ω| ≤ T + |deltaR d γ x| ∧
      3 / (T : ℝ) ≤ sphDist (D (hbar P W ω + insF γ x)) x (1 / (N₀ : ℝ))) :
    rootG D ξ γ a Q T (1 / (N₀ : ℝ)) k α ζ η p N
        ((hbar P W ω + insF γ x, (bandC H ω + γ • cTYx x, coarseC P W ω + γ • cZx d x)), x) ≤
      ENNReal.ofReal ((η⁻¹ ^ j₀) ^ p) *
        {e : Radial.envSpace d | Radial.jInt ξ e 0 ≤ Real.exp (ξ * γ * bStar d) * T}.indicator
          (envPsi D γ a ξ (fTil hd γ x) α ζ η b p (lamM d ξ γ Δ T) I N)
          (envMap P (wnTranslate W x) a (ω, ϑ)) := by
  set R := hbar P W ω + insF γ x with hR
  set g := gX hd γ a ξ P W x (fTil hd γ x) ω with hg
  set J := Radial.jInt ξ (envMap P (wnTranslate W x) a (ω, ϑ)) 0 with hJ
  rw [hid] at hprop
  set D₁ := transl x (D (addFun R g)) with hD₁def
  by_cases hmem : ((R, (bandC H ω + γ • cTYx x, coarseC P W ω + γ • cZx d x)), x) ∈
      ({q : (DistRd d × (C(ℝ × Rd d, ℝ) × C(Rd d, ℝ))) × Rd d | q.2 ∈ Metric.closedBall (0 : Rd d) k} ∩
        locSet D ξ γ a Q T (1 / (N₀ : ℝ)))
  swap
  · rw [rootG, Set.indicator_of_notMem hmem]
    positivity
  rw [rootG, Set.indicator_of_mem hmem]
  obtain ⟨hxk, hlocm⟩ := hmem
  have hxk' : x ∈ Metric.closedBall (0 : Rd d) k := hxk
  obtain ⟨hJlo, hJhi, hκ, hesc0⟩ := hloc hlocm
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hN0 : (0 : ℝ) < N₀ := by exact_mod_cast hN₀
  have hJpos : 0 < J := lt_of_lt_of_le (inv_pos.2 hT0) hJlo
  have hd0 : 0 < d := by omega
  rw [Set.indicator_of_mem (show envMap P (wnTranslate W x) a (ω, ϑ) ∈
    {e : Radial.envSpace d | Radial.jInt ξ e 0 ≤ Real.exp (ξ * γ * bStar d) * T} from hJhi)]
  -- the rooted metric is standing
  have hRst : D R ∈ standingSet d := ⟨hlw.1, hpr⟩
  simp only
  rw [Hull.prod_vWeightM_eq hRst]
  -- the environment metric as a Weyl scaling of the rooted metric, centred at `x`
  have hD₁ : ∀ u v : Rd d, ENNReal.ofReal (D₁.1 (u, v)) = weylScale ξ g (D R) (u + x) (v + x) := by
    intro u v
    show ENNReal.ofReal ((transl x (D (addFun R g))).1 (u, v)) = _
    rw [transl_apply, hlw.2 g (u + x) (v + x)]
  have hLg : (D (addFun R g)).IsLength := isLength_of_eq_weylScale (D (addFun R g)) fun z w => (hlw.2 g z w).symm
  have hD₁L : D₁.IsLength := isLength_transl x hLg
  have hD₁st : D₁ ∈ standingSet d := ⟨hD₁L, hprop⟩
  -- the weight is constant near the root
  set c : ℝ := -(ξ * kappaX γ a P W x ω) - Real.log J with hc
  have hρ : (0 : ℝ) < 1 / (N₀ : ℝ) := by positivity
  have hgc : ∀ z : Rd d, ‖z‖ < 2 * (1 / (N₀ : ℝ)) → ξ * g (z + x) = c := by
    intro z hz
    have hz3 : ‖z‖ ≤ 3 / (N₀ : ℝ) := by
      have : 2 * (1 / (N₀ : ℝ)) ≤ 3 / N₀ := by rw [mul_one_div]; exact div_le_div_of_nonneg_right (by norm_num) hN0.le
      linarith
    have hb1 := hN₀K x hxk' z hz3
    rw [LBMHigherDim.sphLog_eq_neg_sphPot, LBMHigherDim.sphLog_eq_neg_sphPot,
      show -sphPot d (x + z) - -sphPot d x = sphPot d x - sphPot d (x + z) by ring] at hb1
    have hf := fTil_eq hd hb1
    rw [hg, gX_apply, add_sub_cancel_right, hf, jInt_envMap_eq] at *
    simp only [hc, hJ, kappaX, cX, LBMHigherDim.sphLog_eq_neg_sphPot]
    rw [add_comm z x]
    field_simp
    ring
  -- the escape bound in centred coordinates
  have hesc : ∀ w : Rd d, ‖w‖ = 1 / (N₀ : ℝ) → 3 / (T : ℝ) ≤ (D R).1 (x, w + x) := by
    intro w hw
    refine hesc0.trans (csInf_le ⟨0, ?_⟩ ⟨w + x, ?_, rfl⟩)
    · rintro _ ⟨y, _, rfl⟩
      exact (D R).nonneg _ _
    · rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_right]
      exact hw
  -- the scale window
  have hκ' : |kappaX γ a P W x ω| ≤ T + Δ := hκ.trans (by linarith [hΔ x hxk'])
  have hlogJ1 : Real.log J ≤ Real.log (Real.exp (ξ * γ * bStar d) * T) := Real.log_le_log hJpos hJhi
  have hlogJ2 : -Real.log T ≤ Real.log J := by
    have := Real.log_le_log (inv_pos.2 hT0) hJlo
    rwa [Real.log_inv] at this
  have hξκ1 : ξ * kappaX γ a P W x ω ≤ ξ * (T + Δ) :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans hκ') hξ.le
  have hξκ2 : -(ξ * kappaX γ a P W x ω) ≤ ξ * (T + Δ) := by
    have := mul_le_mul_of_nonneg_left ((neg_le_abs (kappaX γ a P W x ω)).trans hκ') hξ.le
    linarith
  have hlo : lamM d ξ γ Δ T ≤ Real.exp c := by
    unfold lamM
    exact Real.exp_le_exp.2 (by rw [hc]; linarith)
  have hhi : Real.exp c ≤ lamP ξ Δ T := by
    unfold lamP
    exact Real.exp_le_exp.2 (by rw [hc]; linarith)
  obtain ⟨i, hiI, hi1, hi2⟩ := exists_bin hb (lamM_pos d ξ γ Δ T) hlo hhi hI
  have hlam : 0 < lamM d ξ γ Δ T * b ^ i := mul_pos (lamM_pos d ξ γ Δ T) (pow_pos (by linarith) i)
  have hi2' : Real.exp c ≤ b * (lamM d ξ γ Δ T * b ^ i) := by
    rw [pow_succ] at hi2; linarith
  have hj₀' : 64 * rScale α 1 ((j₀ : ℤ) - 1) < 3 / (T : ℝ) / 3 := by
    rw [show (3 : ℝ) / T / 3 = 1 / T by ring]; exact hj₀
  have hcore := prod_vWeight_le_bin hd0 hlw.1 (D₁ := D₁) hD₁ hρ hgc hesc hα hα1 hζ hη hη1 hlam hi1 hi2' hj₀' N
  -- raise to the power `p` and sum over the bins
  have hprod0 : 0 ≤ ∏ j ∈ Finset.Icc 1 N, vWeight (D R) α ζ η 1 1 (j : ℤ) x :=
    Finset.prod_nonneg fun _ _ => vWeight_nonneg hη.le _ _
  have hprod1 : 0 ≤ ∏ j ∈ Finset.Icc 1 N, vWeight D₁ α ζ η (lamM d ξ γ Δ T * b ^ i) b (j : ℤ) 0 :=
    Finset.prod_nonneg fun _ _ => vWeight_nonneg hη.le _ _
  have hK0 : 0 ≤ η⁻¹ ^ j₀ := pow_nonneg (inv_nonneg.2 hη.le) _
  calc ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 N, vWeight (D R) α ζ η 1 1 (j : ℤ) x) ^ p)
      ≤ ENNReal.ofReal ((η⁻¹ ^ j₀ * ∏ j ∈ Finset.Icc 1 N,
          vWeight D₁ α ζ η (lamM d ξ γ Δ T * b ^ i) b (j : ℤ) 0) ^ p) :=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hprod0 hcore hp.le)
    _ = ENNReal.ofReal ((η⁻¹ ^ j₀) ^ p) * ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 N,
          vWeightM α ζ η (lamM d ξ γ Δ T * b ^ i) b (j : ℤ) (D₁, 0)) ^ p) := by
        rw [Real.mul_rpow hK0 hprod1, ENNReal.ofReal_mul (Real.rpow_nonneg hK0 _), Hull.prod_vWeightM_eq hD₁st]
    _ ≤ ENNReal.ofReal ((η⁻¹ ^ j₀) ^ p) *
          envPsi D γ a ξ (fTil hd γ x) α ζ η b p (lamM d ξ γ Δ T) I N (envMap P (wnTranslate W x) a (ω, ϑ)) := by
        refine mul_le_mul_right ?_ _
        unfold envPsi
        rw [hid]
        exact Finset.single_le_sum (f := fun i => ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 N,
          vWeightM α ζ η (lamM d ξ γ Δ T * b ^ i) b (j : ℤ) (D₁, 0)) ^ p)) (fun _ _ => zero_le)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hiI))

/-- **The `N`-th term at one root** (blueprint C §C.7.3.5): for a root `x` at which the identifications hold (hypotheses
`hxid`, `hxlw`, `hxpr`, Lebesgue-a.e. true), with `B` bounding the Proposition 5.1 moments at level `N` and properness of
the environment metric `P₀`-a.s.: `E[rootG(rooted inputs at x, x)] ≤ η^{−p j₀} E₀q(0) e^{ξγB_*}T (I + 1) B`. -/
theorem lintegral_rootG_le (hd : 2 ≤ d) (hγ : 0 < γ) (hξ : 0 < ξ) (ha : 0 < a) (hQ : Q = a + γ)
    (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) (hH : IsBandField P W H) {k N₀ T : ℕ} (hN₀ : 0 < N₀)
    (hN₀K : ∀ x ∈ Metric.closedBall (0 : Rd d) k, ∀ z : Rd d, ‖z‖ ≤ 3 / (N₀ : ℝ) →
      |γ * (LBMHigherDim.sphLog d (x + z) - LBMHigherDim.sphLog d x)| ≤ 1)
    {Δ : ℝ} (hΔ : ∀ x ∈ Metric.closedBall (0 : Rd d) k, |deltaR d γ x| ≤ Δ) (hT : 0 < T)
    {α ζ η b p : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hζ : 0 ≤ ζ) (hη : 0 < η) (hη1 : η ≤ 1) (hb : 1 < b)
    (hp : 0 < p) {j₀ : ℕ} (hj₀ : 64 * rScale α 1 ((j₀ : ℤ) - 1) < 1 / (T : ℝ))
    {I : ℕ} (hI : lamP ξ Δ T ≤ lamM d ξ γ Δ T * b ^ (I + 1)) (N : ℕ) {B : ℝ≥0∞}
    (hprop : ∀ f : C(Rd d, ℝ), (∀ z, |f z| ≤ 1) →
      ∀ᵐ e ∂(Radial.envLaw₀ d a (residualLaw d)), ProperSpace (envMetric D γ a ξ e f).Space)
    (hbound : ∀ R₀ : ℝ, 0 < R₀ → ∀ f : C(Rd d, ℝ), (∀ z, |f z| ≤ 1) →
      ∫⁻ e, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 N, vWeight (envMetric D γ a ξ e f) α ζ η R₀ b (j : ℤ) 0) ^ p)
        ∂(Radial.palmLaw d a ξ (residualLaw d)) ≤ B)
    {x : Rd d}
    (hxid : ∀ f : C(Rd d, ℝ), ∀ᵐ ω ∂P, ∀ ϑ : UnitAddCircle,
      envMetric D γ a ξ (envMap P (wnTranslate W x) a (ω, ϑ)) f =
        transl x (D (addFun (hbar P W ω + insF γ x) (gX hd γ a ξ P W x f ω))))
    (hxlw : ∀ᵐ ω ∂P, (D (hbar P W ω + insF γ x)).IsLength ∧ ∀ (f : C(Rd d, ℝ)) (z w : Rd d),
      weylScale ξ f (D (hbar P W ω + insF γ x)) z w =
        ENNReal.ofReal ((D (addFun (hbar P W ω + insF γ x) f)).1 (z, w)))
    (hxpr : ∀ᵐ ω ∂P, ProperSpace (D (hbar P W ω + insF γ x)).Space) :
    ∫⁻ ω, rootG D ξ γ a Q T (1 / (N₀ : ℝ)) k α ζ η p N
        ((hbar P W ω + insF γ x, (bandC H ω + γ • cTYx x, coarseC P W ω + γ • cZx d x)), x) ∂P ≤
      ENNReal.ofReal ((η⁻¹ ^ j₀) ^ p) *
        (ENNReal.ofReal (∫ e, Radial.qProc ξ e 0 ∂(Radial.envLaw₀ d a (residualLaw d))) *
          ENNReal.ofReal (Real.exp (ξ * γ * bStar d) * T) * (((I + 1 : ℕ) : ℝ≥0∞) * B)) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hd0 : 0 < d := by omega
  have hWx := isWhiteNoise_wnTranslate hW x
  have hEnv : Measurable (envMap P (wnTranslate W x) a) := measurable_envMap hWx a
  set T' : ℝ := Real.exp (ξ * γ * bStar d) * T with hT'
  set Ψ := envPsi D γ a ξ (fTil hd γ x) α ζ η b p (lamM d ξ γ Δ T) I N with hΨ
  have hΨm : Measurable Ψ := measurable_envPsi hd0 hD.measurable γ a ξ _ α ζ η b p _ I N
  have hJm : Measurable fun e : Radial.envSpace d => Radial.jInt ξ e 0 :=
    (Radial.measurable_jInt_uncurry (d := d) ξ).comp (measurable_const.prodMk measurable_id)
  set Φ := {e : Radial.envSpace d | Radial.jInt ξ e 0 ≤ T'}.indicator Ψ with hΦ
  have hΦm : Measurable Φ := hΨm.indicator (measurableSet_le hJm measurable_const)
  -- the integrand at the rooted inputs is measurable in `ω`
  have hin : Measurable fun ω : Ω =>
      ((hbar P W ω + insF γ x, (bandC H ω + γ • cTYx x, coarseC P W ω + γ • cZx d x)), x) := by
    have h1 : Measurable fun ω : Ω => hbar P W ω + insF γ x :=
      measurable_add_insF hd γ (isNormalizedLGF_hbar hd hW).1.measurable measurable_const
    have h2 : Measurable fun ω : Ω => bandC H ω + γ • cTYx x :=
      (continuous_id.add_const (γ • cTYx x)).measurable.comp (measurable_bandC hH)
    have h3 : Measurable fun ω : Ω => coarseC P W ω + γ • cZx d x :=
      (continuous_id.add_const (γ • cZx d x)).measurable.comp (measurable_coarseC hW)
    exact (h1.prodMk (h2.prodMk h3)).prodMk measurable_const
  have hGr := (measurable_rootG hd hD.measurable ξ γ a Q T (1 / (N₀ : ℝ)) k α ζ η p N).comp hin
  -- the pointwise bound, almost surely on `Ω × 𝕋`
  have hω : ∀ᵐ ω ∂P, ∀ ϑ : UnitAddCircle,
      (envMetric D γ a ξ (envMap P (wnTranslate W x) a (ω, ϑ)) (fTil hd γ x) =
        transl x (D (addFun (hbar P W ω + insF γ x) (gX hd γ a ξ P W x (fTil hd γ x) ω)))) ∧
      ((D (hbar P W ω + insF γ x)).IsLength ∧ ∀ (f : C(Rd d, ℝ)) (z w : Rd d),
        weylScale ξ f (D (hbar P W ω + insF γ x)) z w =
          ENNReal.ofReal ((D (addFun (hbar P W ω + insF γ x) f)).1 (z, w))) ∧
      ProperSpace (D (hbar P W ω + insF γ x)).Space ∧
      (((hbar P W ω + insF γ x, (bandC H ω + γ • cTYx x, coarseC P W ω + γ • cZx d x)), x) ∈
          locSet D ξ γ a Q T (1 / (N₀ : ℝ)) →
        (T : ℝ)⁻¹ ≤ Radial.jInt ξ (envMap P (wnTranslate W x) a (ω, ϑ)) 0 ∧
        Radial.jInt ξ (envMap P (wnTranslate W x) a (ω, ϑ)) 0 ≤ Real.exp (ξ * γ * bStar d) * T ∧
        |kappaX γ a P W x ω| ≤ T + |deltaR d γ x| ∧
        3 / (T : ℝ) ≤ sphDist (D (hbar P W ω + insF γ x)) x (1 / (N₀ : ℝ))) := by
    filter_upwards [hxid (fTil hd γ x), hxlw, hxpr,
      rooted_locSet_bounds hd hW hH D hξ.le hγ.le hQ T (1 / (N₀ : ℝ)) x] with ω h1 h2 h3 h4 ϑ
    exact ⟨h1 ϑ, h2, h3, h4 ϑ⟩
  have hprop' : ∀ᵐ q ∂(P.prod Radial.circleLaw),
      ProperSpace (envMetric D γ a ξ (envMap P (wnTranslate W x) a q) (fTil hd γ x)).Space := by
    have h := hprop (fTil hd γ x) (abs_fTil_le hd γ x)
    rw [← map_envMap_wnTranslate hW x a] at h
    have hS : MeasurableSet {e : Radial.envSpace d | ProperSpace (envMetric D γ a ξ e (fTil hd γ x)).Space} :=
      Hull.measurableSet_properSet.preimage (measurable_envMetric hD.measurable γ a ξ (fTil hd γ x))
    exact (ae_map_iff hEnv.aemeasurable hS).1 h
  have hae : ∀ᵐ q ∂(P.prod Radial.circleLaw),
      rootG D ξ γ a Q T (1 / (N₀ : ℝ)) k α ζ η p N
          ((hbar P W q.1 + insF γ x, (bandC H q.1 + γ • cTYx x, coarseC P W q.1 + γ • cZx d x)), x) ≤
        ENNReal.ofReal ((η⁻¹ ^ j₀) ^ p) * Φ (envMap P (wnTranslate W x) a q) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hω, hprop'] with q hq hq5
    obtain ⟨ω, ϑ⟩ := q
    obtain ⟨h1, h2, h3, h4⟩ := hq ϑ
    exact rootG_rooted_le hd hξ hN₀ hN₀K hΔ hT hα hα1 hζ hη hη1 hb hp hj₀ hI N x ω ϑ h1 h2 h3 hq5 h4
  -- integrate
  have hsum : ∫⁻ e, Ψ e ∂(Radial.palmLaw d a ξ (residualLaw d)) ≤ ((I + 1 : ℕ) : ℝ≥0∞) * B := by
    rw [hΨ]
    unfold envPsi
    rw [lintegral_finsetSum]
    swap
    · intro i _
      exact (Hull.measurable_prodPow_vWeightM (d := d) hd0 α ζ η _ b p _).comp
        ((measurable_envMetric hD.measurable γ a ξ (fTil hd γ x)).prodMk measurable_const)
    calc ∑ i ∈ Finset.range (I + 1), ∫⁻ e, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 N,
          vWeightM α ζ η (lamM d ξ γ Δ T * b ^ i) b (j : ℤ) (envMetric D γ a ξ e (fTil hd γ x), 0)) ^ p)
          ∂(Radial.palmLaw d a ξ (residualLaw d))
        ≤ ∑ _i ∈ Finset.range (I + 1), B := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (lintegral_mono fun e => ofReal_prodPow_vWeightM_le hη.le hp.le _ _ _).trans ?_
          exact hbound _ (mul_pos (lamM_pos d ξ γ Δ T) (pow_pos (by linarith) i)) _ (abs_fTil_le hd γ x)
      _ = ((I + 1 : ℕ) : ℝ≥0∞) * B := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hqP : IsProbabilityMeasure (residualLaw d) := inferInstance
  calc ∫⁻ ω, rootG D ξ γ a Q T (1 / (N₀ : ℝ)) k α ζ η p N
        ((hbar P W ω + insF γ x, (bandC H ω + γ • cTYx x, coarseC P W ω + γ • cZx d x)), x) ∂P
      = ∫⁻ q, rootG D ξ γ a Q T (1 / (N₀ : ℝ)) k α ζ η p N
          ((hbar P W q.1 + insF γ x, (bandC H q.1 + γ • cTYx x, coarseC P W q.1 + γ • cZx d x)), x)
          ∂(P.prod Radial.circleLaw) := by
        have h := lintegral_map hGr (measurable_fst (α := Ω) (β := UnitAddCircle)) (μ := P.prod Radial.circleLaw)
        rw [Measure.map_fst_prod, measure_univ, one_smul] at h
        exact h
    _ ≤ ∫⁻ q, ENNReal.ofReal ((η⁻¹ ^ j₀) ^ p) * Φ (envMap P (wnTranslate W x) a q) ∂(P.prod Radial.circleLaw) :=
        lintegral_mono_ae hae
    _ = ENNReal.ofReal ((η⁻¹ ^ j₀) ^ p) * ∫⁻ e, Φ e ∂(Radial.envLaw₀ d a (residualLaw d)) := by
        rw [lintegral_const_mul (f := fun q => Φ (envMap P (wnTranslate W x) a q)) _ (hΦm.comp hEnv),
          ← map_envMap_wnTranslate hW x a, lintegral_map hΦm hEnv]
    _ ≤ ENNReal.ofReal ((η⁻¹ ^ j₀) ^ p) *
          (ENNReal.ofReal (∫ e, Radial.qProc ξ e 0 ∂(Radial.envLaw₀ d a (residualLaw d))) * ENNReal.ofReal T' *
            ∫⁻ e, Ψ e ∂(Radial.palmLaw d a ξ (residualLaw d))) :=
        mul_le_mul_right (Radial.lintegral_indicator_jInt_le hξ ha T' hΨm) _
    _ ≤ ENNReal.ofReal ((η⁻¹ ^ j₀) ^ p) *
          (ENNReal.ofReal (∫ e, Radial.qProc ξ e 0 ∂(Radial.envLaw₀ d a (residualLaw d))) * ENNReal.ofReal T' *
            (((I + 1 : ℕ) : ℝ≥0∞) * B)) :=
        mul_le_mul_right (mul_le_mul_right hsum _) _

end ConformalDimension.Prop72Proof
