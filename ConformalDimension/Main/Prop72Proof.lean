import ConformalDimension.Main.Prop72ProofRoot
import ConformalDimension.Main.Prop72
import ConformalDimension.ConfDimAPI.Parameters
import LBMHigherDim.GMC.Path.Annealed

/-!
# Proposition 7.2 from Proposition 5.1 (packet PC7, item 2; blueprint C §C.7.3.5 with ruling C14)

**`prop72_of_prop51`**: for `d ≥ 2`, `0 < γ < √(2d)`, `ξ > 0` and a strong metric `D` at `(ξ, d/γ + γ/2)`,
`(∀ p > d, Prop51Input d γ ξ D p) → Prop72Statement d γ ξ D`.

Proof (blueprint C §C.7.3.5). Fix `p > d`; Proposition 5.1 gives `ζ`, and for `α₀ := alphaA ζ` (part A's constraint) it
gives `α ≤ α₀`, `η < α`, `q > γ/ξ`, `C`, `b > 1`; then `ParamsA α ζ η` (`ParamsA.of_le_alphaA`). Fix `q₀ ∈ (γ/ξ, q)`.
* On a white-noise space with band field `H` (`ae_tsum_ne_top_wn`), for each ball `K = B̄(0, k)` and each localization
  level `T ≥ 1`: by the rooting identity with the coarse field (PC7a's `lintegral_canonGMC_rooted_coarse`), the `N`-th term
  `E ∫_K 1_{A_T}(∏_{j ≤ N} v_j)^p dµ` equals `∫_K w_γ(x) E[rooted integrand at x] dx ≤ (∫_K w_γ) K_T α^{qN}`
  (`lintegral_rootG_le` at the Lebesgue-a.e. good roots: PC4b's identification and `ae_ae_envMetric_eq`), so
  `E Σ_N α^{−q₀N}(…) ≤ C' Σ_N α^{(q−q₀)N} < ∞`; hence, a.s., for every `T` the localized series is finite; PC7a's
  unrooted localization (`ae_exists_locSet`) gives a `T` with `x ∈ A_T(x)` on all of `K`.
* The event is a measurable function of `h̄` (`measurable_tsumBall`), so it transfers to every normalized LGF by law
  uniqueness (`normLGFLaw`), and `D(h̄)` is a.s. proper and length, where the Borel weights `vWeightM` are the weights.
* `prop72Statement_of_closedBall` (ASM-pre) assembles the balls.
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
open LBMHigherDim (canonGMC gmcWeight)
open ConformalDimension.Graph (ParamsA vWeight vWeight_le_one eta_le_vWeight vWeight_nonneg)
open ConformalDimension.Hull (rScale vWeightM standingSet)

variable {d : ℕ}

/-! ### Elementary facts -/

/-- `α^{−q₀N} · C α^{qN} ≤ max C 0 · (α^{q−q₀})^N` (`α > 0`). -/
theorem ofReal_rpow_mul_le {α q q₀ C : ℝ} (hα : 0 < α) (N : ℕ) :
    ENNReal.ofReal (α ^ (-(q₀ * (N : ℝ)))) * ENNReal.ofReal (C * α ^ (q * (N : ℝ))) ≤
      ENNReal.ofReal (max C 0) * ENNReal.ofReal (α ^ (q - q₀)) ^ N := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hα.le _), ← ENNReal.ofReal_pow (Real.rpow_nonneg hα.le _),
    ← ENNReal.ofReal_mul (le_max_right _ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : α ^ (-(q₀ * (N : ℝ))) * (C * α ^ (q * (N : ℝ))) = C * (α ^ (q - q₀)) ^ N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hα.le, mul_left_comm, ← Real.rpow_add hα]
    congr 2
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (Real.rpow_nonneg hα.le _) _)

/-- `Σ_n r^{n+1} < ∞` for `r < 1`. -/
theorem tsum_pow_succ_lt_top {r : ℝ≥0∞} (hr : r < 1) : ∑' n : ℕ, r ^ (n + 1) < ∞ := by
  simp_rw [pow_succ]
  rw [ENNReal.tsum_mul_right]
  exact ENNReal.mul_lt_top (tsum_geometric_lt_top.2 hr) (hr.trans ENNReal.one_lt_top)

/-- The scale `j₀` with `64 α^{j₀−1} < 1/T` (`0 < α < 1`). -/
theorem exists_j0 {α : ℝ} (hα1 : α < 1) {T : ℕ} (hT : 0 < T) :
    ∃ j₀ : ℕ, 64 * rScale α 1 ((j₀ : ℤ) - 1) < 1 / (T : ℝ) := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (64 * T) by positivity) hα1
  refine ⟨n + 1, ?_⟩
  have e : rScale α 1 (((n + 1 : ℕ) : ℤ) - 1) = α ^ n := by
    simp only [rScale, one_mul]
    rw [show (((((n + 1 : ℕ) : ℤ) - 1 : ℤ)) : ℝ) = (n : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [e]
  rw [lt_div_iff₀ (by positivity)] at hn
  rw [lt_div_iff₀ hT0]
  linarith

/-- The number `I` of bins covering `[Λ₋, Λ₊]` (`b > 1`). -/
theorem exists_numBins (d : ℕ) {ξ γ Δ b : ℝ} (hb : 1 < b) (T : ℕ) :
    ∃ I : ℕ, lamP ξ Δ T ≤ lamM d ξ γ Δ T * b ^ (I + 1) := by
  obtain ⟨I, hI⟩ := pow_unbounded_of_one_lt (lamP ξ Δ T / lamM d ξ γ Δ T) hb
  refine ⟨I, ?_⟩
  rw [div_lt_iff₀ (lamM_pos d ξ γ Δ T)] at hI
  have hb0 : 0 ≤ b ^ I := pow_nonneg (by linarith) I
  have : b ^ I ≤ b ^ (I + 1) := pow_le_pow_right₀ hb.le (Nat.le_succ I)
  nlinarith [lamM_pos d ξ γ Δ T]

/-! ### The white-noise space -/

section WN

variable [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {H : ℝ → Rd d → Ω → ℝ}
  {γ ξ : ℝ} {D : DistRd d → ContMetric d}

/-- The ball series with the Borel weights, as a function of the field `g` (measurable, `measurable_tsumBall`). -/
def tsumBall (D : DistRd d → ContMetric d) (γ : ℝ) (k : ℕ) (α ζ η p q₀ : ℝ) (g : DistRd d) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal (α ^ (-(q₀ * ((n + 1 : ℕ) : ℝ)))) *
    ∫⁻ x in Metric.closedBall (0 : Rd d) k,
      ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 (n + 1), vWeightM α ζ η 1 1 (j : ℤ) (D g, x)) ^ p) ∂(canonGMC γ g)

omit [NeZero d] in
theorem measurable_tsumBall (hd : 2 ≤ d) (hD : Measurable D) (γ : ℝ) (k : ℕ) (α ζ η p q₀ : ℝ) :
    Measurable (tsumBall D γ k α ζ η p q₀) := by
  refine Measurable.tsum fun n => measurable_const.mul ?_
  have hF : Measurable fun q : DistRd d × Rd d => (Metric.closedBall (0 : Rd d) k).indicator
      (fun x => ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 (n + 1), vWeightM α ζ η 1 1 (j : ℤ) (D q.1, x)) ^ p)) q.2 := by
    have h1 := Hull.measurable_prodPow_vWeightM (d := d) (by omega) α ζ η 1 1 p (Finset.Icc 1 (n + 1))
    have h2 : Measurable fun q : DistRd d × Rd d => (D q.1, q.2) := (hD.comp measurable_fst).prodMk measurable_snd
    exact (h1.comp h2).indicator (Metric.isClosed_closedBall.measurableSet.preimage measurable_snd)
  have h := LBMHigherDim.measurable_lintegral_canonGMC_comp hd γ measurable_id hF
  convert h using 1
  funext g
  simp only [id]
  rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet]

/-- **Proposition 7.2 on the white-noise space**, for one ball `B̄(0, k)`, with the Borel weights. -/
theorem ae_tsumBall_ne_top (hd : 2 ≤ d) (hγ : 0 < γ) (hγd : γ < Real.sqrt (2 * d)) (hξ : 0 < ξ)
    (hD : IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D) (hW : IsWhiteNoise P W) (hH : IsBandField P W H)
    {α ζ η b p q C q₀ : ℝ} (hP : ParamsA α ζ η) (hb : 1 < b) (hp : 0 < p) (hq₀q : q₀ < q)
    (hprop : ∀ f : C(Rd d, ℝ), (∀ z, |f z| ≤ 1) →
      ∀ᵐ e ∂(Radial.envLaw₀ d ((d : ℝ) / γ - γ / 2) (residualLaw d)),
        ProperSpace (envMetric D γ ((d : ℝ) / γ - γ / 2) ξ e f).Space)
    (hbound : ∀ N : ℕ, 1 ≤ N → ∀ R₀ : ℝ, 0 < R₀ → ∀ f : C(Rd d, ℝ), (∀ z, |f z| ≤ 1) →
      ∫⁻ e, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 N,
          vWeight (envMetric D γ ((d : ℝ) / γ - γ / 2) ξ e f) α ζ η R₀ b (j : ℤ) 0) ^ p)
        ∂(Radial.palmLaw d ((d : ℝ) / γ - γ / 2) ξ (residualLaw d)) ≤ ENNReal.ofReal (C * α ^ (q * N)))
    (k : ℕ) : ∀ᵐ ω ∂P, tsumBall D γ k α ζ η p q₀ (hbar P W ω) ≠ ∞ := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  set Q : ℝ := (d : ℝ) / γ + γ / 2 with hQdef
  set a : ℝ := (d : ℝ) / γ - γ / 2 with hadef
  have hQa : Q = a + γ := by rw [hQdef, hadef]; ring
  have hd0 : 0 < d := by omega
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd0
  have hγ2 : γ ^ 2 < 2 * d := by
    have h2 : (0 : ℝ) ≤ 2 * d := by positivity
    have := (Real.lt_sqrt hγ.le).1 hγd
    linarith
  have ha : 0 < a := by
    rw [hadef, sub_pos, lt_div_iff₀ hγ]
    nlinarith
  have hQ : Real.sqrt (2 * d) < Q := sqrt_lt_div_add_half (Nat.cast_nonneg d) hγ hγd
  have hh := isNormalizedLGF_hbar hd hW
  have hα := hP.alpha_pos
  have hα1 := hP.alpha_lt_one
  have hη := hP.eta_pos
  have hη1 := hP.eta_lt_one
  have hζ := hP.zeta_pos
  -- the ball and its deterministic scales
  obtain ⟨N₀, hN₀, hN₀K⟩ := exists_N0 hd γ (isCompact_closedBall (0 : Rd d) k)
  obtain ⟨Δ, hΔ⟩ := (isCompact_closedBall (0 : Rd d) k).exists_bound_of_continuousOn
    (continuous_deltaR (d := d) γ).continuousOn
  have hΔ' : ∀ x ∈ Metric.closedBall (0 : Rd d) k, |deltaR d γ x| ≤ Δ := fun x hx => by
    simpa only [Real.norm_eq_abs] using hΔ x hx
  set ρ : ℝ := 1 / (N₀ : ℝ) with hρdef
  have hρ : 0 < ρ := by positivity
  set Wk : ℝ≥0∞ := ∫⁻ x in Metric.closedBall (0 : Rd d) k, ENNReal.ofReal (gmcWeight d γ x) with hWk
  have hWk : Wk ≠ ∞ := (LBMHigherDim.setLIntegral_ofReal_lt_top (LBMHigherDim.continuous_gmcWeight hd γ)
    Metric.isBounded_closedBall).ne
  -- the good roots (Lebesgue-a.e.)
  have hgood : ∀ᵐ x ∂(volume : Measure (Rd d)),
      (∀ f : C(Rd d, ℝ), ∀ᵐ ω ∂P, ∀ ϑ : UnitAddCircle,
        envMetric D γ a ξ (envMap P (wnTranslate W x) a (ω, ϑ)) f =
          transl x (D (addFun (hbar P W ω + insF γ x) (gX hd γ a ξ P W x f ω)))) ∧
      (∀ᵐ ω ∂P, (D (hbar P W ω + insF γ x)).IsLength ∧ ∀ (f : C(Rd d, ℝ)) (z w : Rd d),
        weylScale ξ f (D (hbar P W ω + insF γ x)) z w =
          ENNReal.ofReal ((D (addFun (hbar P W ω + insF γ x) f)).1 (z, w))) ∧
      (∀ᵐ ω ∂P, ProperSpace (D (hbar P W ω + insF γ x)).Space) := by
    filter_upwards [ae_ae_envMetric_eq hd hγ hγ2 hξ hD hW a, ae_ae_rooted_length_weyl hd hγ hγ2 hD hh,
      ae_ae_rooted_proper_geodesic hd hγ hγ2 hξ hQ hD hh] with x h1 h2 h3
    exact ⟨h1, h2, by filter_upwards [h3] with ω h using h.1⟩
  -- the measurability of the terms
  have hin : Measurable fun ω : Ω => (hbar P W ω, (bandC H ω, coarseC P W ω)) :=
    hh.1.measurable.prodMk ((measurable_bandC hH).prodMk (measurable_coarseC hW))
  have hterm : ∀ (T : ℕ) (N : ℕ), Measurable fun ω : Ω =>
      ∫⁻ x, rootG D ξ γ a Q T ρ k α ζ η p N ((hbar P W ω, (bandC H ω, coarseC P W ω)), x)
        ∂(canonGMC γ (hbar P W ω)) := fun T N =>
    LBMHigherDim.measurable_lintegral_canonGMC_comp hd γ hh.1.measurable
      ((measurable_rootG hd hD.measurable ξ γ a Q T ρ k α ζ η p N).comp (hin.prodMap measurable_id))
  -- for each localization level `T`, the localized series has finite expectation
  have hT : ∀ T : ℕ, 0 < T → ∀ᵐ ω ∂P, ∑' n : ℕ, ENNReal.ofReal (α ^ (-(q₀ * ((n + 1 : ℕ) : ℝ)))) *
      ∫⁻ x, rootG D ξ γ a Q T ρ k α ζ η p (n + 1) ((hbar P W ω, (bandC H ω, coarseC P W ω)), x)
        ∂(canonGMC γ (hbar P W ω)) < ∞ := by
    intro T hT0
    obtain ⟨j₀, hj₀⟩ := exists_j0 hα1 hT0
    obtain ⟨I, hI⟩ := exists_numBins d (ξ := ξ) (γ := γ) (Δ := Δ) hb T
    set K₀ : ℝ≥0∞ := ENNReal.ofReal ((η⁻¹ ^ j₀) ^ p) *
      (ENNReal.ofReal (∫ e, Radial.qProc ξ e 0 ∂(Radial.envLaw₀ d a (residualLaw d))) *
        ENNReal.ofReal (Real.exp (ξ * γ * bStar d) * T) * ((I + 1 : ℕ) : ℝ≥0∞)) with hK₀
    have hK₀ne : K₀ ≠ ∞ := by
      rw [hK₀]
      refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
        ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (ENNReal.natCast_ne_top _))
    -- the `N`-th expectation (rooting identity + the bound at each root)
    have hN : ∀ N : ℕ, 1 ≤ N → ∫⁻ ω, ∫⁻ x, rootG D ξ γ a Q T ρ k α ζ η p N
        ((hbar P W ω, (bandC H ω, coarseC P W ω)), x) ∂(canonGMC γ (hbar P W ω)) ∂P ≤
        Wk * (K₀ * ENNReal.ofReal (C * α ^ (q * N))) := by
      intro N hN1
      rw [lintegral_canonGMC_rooted_coarse hd hγ hγ2 hW hH (measurable_rootG hd hD.measurable ξ γ a Q T ρ k α ζ η p N)]
      have hle : ∀ᵐ x ∂(volume : Measure (Rd d)), ENNReal.ofReal (gmcWeight d γ x) *
          ∫⁻ ω, rootG D ξ γ a Q T ρ k α ζ η p N
            ((hbar P W ω + insF γ x, (bandC H ω + γ • cTYx x, coarseC P W ω + γ • cZx d x)), x) ∂P ≤
          (Metric.closedBall (0 : Rd d) k).indicator
            (fun x => ENNReal.ofReal (gmcWeight d γ x) * (K₀ * ENNReal.ofReal (C * α ^ (q * N)))) x := by
        filter_upwards [hgood] with x hx
        by_cases hxk : x ∈ Metric.closedBall (0 : Rd d) k
        · rw [Set.indicator_of_mem hxk]
          refine mul_le_mul_right ?_ _
          have h := lintegral_rootG_le hd hγ hξ ha hQa hD hW hH hN₀ hN₀K hΔ' hT0 hα hα1.le hζ.le hη hη1.le hb hp
            hj₀ hI N hprop (fun R₀ hR₀ f hf => hbound N hN1 R₀ hR₀ f hf) hx.1 hx.2.1 hx.2.2
          refine h.trans_eq ?_
          rw [hK₀]
          ring
        · rw [Set.indicator_of_notMem hxk]
          have h0 : ∀ ω, rootG D ξ γ a Q T ρ k α ζ η p N
              ((hbar P W ω + insF γ x, (bandC H ω + γ • cTYx x, coarseC P W ω + γ • cZx d x)), x) = 0 :=
            fun ω => Set.indicator_of_notMem (fun h => hxk h.1) _
          simp only [h0, lintegral_zero, mul_zero, le_refl]
      refine (lintegral_mono_ae hle).trans_eq ?_
      rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet,
        lintegral_mul_const _ (LBMHigherDim.continuous_gmcWeight hd γ).measurable.ennreal_ofReal]
    -- the sum over `N`
    have hsum : ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (α ^ (-(q₀ * ((n + 1 : ℕ) : ℝ)))) *
        ∫⁻ x, rootG D ξ γ a Q T ρ k α ζ η p (n + 1) ((hbar P W ω, (bandC H ω, coarseC P W ω)), x)
          ∂(canonGMC γ (hbar P W ω)) ∂P ≠ ∞ := by
      rw [lintegral_tsum fun n => ((hterm T (n + 1)).const_mul _).aemeasurable]
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (g := fun n : ℕ =>
        Wk * K₀ * ENNReal.ofReal (max C 0) * ENNReal.ofReal (α ^ (q - q₀)) ^ (n + 1)) fun n => ?_)
      · rw [ENNReal.tsum_mul_left]
        exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hWk hK₀ne) ENNReal.ofReal_ne_top)
          (tsum_pow_succ_lt_top (ENNReal.ofReal_lt_one.2
            (Real.rpow_lt_one hα.le hα1 (by linarith)))).ne
      · rw [lintegral_const_mul _ (hterm T (n + 1))]
        refine (mul_le_mul_right (hN (n + 1) (Nat.le_add_left 1 n)) _).trans ?_
        calc ENNReal.ofReal (α ^ (-(q₀ * ((n + 1 : ℕ) : ℝ)))) *
              (Wk * (K₀ * ENNReal.ofReal (C * α ^ (q * ((n + 1 : ℕ) : ℝ)))))
            = Wk * K₀ * (ENNReal.ofReal (α ^ (-(q₀ * ((n + 1 : ℕ) : ℝ)))) *
                ENNReal.ofReal (C * α ^ (q * ((n + 1 : ℕ) : ℝ)))) := by ring
          _ ≤ Wk * K₀ * (ENNReal.ofReal (max C 0) * ENNReal.ofReal (α ^ (q - q₀)) ^ (n + 1)) :=
              mul_le_mul_right (ofReal_rpow_mul_le hα (n + 1)) _
          _ = Wk * K₀ * ENNReal.ofReal (max C 0) * ENNReal.ofReal (α ^ (q - q₀)) ^ (n + 1) := by ring
    have hmeas : Measurable fun ω : Ω => ∑' n : ℕ, ENNReal.ofReal (α ^ (-(q₀ * ((n + 1 : ℕ) : ℝ)))) *
        ∫⁻ x, rootG D ξ γ a Q T ρ k α ζ η p (n + 1) ((hbar P W ω, (bandC H ω, coarseC P W ω)), x)
          ∂(canonGMC γ (hbar P W ω)) :=
      Measurable.tsum fun n => (hterm T (n + 1)).const_mul _
    exact ae_lt_top hmeas hsum
  -- all levels at once, and the unrooted localization
  have hall : ∀ᵐ ω ∂P, ∀ T : ℕ, 0 < T → ∑' n : ℕ, ENNReal.ofReal (α ^ (-(q₀ * ((n + 1 : ℕ) : ℝ)))) *
      ∫⁻ x, rootG D ξ γ a Q T ρ k α ζ η p (n + 1) ((hbar P W ω, (bandC H ω, coarseC P W ω)), x)
        ∂(canonGMC γ (hbar P W ω)) < ∞ := by
    rw [ae_all_iff]
    intro T
    by_cases hT0 : 0 < T
    · filter_upwards [hT T hT0] with ω h _ using h
    · exact ae_of_all _ fun ω h => absurd h hT0
  filter_upwards [hall, ae_exists_locSet hd hW hH D γ a hξ hQ] with ω h1 h2
  obtain ⟨T, hT0, hTK⟩ := h2 (Metric.closedBall (0 : Rd d) k) (isCompact_closedBall _ _) ρ hρ
  have heq : ∀ n : ℕ, ∫⁻ x in Metric.closedBall (0 : Rd d) k,
      ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 (n + 1), vWeightM α ζ η 1 1 (j : ℤ) (D (hbar P W ω), x)) ^ p)
        ∂(canonGMC γ (hbar P W ω)) =
      ∫⁻ x, rootG D ξ γ a Q T ρ k α ζ η p (n + 1) ((hbar P W ω, (bandC H ω, coarseC P W ω)), x)
        ∂(canonGMC γ (hbar P W ω)) := by
    intro n
    rw [← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Metric.closedBall (0 : Rd d) k
    · rw [Set.indicator_of_mem hx, rootG, Set.indicator_of_mem (Set.mem_inter (by exact hx) (hTK x hx))]
    · rw [Set.indicator_of_notMem hx, rootG, Set.indicator_of_notMem (fun h => hx h.1)]
  unfold tsumBall
  simp_rw [heq]
  exact (h1 T hT0).ne

end WN

/-! ### Transfer to every whole-space LGF -/

/-- The normalized field `h̄ = h − h₁(0)` of a whole-space LGF is a normalized LGF (`d ≥ 2`). -/
theorem isNormalizedLGF_normalize (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P) :
    IsNormalizedLGF (fun ω => addConst (h ω) (-sphereAvg (h ω) 1 0)) P := by
  refine ⟨hh.addConst (hh.measurable.sphereAvg 1 0).neg, ?_⟩
  filter_upwards [hh.ae_sphereAvg_addConst hd] with ω hω
  rw [hω 1 one_pos 0, add_neg_cancel]

/-- **Proposition 7.2 for the law of the normalized LGF**, one ball (law uniqueness: `normLGFLaw d` is the law of `h̄` on
the standard white-noise space). -/
theorem ae_tsumBall_ne_top_normLGF [NeZero d] (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ < Real.sqrt (2 * d))
    (hξ : 0 < ξ) {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D)
    {α ζ η b p q C q₀ : ℝ} (hP : ParamsA α ζ η) (hb : 1 < b) (hp : 0 < p) (hq₀q : q₀ < q)
    (hprop : ∀ f : C(Rd d, ℝ), (∀ z, |f z| ≤ 1) →
      ∀ᵐ e ∂(Radial.envLaw₀ d ((d : ℝ) / γ - γ / 2) (residualLaw d)),
        ProperSpace (envMetric D γ ((d : ℝ) / γ - γ / 2) ξ e f).Space)
    (hbound : ∀ N : ℕ, 1 ≤ N → ∀ R₀ : ℝ, 0 < R₀ → ∀ f : C(Rd d, ℝ), (∀ z, |f z| ≤ 1) →
      ∫⁻ e, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 N,
          vWeight (envMetric D γ ((d : ℝ) / γ - γ / 2) ξ e f) α ζ η R₀ b (j : ℤ) 0) ^ p)
        ∂(Radial.palmLaw d ((d : ℝ) / γ - γ / 2) ξ (residualLaw d)) ≤ ENNReal.ofReal (C * α ^ (q * N)))
    (k : ℕ) : ∀ᵐ g ∂(normLGFLaw d), tsumBall D γ k α ζ η p q₀ g ≠ ∞ := by
  have hW := isWhiteNoise_stdWN (d := d)
  have : IsProbabilityMeasure LQGDimension.ExistAsm.stdP := hW.isProbabilityMeasure
  have hh := isNormalizedLGF_hbar hd hW
  have h := ae_tsumBall_ne_top hd hγ hγd hξ hD hW (isBandField_bandField hW) hP hb hp hq₀q hprop hbound k
  rw [← hh.map_eq_normLGFLaw hd]
  have hS : MeasurableSet {g : DistRd d | tsumBall D γ k α ζ η p q₀ g ≠ ∞} :=
    (measurable_tsumBall hd hD.measurable γ k α ζ η p q₀) (measurableSet_singleton ∞).compl
  exact (ae_map_iff hh.1.measurable.aemeasurable hS).2 h

end ConformalDimension.Prop72Proof

namespace ConformalDimension

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open LBMHigherDim (canonGMC)
open ConformalDimension.Graph (ParamsA vWeight)
open ConformalDimension.Prop72Proof

variable {d : ℕ}

/-- **Proposition 7.2 from Proposition 5.1** (blueprint C §C.7.3.5, ruling C14): for `d ≥ 2`, `0 < γ < √(2d)`, `ξ > 0`
and a strong metric `D` at `(ξ, d/γ + γ/2)`, Proposition 5.1 in the form `Prop51Input d γ ξ D p` for every `p > d` implies
`Prop72Statement d γ ξ D`. -/
theorem prop72_of_prop51 [NeZero d] (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ < Real.sqrt (2 * d))
    (hξ : 0 < ξ) {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D)
    (H : ∀ p : ℝ, (d : ℝ) < p → Prop51Input d γ ξ D p) : Prop72Statement d γ ξ D := by
  refine prop72Statement_of_closedBall fun p hp => ?_
  obtain ⟨hprop, ζ, hζ0, hζ1, hα₀⟩ := H p hp
  obtain ⟨α, hα, hαA, η, hη, hηα, q, hq, C, b, hb, hbound⟩ := hα₀ (Graph.alphaA ζ) (Graph.alphaA_pos ζ)
  have hP : ParamsA α ζ η := Graph.ParamsA.of_le_alphaA hζ0 hζ1 hα hαA hη (by linarith)
  refine ⟨α, ζ, η, hP, q, hq, fun q₀ _ hq₀q Ω _ P _ h hh k => ?_⟩
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg d) hp
  have hQ : Real.sqrt (2 * d) < (d : ℝ) / γ + γ / 2 := sqrt_lt_div_add_half (Nat.cast_nonneg d) hγ hγd
  have h1 := ae_tsumBall_ne_top_normLGF hd hγ hγd hξ hD hP hb hp0 hq₀q hprop hbound k
  have hhn := isNormalizedLGF_normalize hd hh
  filter_upwards [Rooting.ae_of_ae_normLGFLaw hd hhn h1, hD.length P _ hhn.1.isLGFPlusCont,
    strong_proper hd hξ hQ hD P _ hhn.1] with ω h1 h2 h3
  have hst : D (addConst (h ω) (-sphereAvg (h ω) 1 0)) ∈ Hull.standingSet d := ⟨h2, h3⟩
  unfold tsumBall at h1
  simp_rw [Hull.prod_vWeightM_eq hst] at h1
  exact h1

end ConformalDimension
