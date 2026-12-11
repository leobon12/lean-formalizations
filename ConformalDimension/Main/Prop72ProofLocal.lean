import ConformalDimension.Main.Prop72ProofIdent
import ConformalDimension.Rooting.Localization
import ConformalDimension.Hull.MetricMeasurabilityWeights

/-!
# Proof of Proposition 7.2, step 2: the bound at a sampled root (packet PC7; blueprint C §C.7.3.4–§C.7.3.5)

* `prod_vWeight_le_bin` (deterministic, C.7.3.4): if `D₁ = e^{ξ g}·D_R` read in coordinates centred at `x`, `ξ g ≡ c` on
  `B(x, 2ρ)`, `D_R(x, ∂B(x, ρ)) ≥ m`, `e^c ∈ [λ, bλ]` and `64 α^{j₀−1} < m/3`, then
  `∏_{j=1}^N v_j(D_R, x) ≤ η^{−j₀} ∏_{j=1}^N v_j^{(b)}(D₁, 0; λ)` (PC5's local comparison and bins, `v_j ≤ 1 ≤ η⁻¹ v_j^{(b)}`
  for `j < j₀`).
* `rootG`: the Borel integrand `1{x ∈ B̄(0,k)} 1_{A_T}((g, inputs), x) (∏_{j=1}^N v_j(D(g), x))^p` of the rooting identity
  (PC7a's `locSet` for `A_T`, PC5's `vWeightM`).
* `lintegral_rootG_le` (C.7.3.5, the `N`-th term at one root): for a root `x ∈ B̄(0, k)` at which PC4b's root
  identification and the identification of the environment metric (`ae_ae_envMetric_eq`) hold,
  `E[rootG(rooted inputs at x, x)] ≤ η^{−p j₀} · E₀q(0) · e^{ξγB_*}T · (I + 1) · B`, where `B` bounds the
  Proposition 5.1 moments `E_*[(∏_{j=1}^N v_j^{(b)}(envMetric(e, f), 0; R₀))^p]` uniformly in `R₀ > 0` and `|f| ≤ 1`.
  Proof: on the rooted localization event, PC7a's (R) gives `T⁻¹ ≤ J₀^x ≤ e^{ξγB_*}T`, `|κ_x| ≤ T + |δ(x)|` and the
  escape bound `3/T`; the environment metric at `Env(W^x)` with the deterministic perturbation
  `f̃_x = clip_{[−1,1]}(γ(sphLog(x + ·) − sphLog x))` (`fTil`) is `τ_x(e^{ξ g}·D(R_x))` with `ξ g ≡ −ξκ_x − log J₀^x` on
  `B(0, 2ρ)` (`ae_ae_envMetric_eq`, property (III) at the rooted field), so the scale `Λ_x = e^{−ξκ_x}/J₀^x` lies in a
  fixed window `[Λ₋, Λ₊]` covered by `I + 1` bins `λ_i = Λ₋ b^i`; the bound is a function of `Env(W^x)`, whose law is
  `P₀`; (7.1) (PB12's `lintegral_indicator_jInt_le`) turns `E₀[1{J₀ ≤ T'} ·]` into `E₀q(0) T' E_*[·]`.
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

variable {d : ℕ}

/-! ### The deterministic core -/

/-- `∏_{j ∈ [1, N]} c_j ≤ η⁻¹^{j₀}` for `c_j = η⁻¹` (`j < j₀`), `1` otherwise. -/
theorem prod_ite_inv_le {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (j₀ N : ℕ) :
    ∏ j ∈ Finset.Icc 1 N, (if j < j₀ then η⁻¹ else 1) ≤ η⁻¹ ^ j₀ := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have h1 : 1 ≤ η⁻¹ := (one_le_inv₀ hη).2 hη1
  refine pow_le_pow_right₀ h1 ?_
  calc (Finset.filter (fun j => j < j₀) (Finset.Icc 1 N)).card ≤ (Finset.range j₀).card := by
        refine Finset.card_le_card fun j hj => ?_
        simp only [Finset.mem_filter] at hj
        exact Finset.mem_range.2 hj.2
    _ = j₀ := Finset.card_range j₀

/-- **The deterministic core of Proposition 7.2 at a root** (blueprint C §C.7.3.4): if `D₁ = e^{ξ g}·D_R` read in
coordinates centred at `x`, `ξ g ≡ c` on `B(x, 2ρ)`, `D_R(x, ∂B(x, ρ)) ≥ m`, `Λ = e^c ∈ [λ, bλ]` and
`64 α^{j₀−1} < m/3`, then `∏_{j=1}^N v_j(D_R, x) ≤ η^{−j₀} ∏_{j=1}^N v_j^{(b)}(D₁, 0; λ)`. -/
theorem prod_vWeight_le_bin (hd0 : 0 < d) {DR D₁ : ContMetric d} {x : Rd d} {g : C(Rd d, ℝ)} {ξ c ρ m : ℝ}
    (hLR : DR.IsLength) [ProperSpace DR.Space] [ProperSpace D₁.Space]
    (hD₁ : ∀ u v : Rd d, ENNReal.ofReal (D₁.1 (u, v)) = weylScale ξ g DR (u + x) (v + x))
    (hρ : 0 < ρ) (hg : ∀ z : Rd d, ‖z‖ < 2 * ρ → ξ * g (z + x) = c)
    (hesc : ∀ w : Rd d, ‖w‖ = ρ → m ≤ DR.1 (x, w + x))
    {α ζ η b lam : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hζ : 0 ≤ ζ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hlam : 0 < lam) (hlo : lam ≤ Real.exp c) (hhi : Real.exp c ≤ b * lam)
    {j₀ : ℕ} (hj₀ : 64 * rScale α 1 ((j₀ : ℤ) - 1) < m / 3) (N : ℕ) :
    ∏ j ∈ Finset.Icc 1 N, vWeight DR α ζ η 1 1 (j : ℤ) x ≤
      η⁻¹ ^ j₀ * ∏ j ∈ Finset.Icc 1 N, vWeight D₁ α ζ η lam b (j : ℤ) 0 := by
  have hD₁' : ∀ u v : Rd d, ENNReal.ofReal (D₁.1 (u, v)) =
      weylScale ξ (g.comp (ContMetric.affineMap 1 x)) (transl x DR) u v := by
    intro u v
    rw [hD₁, weylScale_affine one_ne_zero x DR u v]
    simp only [ContMetric.affineMap, ContinuousMap.coe_mk, one_smul]
  have hC : LocalComparison (transl x DR) D₁ (Metric.ball 0 (2 * ρ)) 0 ρ (Real.exp c) m := by
    refine LocalComparison.of_weylScale hD₁' (isLength_transl x hLR) Metric.isOpen_ball (fun z hz => ?_) hρ
      (Metric.closedBall_subset_ball (by linarith)) (fun w hw => ?_)
    · simp only [ContinuousMap.comp_apply, ContMetric.affineMap, ContinuousMap.coe_mk, one_smul]
      exact hg z (mem_ball_zero_iff.1 hz)
    · rw [transl_apply, zero_add]
      rw [sub_zero] at hw
      exact hesc w hw
  have hfac : ∀ j ∈ Finset.Icc 1 N, vWeight DR α ζ η 1 1 (j : ℤ) x ≤
      (if j < j₀ then η⁻¹ else 1) * vWeight D₁ α ζ η lam b (j : ℤ) 0 := by
    intro j _
    split_ifs with hjj
    · calc vWeight DR α ζ η 1 1 (j : ℤ) x ≤ 1 := vWeight_le_one _ _
        _ = η⁻¹ * η := (inv_mul_cancel₀ hη.ne').symm
        _ ≤ η⁻¹ * vWeight D₁ α ζ η lam b (j : ℤ) 0 :=
          mul_le_mul_of_nonneg_left (eta_le_vWeight hη1 _ _) (inv_nonneg.2 hη.le)
    · rw [one_mul]
      have hjj' : (j₀ : ℤ) ≤ j := by exact_mod_cast not_lt.1 hjj
      have hr := rScale_sub_one_le hα hα1 zero_le_one hjj'
      exact vWeight_le_vWeight_bin_transl hd0 hC hα hα1 hζ hlam hlo hhi (by linarith)
  calc ∏ j ∈ Finset.Icc 1 N, vWeight DR α ζ η 1 1 (j : ℤ) x
      ≤ ∏ j ∈ Finset.Icc 1 N, ((if j < j₀ then η⁻¹ else 1) * vWeight D₁ α ζ η lam b (j : ℤ) 0) :=
        Finset.prod_le_prod₀ (fun j _ => vWeight_nonneg hη.le _ _) hfac
    _ = (∏ j ∈ Finset.Icc 1 N, (if j < j₀ then η⁻¹ else 1)) *
          ∏ j ∈ Finset.Icc 1 N, vWeight D₁ α ζ η lam b (j : ℤ) 0 := Finset.prod_mul_distrib
    _ ≤ η⁻¹ ^ j₀ * ∏ j ∈ Finset.Icc 1 N, vWeight D₁ α ζ η lam b (j : ℤ) 0 :=
        mul_le_mul_of_nonneg_right (prod_ite_inv_le hη hη1 j₀ N)
          (Finset.prod_nonneg fun j _ => vWeight_nonneg hη.le _ _)

/-! ### The Borel weights below the weights -/

theorem vWeightM_nonneg {α ζ η R₀ b : ℝ} (hη : 0 ≤ η) (j : ℤ) (q : ContMetric d × Rd d) :
    0 ≤ vWeightM α ζ η R₀ b j q :=
  Set.indicator_nonneg (fun _ _ => vWeight_nonneg hη _ _) q

theorem vWeightM_le {α ζ η R₀ b : ℝ} (hη : 0 ≤ η) (j : ℤ) (q : ContMetric d × Rd d) :
    vWeightM α ζ η R₀ b j q ≤ vWeight q.1 α ζ η R₀ b j q.2 := by
  unfold vWeightM
  by_cases h : q ∈ standingSet d ×ˢ (univ : Set (Rd d))
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h]
    exact vWeight_nonneg hη _ _

theorem ofReal_prodPow_vWeightM_le {α ζ η R₀ b p : ℝ} (hη : 0 ≤ η) (hp : 0 ≤ p) (s : Finset ℕ)
    (M : ContMetric d) (x : Rd d) :
    ENNReal.ofReal ((∏ j ∈ s, vWeightM α ζ η R₀ b (j : ℤ) (M, x)) ^ p) ≤
      ENNReal.ofReal ((∏ j ∈ s, vWeight M α ζ η R₀ b (j : ℤ) x) ^ p) :=
  ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ => vWeightM_nonneg hη _ _)
    (Finset.prod_le_prod₀ (fun _ _ => vWeightM_nonneg hη _ _) fun _ _ => vWeightM_le hη _ _) hp)

/-! ### The integrand of the rooting identity -/

section Integrand

variable [NeZero d]

/-- **The integrand of the rooting identity** (blueprint C §C.7.3.5): `1{x ∈ B̄(0,k)} 1_{A_T}(q) (∏_{j=1}^N v_j(D(g), x))^p`
at `q = ((g, (H, Z)), x)`, with PC7a's localization `A_T = locSet D ξ γ a Q T ρ` and PC5's Borel weights. -/
def rootG (D : DistRd d → ContMetric d) (ξ γ a Q : ℝ) (T : ℕ) (ρ : ℝ) (k : ℕ) (α ζ η p : ℝ) (N : ℕ) :
    (DistRd d × (C(ℝ × Rd d, ℝ) × C(Rd d, ℝ))) × Rd d → ℝ≥0∞ :=
  ({q | q.2 ∈ Metric.closedBall (0 : Rd d) k} ∩ locSet D ξ γ a Q T ρ).indicator
    fun q => ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 N, vWeightM α ζ η 1 1 (j : ℤ) (D q.1.1, q.2)) ^ p)

theorem measurableSet_rootSet (hd : 2 ≤ d) {D : DistRd d → ContMetric d} (hD : Measurable D) (ξ γ a Q : ℝ) (T : ℕ)
    (ρ : ℝ) (k : ℕ) :
    MeasurableSet ({q : (DistRd d × (C(ℝ × Rd d, ℝ) × C(Rd d, ℝ))) × Rd d |
      q.2 ∈ Metric.closedBall (0 : Rd d) k} ∩ locSet D ξ γ a Q T ρ) :=
  (Metric.isClosed_closedBall.measurableSet.preimage measurable_snd).inter
    (measurableSet_locSet hd hD ξ γ a Q T ρ)

theorem measurable_rootG (hd : 2 ≤ d) {D : DistRd d → ContMetric d} (hD : Measurable D) (ξ γ a Q : ℝ) (T : ℕ)
    (ρ : ℝ) (k : ℕ) (α ζ η p : ℝ) (N : ℕ) : Measurable (rootG D ξ γ a Q T ρ k α ζ η p N) := by
  refine Measurable.indicator ?_ (measurableSet_rootSet hd hD ξ γ a Q T ρ k)
  have h1 := Hull.measurable_prodPow_vWeightM (d := d) (by omega) α ζ η 1 1 p (Finset.Icc 1 N)
  have h2 : Measurable fun q : (DistRd d × (C(ℝ × Rd d, ℝ) × C(Rd d, ℝ))) × Rd d => (D q.1.1, q.2) :=
    (hD.comp measurable_fst.fst).prodMk measurable_snd
  exact h1.comp h2

end Integrand

/-! ### The perturbation and the scale window -/

/-- The deterministic perturbation `f̃_x = clip_{[−1,1]}(γ(sphPot x − sphPot(x + ·)))`
(`= clip(γ(sphLog(x + ·) − sphLog x))`, blueprint C §C.7.3.4 without the cutoff `χ`, which is not needed). -/
def fTil (hd : 2 ≤ d) (γ : ℝ) (x : Rd d) : C(Rd d, ℝ) :=
  ⟨fun z => max (-1) (min 1 (γ * (sphPot d x - sphPot d (x + z)))), by
    have hs := continuous_sphPot (d := d) hd
    exact continuous_const.max (continuous_const.min (continuous_const.mul
      (continuous_const.sub (hs.comp (continuous_const.add continuous_id)))))⟩

theorem fTil_apply (hd : 2 ≤ d) (γ : ℝ) (x z : Rd d) :
    fTil hd γ x z = max (-1) (min 1 (γ * (sphPot d x - sphPot d (x + z)))) := rfl

theorem abs_fTil_le (hd : 2 ≤ d) (γ : ℝ) (x z : Rd d) : |fTil hd γ x z| ≤ 1 := by
  rw [fTil_apply, abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

theorem fTil_eq (hd : 2 ≤ d) {γ : ℝ} {x z : Rd d} (h : |γ * (sphPot d x - sphPot d (x + z))| ≤ 1) :
    fTil hd γ x z = γ * (sphPot d x - sphPot d (x + z)) := by
  rw [fTil_apply, abs_le] at *
  rw [min_eq_right h.2, max_eq_right h.1]

/-- The lower end `Λ₋ = e^{−ξ(T+Δ)}/(e^{ξγB_*}T)` of the scale window. -/
def lamM (d : ℕ) (ξ γ Δ : ℝ) (T : ℕ) : ℝ := Real.exp (-(ξ * (T + Δ)) - Real.log (Real.exp (ξ * γ * bStar d) * T))

/-- The upper end `Λ₊ = T e^{ξ(T+Δ)}` of the scale window. -/
def lamP (ξ Δ : ℝ) (T : ℕ) : ℝ := Real.exp (ξ * (T + Δ) + Real.log T)

theorem lamM_pos (d : ℕ) (ξ γ Δ : ℝ) (T : ℕ) : 0 < lamM d ξ γ Δ T := Real.exp_pos _

end ConformalDimension.Prop72Proof
