import ParameterizedWalkGMC.S8GMCSetting
import ParameterizedWalkGMC.S8GMCLower
import ParameterizedWalkGMC.S8GMCBad
import ParameterizedWalk.Revised.Setting

/-!
# Proposition 8.10: assembly (packet PW2-G)

The probabilistic part of Proposition 8.10 of the revised paper. In the setting of §8.2, with `Λ_m` a Poisson point process
with intensity `m µ_{h,γ}` conditional on `h` (`IsCoxGiven`), for every joint law of the `Λ_m`:

* `summable_rpow_mul_exp_neg_sqrt`: `∑_m (m + 1)^k e^{−c √(m+1)} < ∞`;
* `tsum_pppLaw_bad_ne_top`: for a deterministic locally finite `µ` with an upper bound `µ(B(x, r)) ≤ C r^a` and a lower bound
  `µ(B(z, r)) ≥ c r^ℓ` on `B̄(0, R₀)` (`r ≤ 1`), the failure probabilities at the scales `s_m = (m+1)^{−4/a}`,
  `ε_m = (m+1)^{−1/(2ℓ)}` are summable over `m ∈ ℕ`;
* `ae_eventually_notMem_bad`: almost surely `Λ_m ∉ bad m` for all large `m` (upper bound from `lbm_a1`, lower bound from
  `ae_canonGMC_ball_ge_uniform`, conditional Borel–Cantelli `ae_eventually_notMem_of_isCoxGiven`);
* `ae_exists_retainedTilings`: almost surely, for all large `m`, the full Voronoi cells of `Λ_m` meeting `V` form finite
  orthogonal tiling graphs covering `V`, a tiling sequence for `V` with the shape condition and mesh `→ 0`
  (`exists_retainedTilings`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Metric Filter Topology
open scoped ENNReal NNReal

namespace ParameterizedWalkGMC

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric GMCTilings GMCTilings.Poisson GMCTilings.Voronoi

variable {d : ℕ}

/-! ### Summability -/

/-- `∑_m (m + 1)^{−2} < ∞`. -/
theorem summable_add_one_rpow_neg_two : Summable fun m : ℕ => ((m : ℝ) + 1) ^ (-2 : ℝ) := by
  have h := (summable_nat_add_iff 1 (G := ℝ)).2 (Real.summable_nat_rpow.2 (by norm_num : (-2 : ℝ) < -1))
  refine h.congr fun m => ?_
  push_cast
  rfl

/-- **Stretched-exponential summability**: `∑_m (m + 1)^k e^{−c √(m + 1)} < ∞` for every `k` and `c > 0`. -/
theorem summable_rpow_mul_exp_neg_sqrt {k c : ℝ} (hc : 0 < c) :
    Summable fun m : ℕ => ((m : ℝ) + 1) ^ k * Real.exp (-(c * ((m : ℝ) + 1) ^ (1 / 2 : ℝ))) := by
  set n : ℕ := ⌈2 * k⌉₊ + 4 with hn
  have hnk : 2 * k + 4 ≤ (n : ℝ) := by
    have := Nat.le_ceil (2 * k)
    rw [hn]; push_cast; linarith
  have key : ∀ m : ℕ, ((m : ℝ) + 1) ^ k * Real.exp (-(c * ((m : ℝ) + 1) ^ (1 / 2 : ℝ))) ≤
      (n.factorial / c ^ n) * ((m : ℝ) + 1) ^ (-2 : ℝ) := by
    intro m
    set u : ℝ := (m : ℝ) + 1 with hu
    have hu1 : 1 ≤ u := le_add_of_nonneg_left (Nat.cast_nonneg m)
    have hu0 : 0 < u := by linarith
    set x : ℝ := c * u ^ (1 / 2 : ℝ) with hx
    have hx0 : 0 < x := by positivity
    have hexp := Real.pow_div_factorial_le_exp _ hx0.le n
    have hxn : x ^ n = c ^ n * u ^ ((n : ℝ) / 2) := by
      rw [hx, mul_pow, ← Real.rpow_natCast (u ^ (1 / 2 : ℝ)) n, ← Real.rpow_mul hu0.le]
      congr 2; ring
    have hinv : Real.exp (-x) ≤ n.factorial / x ^ n := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
      exact hexp
    calc u ^ k * Real.exp (-x) ≤ u ^ k * (n.factorial / x ^ n) := by gcongr
      _ = (n.factorial / c ^ n) * (u ^ k / u ^ ((n : ℝ) / 2)) := by rw [hxn]; field_simp
      _ = (n.factorial / c ^ n) * u ^ (k - (n : ℝ) / 2) := by rw [Real.rpow_sub hu0]
      _ ≤ (n.factorial / c ^ n) * u ^ (-2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)) (by positivity)
  refine Summable.of_nonneg_of_le (fun m => by positivity) key ?_
  exact summable_add_one_rpow_neg_two.mul_left _

/-! ### The summed failure probabilities -/

/-- `m (m+1)^{−1/2} ≥ (m+1)^{1/2} − 1`. -/
theorem sqrt_sub_one_le (m : ℕ) : ((m : ℝ) + 1) ^ (1 / 2 : ℝ) - 1 ≤ (m : ℝ) * ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
  set u : ℝ := (m : ℝ) + 1 with hu
  have hu1 : 1 ≤ u := le_add_of_nonneg_left (Nat.cast_nonneg m)
  have hu0 : 0 < u := by linarith
  have h1 : (m : ℝ) * u ^ (-(1 / 2 : ℝ)) = u ^ (1 / 2 : ℝ) - u ^ (-(1 / 2 : ℝ)) := by
    have e : (m : ℝ) = u - 1 := by rw [hu]; ring
    rw [e, sub_mul, one_mul]
    congr 1
    rw [← Real.rpow_one_add' hu0.le (by norm_num)]
    norm_num
  rw [h1]
  have : u ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1 (by norm_num)
  linarith

/-- **The failure probabilities are summable** for a deterministic measure with two-sided ball bounds on `B̄(0, R₀)`. -/
theorem tsum_pppLaw_bad_ne_top {K : Set (Euc d)} {ρ R₀ : ℝ} (hR₀ : 0 ≤ R₀) {μ : Measure (Euc d)}
    [IsLocallyFiniteMeasure μ] {D : Set (Euc d)} (hDB : D ⊆ closedBall 0 R₀) (hKD : nbhd K (4 * ρ) ⊆ D)
    {a Cu : ℝ} (ha : 0 < a)
    (hup : ∀ x ∈ closedBall (0 : Euc d) R₀, ∀ r : ℝ, 0 < r → r ≤ 1 → μ (ball x r) ≤ ENNReal.ofReal (Cu * r ^ a))
    {ℓ cℓ : ℝ} (hℓ : 0 < ℓ) (hcℓ : 0 < cℓ)
    (hlow : ∀ z ∈ closedBall (0 : Euc d) R₀, ∀ r : ℝ, 0 < r → r ≤ 1 → ENNReal.ofReal (cℓ * r ^ ℓ) ≤ μ (ball z r))
    (hρ : 0 < ρ) :
    ∑' m : ℕ, pppLaw ((m : ℝ≥0∞) • μ.restrict D) (bad K ρ R₀ (4 / a) (1 / (2 * ℓ)) m) ≠ ⊤ := by
  set p : ℝ := 4 / a with hp
  set ζ : ℝ := 1 / (2 * ℓ) with hζ
  have hp0 : 0 ≤ p := by positivity
  have hζ0 : 0 < ζ := by positivity
  have hμD : μ D ≠ ⊤ := ne_top_of_le_ne_top (isCompact_closedBall (0 : Euc d) R₀).measure_lt_top.ne
    (measure_mono hDB)
  -- the threshold for the void bound
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.1 ((tendsto_scale hζ0).eventually_le_const hρ)
  -- the bound for large `m`
  set f : ℕ → ℝ≥0∞ := fun m : ℕ => ENNReal.ofReal ((m : ℝ) ^ 2 * (max Cu 0 * scale p m ^ a)) * μ D +
    ENNReal.ofReal ((2 * (R₀ + 1)) ^ d * Real.exp cℓ *
      (((m : ℝ) + 1) ^ (ζ * d) * Real.exp (-(cℓ * ((m : ℝ) + 1) ^ (1 / 2 : ℝ))))) with hf
  have hbound : ∀ m : ℕ, m₁ ≤ m → pppLaw ((m : ℝ≥0∞) • μ.restrict D) (bad K ρ R₀ p ζ m) ≤ f m := by
    intro m hm
    have hup' : ∀ x ∈ closedBall (0 : Euc d) R₀, ∀ r : ℝ, 0 < r → r ≤ 1 →
        μ (ball x r) ≤ ENNReal.ofReal (max Cu 0 * r ^ a) := fun x hx r hr hr1 =>
      (hup x hx r hr hr1).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg hr.le a)))
    refine (pppLaw_bad_le hR₀ hp0 hζ0.le hDB hKD (hm₁ m hm) hup' hlow).trans (add_le_add le_rfl ?_)
    -- the void part
    have hcard := card_coverNet_le (K := K) (ρ := ρ) (d := d) hR₀ hζ0.le m
    have hsℓ : scale ζ m ^ ℓ = ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
      rw [scale_rpow, hζ, scale]
      congr 1
      field_simp
    have hexp : Real.exp (-((m : ℝ) * (cℓ * scale ζ m ^ ℓ))) ≤
        Real.exp cℓ * Real.exp (-(cℓ * ((m : ℝ) + 1) ^ (1 / 2 : ℝ))) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      rw [hsℓ]
      have := sqrt_sub_one_le m
      nlinarith
    calc ((coverNet K ρ R₀ ζ m).card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-((m : ℝ) * (cℓ * scale ζ m ^ ℓ))))
        = ENNReal.ofReal ((coverNet K ρ R₀ ζ m).card * Real.exp (-((m : ℝ) * (cℓ * scale ζ m ^ ℓ)))) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc ((coverNet K ρ R₀ ζ m).card : ℝ) * Real.exp (-((m : ℝ) * (cℓ * scale ζ m ^ ℓ)))
              ≤ ((2 * (R₀ + 1)) ^ d * ((m : ℝ) + 1) ^ (ζ * d)) *
                  (Real.exp cℓ * Real.exp (-(cℓ * ((m : ℝ) + 1) ^ (1 / 2 : ℝ)))) := by
                gcongr
            _ = _ := by ring
  -- summability of the bound
  have hsum1 : ∑' m : ℕ, ENNReal.ofReal ((m : ℝ) ^ 2 * (max Cu 0 * scale p m ^ a)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ((summable_add_one_rpow_neg_two.mul_left (max Cu 0)).tsum_ofReal_ne_top)
      (ENNReal.tsum_le_tsum fun m => ENNReal.ofReal_le_ofReal ?_)
    have hs4 : scale p m ^ a = ((m : ℝ) + 1) ^ (-4 : ℝ) := by
      rw [scale_rpow, scale, hp]
      congr 1
      field_simp
    rw [hs4]
    have hu1 : (1 : ℝ) ≤ (m : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg m)
    have hu0 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hm2 : (m : ℝ) ^ 2 ≤ ((m : ℝ) + 1) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    have hC0 : 0 ≤ max Cu 0 := le_max_right _ _
    calc (m : ℝ) ^ 2 * (max Cu 0 * ((m : ℝ) + 1) ^ (-4 : ℝ))
        ≤ ((m : ℝ) + 1) ^ (2 : ℝ) * (max Cu 0 * ((m : ℝ) + 1) ^ (-4 : ℝ)) := by gcongr
      _ = max Cu 0 * ((m : ℝ) + 1) ^ (-2 : ℝ) := by
          rw [mul_left_comm, ← Real.rpow_add hu0]
          norm_num
  have hsum2 : Summable fun m : ℕ => (2 * (R₀ + 1)) ^ d * Real.exp cℓ *
      (((m : ℝ) + 1) ^ (ζ * d) * Real.exp (-(cℓ * ((m : ℝ) + 1) ^ (1 / 2 : ℝ)))) :=
    (summable_rpow_mul_exp_neg_sqrt hcℓ).mul_left _
  have hsumf : ∑' m, f m ≠ ⊤ := by
    rw [hf, ENNReal.tsum_add, ENNReal.tsum_mul_right]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hsum1 hμD, hsum2.tsum_ofReal_ne_top⟩
  -- the first `m₁` terms are at most `1`
  have hle : ∀ m : ℕ, pppLaw ((m : ℝ≥0∞) • μ.restrict D) (bad K ρ R₀ p ζ m) ≤
      f m + (Finset.range m₁ : Set ℕ).indicator 1 m := by
    intro m
    by_cases hm : m₁ ≤ m
    · exact (hbound m hm).trans le_self_add
    · have hmem : m ∈ (Finset.range m₁ : Set ℕ) := by simp; omega
      rw [indicator_of_mem hmem, Pi.one_apply]
      have hfin : IsFiniteMeasure ((m : ℝ≥0∞) • μ.restrict D) := by
        refine ⟨?_⟩
        rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
        exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top m) hμD.lt_top
      have hprob := (isPoissonLaw_pppLaw ((m : ℝ≥0∞) • μ.restrict D)).prob
      exact (prob_le_one).trans le_add_self
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
  rw [ENNReal.tsum_add]
  refine ENNReal.add_ne_top.2 ⟨hsumf, ?_⟩
  rw [tsum_eq_sum (s := Finset.range m₁) fun m hm => indicator_of_notMem (by simpa using hm) _]
  exact ENNReal.sum_ne_top.2 fun m _ => ne_top_of_le_ne_top ENNReal.one_ne_top (Set.indicator_le_self _ _ m)

/-! ### Measurability of the intensities -/

/-- `µ ↦ c • µ` is measurable. -/
theorem measurable_const_smul_measure {X : Type*} [MeasurableSpace X] (c : ℝ≥0∞) :
    Measurable fun μ : Measure X => c • μ :=
  Measure.measurable_of_measurable_coe _ fun s hs => by
    simp only [Measure.smul_apply, smul_eq_mul]
    exact (Measure.measurable_coe hs).const_mul c

/-- The intensity `g ↦ m µ_{g,γ}` is measurable in the field. -/
theorem measurable_gmcIntensity (γ : ℝ) {D : Set (Euc d)} (hD : MeasurableSet D) (m : ℕ) :
    Measurable fun g : DistRd d => (m : ℝ≥0∞) • gmcOn γ g D :=
  (measurable_const_smul_measure _).comp ((measurable_config_restrict hD).comp (LBMHigherDim.measurable_canonGMC' γ))

/-- The intensity `m µ_{g,γ}` on a bounded `D` is finite for every field value `g`. -/
theorem isFiniteMeasure_gmcIntensity (hd : 2 ≤ d) (γ : ℝ) {D : Set (Euc d)} (hDb : Bornology.IsBounded D) (m : ℕ)
    (g : DistRd d) : IsFiniteMeasure ((m : ℝ≥0∞) • gmcOn γ g D) := by
  have := LBMHigherDim.isLocallyFiniteMeasure_canonGMC hd γ g
  refine ⟨?_⟩
  rw [Measure.smul_apply, gmcOn, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top m) (hDb.measure_lt_top)

/-! ### Almost surely, eventually no failure -/

/-- **The deterministic parameters of the failure events** for `V̄ ⊆ D` (`D` bounded open): `ρ > 0` with the `4ρ`-neighbourhood
of `V̄` inside `D`, and `R₀ ≥ 0` with `D ⊆ B̄(0, R₀)`. -/
theorem exists_params {V D : Set (Euc d)} (hVc : IsCompact (closure V)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hVD : closure V ⊆ D) :
    ∃ ρ R₀ : ℝ, 0 < ρ ∧ 0 ≤ R₀ ∧ nbhd (closure V) (4 * ρ) ⊆ D ∧ D ⊆ closedBall 0 R₀ := by
  obtain ⟨δ, hδ, hδD⟩ := hVc.exists_cthickening_subset_open hD hVD
  obtain ⟨R, hR⟩ := hDb.subset_closedBall (0 : Euc d)
  refine ⟨δ / 4, max R 0, by positivity, le_max_right _ _, ?_, hR.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
  refine nbhd_subset_cthickening.trans ?_
  rw [show 4 * (δ / 4) = δ by ring]
  exact hδD

section Field

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d} {γ : ℝ}

/-- **Almost surely, for all large `m`, the Poisson configuration `Λ_m` avoids the failure event**, for every joint law of
the `Λ_m` with conditional laws `PPP(m µ_{h,γ})` given `h`. -/
theorem ae_eventually_notMem_bad (hd : 2 ≤ d) (hγ : InGMCRange d γ) (hh : IsNormalizedLGF h P) {V D : Set (Euc d)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {ρ R₀ : ℝ} (hρ : 0 < ρ) (hR₀ : 0 ≤ R₀)
    (hKD : nbhd (closure V) (4 * ρ) ⊆ D) (hDB : D ⊆ closedBall 0 R₀) (Λ : ℕ → Ω → Config (Euc d))
    (hΛ : ∀ m : ℕ, IsCoxGiven h (Λ m) (fun g => (m : ℝ≥0∞) • gmcOn γ g D) P) :
    ∀ᵐ ω ∂P, ∀ᶠ m in atTop,
      Λ m ω ∉ bad (closure V) ρ R₀ (4 / decayExponent d γ) (1 / (2 * lowerExponent d γ)) m := by
  have ha : 0 < decayExponent d γ := by
    have := hγ.decayExponent_gt hd
    have : (1 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    linarith
  have hℓ : 0 < lowerExponent d γ := lowerExponent_pos hγ.pos
  have hσ : ∀ (m : ℕ) (g : DistRd d), SigmaFinite ((m : ℝ≥0∞) • gmcOn γ g D) := fun m g => by
    have := isFiniteMeasure_gmcIntensity hd γ hDb m g
    infer_instance
  refine ae_eventually_notMem_of_isCoxGiven hh.1.measurable hΛ (fun m => measurableSet_bad _ _ _ _ _ m)
    (fun m => measurable_pppLaw_apply (measurableSet_bad _ _ _ _ _ m)
      (measurable_gmcIntensity γ hD.measurableSet m) (hσ m)) ?_
  filter_upwards [ae_isLocalPowerBound hd hγ hh,
    ae_canonGMC_ball_ge_uniform hd hγ.pos hγ.lt_sqrt hh] with ω hup hlow
  have := LBMHigherDim.isLocallyFiniteMeasure_canonGMC hd γ (h ω)
  obtain ⟨Cu, hCu⟩ := hup _ (hγ.decayExponent_lt hd) (max R₀ 1) (by positivity)
  obtain ⟨cℓ, hcℓ, hlow'⟩ := hlow R₀
  have hup' : ∀ x ∈ closedBall (0 : Euc d) R₀, ∀ r : ℝ, 0 < r → r ≤ 1 →
      LBMHigherDim.canonGMC γ (h ω) (ball x r) ≤ ENNReal.ofReal (Cu * r ^ decayExponent d γ) :=
    fun x hx r hr hr1 => hCu x (closedBall_subset_closedBall (le_max_left _ _) hx) r ⟨hr, hr1⟩
  exact tsum_pppLaw_bad_ne_top hR₀ hDB hKD ha hup' hℓ hcℓ hlow' hρ

/-- **Proposition 8.10, the probabilistic core**: almost surely there is `m₀` such that, for every `n`, the full Voronoi cells
of `Λ_{m₀ + n}` meeting `V` form a finite orthogonal tiling graph (a Voronoi patch of the atoms of `Λ_{m₀+n}` whose vertex set is
exactly the retained atoms), and these tilings form a tiling sequence for `V` (covering `V` with zero perimeter at `∞`,
bounded, mesh `→ 0`) with the shape condition. -/
theorem ae_exists_retainedTilings (hd : 2 ≤ d) (hγ : InGMCRange d γ) (hh : IsNormalizedLGF h P)
    {U V D : Set (Euc d)} (hS : Revised.Domains d U V D) (Λ : ℕ → Ω → Config (Euc d))
    (hΛ : ∀ m : ℕ, IsCoxGiven h (Λ m) (fun g => (m : ℝ≥0∞) • gmcOn γ g D) P) :
    ∀ᵐ ω ∂P, ∃ m₀ : ℕ, ∃ G : ℕ → OrthogonalTiling d,
      (∀ n, IsVoronoiPatch (nuclei (Λ (m₀ + n) ω)) (G n) ∧ range (G n).pos = retained (nuclei (Λ (m₀ + n) ω)) V) ∧
      IsTilingSequenceFor G V ∧ (∀ n, Finite (G n).V) ∧ ShapeCondition G := by
  have hVb : Bornology.IsBounded V := hS.bounded_D.subset hS.V_subset_D
  have hVc : IsCompact (closure V) := hVb.isCompact_closure
  obtain ⟨ρ, R₀, hρ, hR₀, hKD, hDB⟩ := exists_params hVc hS.isOpen_D hS.bounded_D hS.closure_V_subset
  set a := decayExponent d γ with ha
  set ℓ := lowerExponent d γ with hℓdef
  have ha0 : 0 < a := by
    have := hγ.decayExponent_gt hd
    have : (1 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    linarith
  have hℓ : 0 < ℓ := lowerExponent_pos hγ.pos
  set p : ℝ := 4 / a with hp
  set ζ : ℝ := 1 / (2 * ℓ) with hζ
  have hp0 : 0 < p := by positivity
  have hζ0 : 0 < ζ := by positivity
  have hKB : nbhd (closure V) (4 * ρ) ⊆ closedBall 0 R₀ := hKD.trans hDB
  -- the scale thresholds
  have hev1 : ∀ᶠ m in atTop, 2 * scale ζ m ≤ ρ / 4 := by
    have h1 : Tendsto (fun m => 2 * scale ζ m) atTop (𝓝 (2 * 0)) := (tendsto_scale hζ0).const_mul 2
    rw [mul_zero] at h1
    exact h1.eventually_le_const (by positivity)
  have hev2 : ∀ᶠ m in atTop, scale p m ≤ ρ := (tendsto_scale hp0).eventually_le_const hρ
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.1 (hev1.and hev2)
  filter_upwards [ae_eventually_notMem_bad hd hγ hh hS.isOpen_D hS.bounded_D hρ hR₀ hKD hDB Λ hΛ] with ω hω
  obtain ⟨m₂, hm₂⟩ := eventually_atTop.1 hω
  set m₀ := max m₁ m₂ with hm₀
  refine ⟨m₀, ?_⟩
  have hgood : ∀ n, LocFin (nuclei (Λ (m₀ + n) ω)) ∧
      LocalSepCover (nuclei (Λ (m₀ + n) ω)) (closure V) ρ (scale p (m₀ + n)) (2 * scale ζ (m₀ + n)) := fun n => by
    have hmn : m₁ ≤ m₀ + n := (le_max_left _ _).trans (Nat.le_add_right _ _)
    have hmn2 : m₂ ≤ m₀ + n := (le_max_right _ _).trans (Nat.le_add_right _ _)
    exact localSepCover_of_notMem_bad hR₀ hζ0.le hρ hKB (hm₁ _ hmn).1 (hm₁ _ hmn).2 (hm₂ _ hmn2)
  have hc0 : Tendsto (fun n => 2 * scale ζ (m₀ + n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => 2 * scale ζ m) atTop (𝓝 (2 * 0)) := (tendsto_scale hζ0).const_mul 2
    rw [mul_zero] at h1
    exact h1.comp (tendsto_atTop_mono (fun n => Nat.le_add_left n m₀) tendsto_id)
  have hcs : ∀ n, 2 * scale ζ (m₀ + n) ≤ 2 * scale p (m₀ + n) ^ (ζ / p) := fun n => by
    rw [scale_rpow, mul_div_cancel₀ _ hp0.ne']
  obtain ⟨G, hG1, hG2, hG3, hG4⟩ := exists_retainedTilings (by omega) (subset_closure (s := V))
    hS.domain_V.2.1 hVc.isBounded (fun n => (hgood n).1) (fun n => (hgood n).2) hc0 two_pos
    (by positivity) hcs
  exact ⟨G, hG1, hG2, hG3, hG4⟩

end Field

end ParameterizedWalkGMC
