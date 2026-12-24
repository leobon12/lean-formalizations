import ThickPoints.VaGrid
import ThickPoints.VaTail

/-!
# All averages of the field at one scale agree up to `o(N)`

`Near F g`: for every box, `θ, c₀ > 0`, `C₀`, for all large `N`, for all `x` in the box, all `σ`, all `y` with `supD x y ≤ C₀ 2^{-N}`, all `r ∈ [c₀ 2^{-N}, C₀ 2^{-N}]`: `|F g r y - avg g 2^{-N} (ctr σ N x)| ≤ θN`.
`near_prob`: this with probability `≥ 1 - C 2^{-AN}`, from a Gaussian tail at scale one; `ae_near`: almost surely; `ae_near_sph`: for the averages over spheres.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology Metric
open PositiveQMetric hiding Test
open NonposCharge.Proofs (supD)
open HigherDimLFPP.DGZ (cbox)
open HigherDimLQGMetric
open StrongConfluence (PinDensity)
open StrongConfluence.Nrm (Test rho0 avg avg_sim measurable_avg)
open StrongConfluence.Gbd (exists_supp avg_eq mem_cbox_of_norm_le)
open scoped ENNReal NNReal

namespace ThickPoints.Va
variable {d : ℕ}

/-- `2^{BN} e^{-aN²}` is bounded -/
theorem absorb {a : ℝ} (ha : 0 < a) (B : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, (2 : ℝ) ^ (B * N) * Real.exp (-a * (N : ℝ) ^ 2) ≤ K := by
  refine ⟨Real.exp ((Real.log 2 * B) ^ 2 / (4 * a)), Real.exp_pos _, fun N => ?_⟩
  rw [Real.rpow_def_of_pos two_pos, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.log 2 * B - 2 * a * N)]

/-- From scale one to all cells of level `N`. `F g s u` is an average of `g` at radius `s` and centre `u`; `H1` is dyadic scaling, `H2` the Gaussian tail over compact sets at scale one. -/
theorem near_prob (F : DistRd d → ℝ → Space d → ℝ)
    (H1 : ∀ (N : ℕ) (w : Space d) (g : DistRd d) (s : ℝ) (u : Space d), 0 < s → F (affineComp ((2⁻¹ : ℝ) ^ N) w g) s u = F g ((2⁻¹ : ℝ) ^ N * s) (w + (2⁻¹ : ℝ) ^ N • u))
    (H2 : ∀ (a b R : ℝ), 0 < a → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}, IsWholeSpaceLGF h P → ∀ v : ℝ, 0 ≤ v →
      P {ω | ∃ s ∈ Icc a b, ∃ u : Space d, ‖u‖ ≤ R ∧ v < |F (h ω) s u - avg (h ω) 1 0|} ≤ ENNReal.ofReal (C * Real.exp (-c * v ^ 2)))
    (R C₀ A : ℝ) {c₀ θ : ℝ} (hc₀ : 0 < c₀) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}, IsWholeSpaceLGF h P → ∀ N : ℕ,
      P {ω | ∃ x ∈ cbox (0 : Space d) R, ∃ σ : Fin d → Bool, ∃ y : Space d, supD x y ≤ C₀ * (2⁻¹ : ℝ) ^ N ∧ ∃ r ∈ Icc (c₀ * (2⁻¹ : ℝ) ^ N) (C₀ * (2⁻¹ : ℝ) ^ N),
        θ * N < |F (h ω) r y - avg (h ω) ((2⁻¹ : ℝ) ^ N) (ctr σ N x)|} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(A * N))) := by
  obtain ⟨c, C, hc, hC, htail⟩ := H2 c₀ C₀ (d * (C₀ + 1 / 2)) hc₀
  obtain ⟨M, hM⟩ := cell_union d R
  obtain ⟨K, hK, hab⟩ := absorb (a := c * θ ^ 2) (by positivity) (d + A)
  refine ⟨M * C * K + 1, by positivity, fun {Ω _ P h} hh N => ?_⟩
  have hr : (0 : ℝ) < 2⁻¹ ^ N := by positivity
  let E : (Fin d → Bool) → Space d → Set Ω := fun σ x => {ω | ∃ s ∈ Icc c₀ C₀, ∃ u : Space d, ‖u‖ ≤ d * (C₀ + 1 / 2) ∧
    θ * N < |F (affineComp ((2⁻¹ : ℝ) ^ N) (ctr σ N x) (h ω)) s u - avg (affineComp ((2⁻¹ : ℝ) ^ N) (ctr σ N x) (h ω)) 1 0|}
  have hu := hM P N E (C * Real.exp (-c * (θ * N) ^ 2)) (by positivity)
    (fun σ x y hxy => by simp only [E, ctr_eq_of_le hxy le_rfl]; exact subset_rfl) (fun σ x => htail (hh.affineComp hr _) _ (by positivity))
  refine (measure_mono ?_).trans (hu.trans (ENNReal.ofReal_le_ofReal ?_))
  · rintro ω ⟨x, hx, σ, y, hy, r, hr', hlt⟩
    refine ⟨x, hx, σ, r / 2⁻¹ ^ N, ⟨(le_div_iff₀ hr).2 hr'.1, (div_le_iff₀ hr).2 hr'.2⟩, ((2⁻¹ : ℝ) ^ N)⁻¹ • (y - ctr σ N x), ?_, ?_⟩
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr]
      refine (norm_sub_le_supD _ _).trans ?_
      have h1 := supD_le_add (ctr σ N x) y x
      have h2 := supD_ctr_le σ N x
      have h3 : supD y x = supD x y := supD_comm _ _
      calc (d : ℝ) * supD (ctr σ N x) y ≤ d * ((C₀ + 1 / 2) * 2⁻¹ ^ N) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
        _ = _ := by ring
    · have h0 : 0 < r / 2⁻¹ ^ N := div_pos ((mul_pos hc₀ hr).trans_le hr'.1) hr
      rw [H1 _ _ _ _ _ h0, avg_sim, mul_one, smul_zero, add_zero, mul_div_cancel₀ _ hr.ne', smul_inv_smul₀ hr.ne', add_sub_cancel]
      exact hlt
  · have h1 := hab N
    have e : (2 : ℝ) ^ (d * N) * Real.exp (-c * (θ * N) ^ 2) = 2 ^ (-(A * N)) * (2 ^ ((d + A) * N) * Real.exp (-(c * θ ^ 2) * (N : ℝ) ^ 2)) := by
      rw [← mul_assoc, ← Real.rpow_add two_pos, ← Real.rpow_natCast]
      congr 2
      · push_cast; ring
      · ring
    calc _ = M * C * (2 ^ (d * N) * Real.exp (-c * (θ * N) ^ 2)) := by ring
      _ = M * C * (2 ^ (-(A * N)) * (2 ^ ((d + A) * N) * Real.exp (-(c * θ ^ 2) * (N : ℝ) ^ 2))) := by rw [e]
      _ ≤ M * C * (2 ^ (-(A * N)) * K) := by gcongr
      _ ≤ (M * C * K + 1) * 2 ^ (-(A * N)) := by linarith [Real.rpow_pos_of_pos (two_pos (α := ℝ)) (-(A * N))]

/-- Borel-Cantelli for a bound `C 2^{-N}` -/
theorem ae_eventually {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E : ℕ → Set Ω} {C : ℝ} (h : ∀ N : ℕ, P (E N) ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(1 * (N : ℝ))))) :
    ∀ᵐ ω ∂P, ∀ᶠ N in atTop, ω ∉ E N := by
  refine ae_eventually_notMem ?_
  have hs : Summable fun N : ℕ => |C| * (1 / 2 : ℝ) ^ N := summable_geometric_two.mul_left _
  refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun N => (h N).trans (ENNReal.ofReal_le_ofReal ?_))
  have e : (2 : ℝ) ^ (-(1 * (N : ℝ))) = (1 / 2) ^ N := by rw [one_mul, Real.rpow_neg two_pos.le, Real.rpow_natCast, one_div, inv_pow]
  rw [e]
  exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)

/-- The averages over spheres at scale `2^{-N}`, with probability `≥ 1 - C 2^{-AN}`. -/
theorem near_sph_prob (hd : 2 ≤ d) (R C₀ A : ℝ) {c₀ θ : ℝ} (hc₀ : 0 < c₀) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}, IsWholeSpaceLGF h P → ∀ N : ℕ,
      P {ω | ∃ x ∈ cbox (0 : Space d) R, ∃ σ : Fin d → Bool, ∃ y : Space d, supD x y ≤ C₀ * (2⁻¹ : ℝ) ^ N ∧ ∃ r ∈ Icc (c₀ * (2⁻¹ : ℝ) ^ N) (C₀ * (2⁻¹ : ℝ) ^ N),
        θ * N < |sphereAvg (h ω) r y - avg (h ω) ((2⁻¹ : ℝ) ^ N) (ctr σ N x)|} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(A * N))) :=
  near_prob sphereAvg (fun N w g s u _ => by
    have := sphereAvg_affineComp_two_zpow (-(N : ℤ)) w g s u
    rwa [zpow_neg, zpow_natCast, ← inv_pow, add_comm] at this) (fun a b R ha => by
    obtain ⟨c, C, hc, hC, h⟩ := sph_tail hd b R ha
    exact ⟨c, C, hc, hC, fun {Ω _ P f} hf v hv => h hf v hv⟩) R C₀ A hc₀ hθ

/-- `F g r y` is within `θN` of `avg g 2^{-N} (ctr σ N x)`, locally uniformly, for all `y`, `r` at distance and of size `2^{-N}` -/
def Near (F : DistRd d → ℝ → Space d → ℝ) (g : DistRd d) : Prop :=
  ∀ R C₀ c₀ θ : ℝ, 0 < c₀ → 0 < θ → ∀ᶠ N : ℕ in atTop, ∀ x ∈ cbox (0 : Space d) R, ∀ (σ : Fin d → Bool) (y : Space d), supD x y ≤ C₀ * (2⁻¹ : ℝ) ^ N →
    ∀ r ∈ Icc (c₀ * (2⁻¹ : ℝ) ^ N) (C₀ * (2⁻¹ : ℝ) ^ N), |F g r y - avg g ((2⁻¹ : ℝ) ^ N) (ctr σ N x)| ≤ θ * N

theorem cbox_mono {R R' : ℝ} (h : R ≤ R') : cbox (0 : Space d) R ⊆ cbox (0 : Space d) R' := fun _ hx i => (hx i).trans h

theorem ae_near {F : DistRd d → ℝ → Space d → ℝ} (H : ∀ (R C₀ : ℝ) {c₀ θ : ℝ}, 0 < c₀ → 0 < θ →
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}, IsWholeSpaceLGF h P → ∀ N : ℕ,
      P {ω | ∃ x ∈ cbox (0 : Space d) R, ∃ σ : Fin d → Bool, ∃ y : Space d, supD x y ≤ C₀ * (2⁻¹ : ℝ) ^ N ∧ ∃ r ∈ Icc (c₀ * (2⁻¹ : ℝ) ^ N) (C₀ * (2⁻¹ : ℝ) ^ N),
        θ * N < |F (h ω) r y - avg (h ω) ((2⁻¹ : ℝ) ^ N) (ctr σ N x)|} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(1 * (N : ℝ)))))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P) : ∀ᵐ ω ∂P, Near F (h ω) := by
  have h1 : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, ω ∉ {ω | ∃ x ∈ cbox (0 : Space d) m, ∃ σ : Fin d → Bool, ∃ y : Space d, supD x y ≤ m * (2⁻¹ : ℝ) ^ N ∧
      ∃ r ∈ Icc (1 / ((m : ℝ) + 1) * (2⁻¹ : ℝ) ^ N) (m * (2⁻¹ : ℝ) ^ N), 1 / ((m : ℝ) + 1) * N < |F (h ω) r y - avg (h ω) ((2⁻¹ : ℝ) ^ N) (ctr σ N x)|} := fun m => by
    obtain ⟨C, -, hC⟩ := H m m (c₀ := 1 / ((m : ℝ) + 1)) (θ := 1 / ((m : ℝ) + 1)) (by positivity) (by positivity)
    exact ae_eventually fun N => hC hh N
  filter_upwards [ae_all_iff.2 h1] with ω hω R C₀ c₀ θ hc₀ hθ
  obtain ⟨m₁, h₁⟩ := exists_nat_ge (max R C₀)
  obtain ⟨m₂, h₂⟩ := exists_nat_one_div_lt (lt_min hc₀ hθ)
  set m := max m₁ m₂
  have hm1 : (m₁ : ℝ) ≤ m := Nat.cast_le.2 (le_max_left _ _)
  have hm2 : 1 / ((m : ℝ) + 1) ≤ 1 / ((m₂ : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by have : (m₂ : ℝ) ≤ m := Nat.cast_le.2 (le_max_right _ _); linarith)
  have hR : R ≤ m := (le_max_left _ _).trans (h₁.trans hm1)
  have hC : C₀ ≤ m := (le_max_right _ _).trans (h₁.trans hm1)
  have hc : 1 / ((m : ℝ) + 1) ≤ c₀ := hm2.trans (h₂.le.trans (min_le_left _ _))
  have ht : 1 / ((m : ℝ) + 1) ≤ θ := hm2.trans (h₂.le.trans (min_le_right _ _))
  filter_upwards [hω m] with N hN x hx σ y hy r hr
  by_contra hcon
  have hp : (0 : ℝ) ≤ 2⁻¹ ^ N := by positivity
  exact hN ⟨x, cbox_mono hR hx, σ, y, hy.trans (mul_le_mul_of_nonneg_right hC hp), r, ⟨(mul_le_mul_of_nonneg_right hc hp).trans hr.1, hr.2.trans (mul_le_mul_of_nonneg_right hC hp)⟩,
    (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)).trans_lt (not_le.1 hcon)⟩

/-- Almost surely all averages over spheres at radii and distances of order `2^{-N}` agree up to `o(N)`, locally uniformly. -/
theorem ae_near_sph (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P) : ∀ᵐ ω ∂P, Near sphereAvg (h ω) :=
  ae_near (F := sphereAvg) (fun R C₀ {_ _} hc hθ => near_sph_prob hd R C₀ 1 hc hθ) hh

end ThickPoints.Va
