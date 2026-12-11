import MinkowskiContent.Filtration.Centering

/-!
# The spatial `p`-th moment bound (blueprint C, node F6 (c))

Source: [MC] §11 ((11.8)); blueprint `blueprint/C.md` §C.F, **F6 (c)**.

* `aestronglyMeasurable_integral_of_fiber`: if `F : X × Ω → ℝ` is jointly measurable and `ν ⊗ P`-integrable and every
  fibre `F(x, ·)` is measurable for a sub-σ-algebra `m`, then `ω ↦ ∫ F(x, ω) dν(x)` is a.e. `m`-measurable (it equals
  its conditional expectation given `m`: test against `Z = sgn(V − E[V|m])` and use Fubini fibrewise).
* **F6 (c)** `integral_abs_integral_rpow_le`: for `1 < p ≤ 2`, every `R`, every `t` and `(U_x)` jointly measurable with
  `U_x` measurable for `𝓕_t ∨ 𝒢_t(B(x, R e^{-t}))`, `E|U_x|^p` bounded and `E[U_x 1_A] = 0` (`A ∈ 𝓕_t`), every Borel
  `w` with compact support and `|w| ≤ C_w` satisfies
  `E|∫ w U_x dx|^p ≤ C(d, p, R) e^{-d(p-1)t} ∫ |w(x)|^p E|U_x|^p dx`, `C(d,p,R) = (N^d)^{p-1} C_p`, `N = 2⌈R⌉ + 2`.

Proof of (c): cubes `Q_κ = e^{-t}(κ + [0,1)^d)`, `κ ∈ ℤ^d`, coloured by `κ mod N`; same-coloured cubes are at distance
`≥ (N − 1) e^{-t} > 2R e^{-t}`, so their `R e^{-t}`-thickenings `N_κ` are disjoint. For a colour `c`, the
`X_κ = ∫_{Q_κ} w U_x dx` satisfy F6 (b) with `m_none = 𝓕_t`, `m_κ = 𝒢_t(N_κ)` (MA-1's `iIndep_wnsSigma_filt`;
measurability by the fibre lemma; centring by Fubini); Hölder on each cube:
`E|X_κ|^p ≤ |Q_κ|^{p-1} ∫_{Q_κ} |w|^p E|U_x|^p` with `|Q_κ| = e^{-dt}`; sum over the `N^d` colours by
`|∑_c a_c|^p ≤ (N^d)^{p-1} ∑_c |a_c|^p`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warn.classDefReducibility false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (wnsSigma)
open MinkowskiContent.Field (filt)

namespace MinkowskiContent.Filtration

/-! ## Integrals of fibrewise measurable functions -/

/-- Clamping to `[-1, 1]`. -/
def clampOne (y : ℝ) : ℝ := max (-1) (min 1 y)

theorem abs_clampOne_le (y : ℝ) : |clampOne y| ≤ 1 := by
  unfold clampOne
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

theorem clampOne_eq {y : ℝ} (hy : |y| ≤ 1) : clampOne y = y := by
  rw [abs_le] at hy
  unfold clampOne
  rw [min_eq_right hy.2, max_eq_right hy.1]

theorem continuous_clampOne : Continuous clampOne := by
  unfold clampOne; fun_prop

section Fiber

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- **Integrals of fibrewise measurable functions** are a.e. measurable for the sub-σ-algebra: if
`F : X × Ω → ℝ` is jointly measurable and `ν ⊗ P`-integrable and every `F(x, ·)` is `m`-strongly measurable, then
`ω ↦ ∫ F(x, ω) dν(x)` is a.e. `m`-strongly measurable. -/
theorem aestronglyMeasurable_integral_of_fiber {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    (hm : m ≤ mΩ) [IsProbabilityMeasure P] {F : X → Ω → ℝ} (hFm : Measurable (Function.uncurry F))
    (hF : Integrable (Function.uncurry F) (ν.prod P)) (hFx : ∀ x, StronglyMeasurable[m] (F x)) :
    AEStronglyMeasurable[m] (fun ω => ∫ x, F x ω ∂ν) P := by
  set V : Ω → ℝ := fun ω => ∫ x, F x ω ∂ν with hVdef
  have hVi : Integrable V P := hF.integral_prod_right
  have hVm : Measurable V := (hFm.stronglyMeasurable.integral_prod_left' (μ := ν)).measurable
  set V' : Ω → ℝ := P[V | m] with hV'def
  have hV'm : StronglyMeasurable[m] V' := stronglyMeasurable_condExp
  have hV'i : Integrable V' P := integrable_condExp
  have hV'm0 : Measurable V' := (hV'm.mono hm).measurable
  set Z : Ω → ℝ := fun ω => if 0 ≤ V ω - V' ω then 1 else -1 with hZdef
  have hZm : Measurable Z :=
    Measurable.ite (measurableSet_le measurable_const (hVm.sub hV'm0)) measurable_const measurable_const
  have hZb : ∀ ω, |Z ω| ≤ 1 := fun ω => by
    simp only [hZdef]; split_ifs <;> norm_num
  have hZi : Integrable Z P := integrable_of_abs_le hZm hZb
  have hDZ : ∀ ω, (V ω - V' ω) * Z ω = |V ω - V' ω| := fun ω => by
    simp only [hZdef]
    split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · rw [mul_neg_one, abs_of_neg (not_le.1 h)]
  set Z'' : Ω → ℝ := fun ω => clampOne (P[Z | m] ω) with hZ''def
  have hZ''m : StronglyMeasurable[m] Z'' :=
    continuous_clampOne.comp_stronglyMeasurable stronglyMeasurable_condExp
  have hZ''m0 : Measurable Z'' := (hZ''m.mono hm).measurable
  have hZ''b : ∀ ω, |Z'' ω| ≤ 1 := fun ω => abs_clampOne_le _
  have hZZ'' : P[Z | m] =ᵐ[P] Z'' := by
    have hb := ae_bdd_abs_condExp_of_ae_bdd_abs (m := m) (μ := P) (R := (1 : ℝ))
      (Eventually.of_forall hZb)
    filter_upwards [hb] with ω hω
    exact (clampOne_eq hω).symm
  -- (i) `E[V Z] = E[V Z'']` (Fubini and fibrewise conditioning)
  have hFZ : ∀ {G : Ω → ℝ}, Measurable G → (∀ ω, |G ω| ≤ 1) →
      Integrable (Function.uncurry fun ω x => F x ω * G ω) (P.prod ν) := by
    intro G hG hGb
    refine hF.swap.norm.mono' ((hFm.comp measurable_swap).mul (hG.comp measurable_fst)).aestronglyMeasurable
      (Eventually.of_forall fun q => ?_)
    simp only [Function.uncurry, Function.comp, Prod.fst_swap, Prod.snd_swap, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hGb _)
  have hVG : ∀ {G : Ω → ℝ}, Measurable G → (∀ ω, |G ω| ≤ 1) →
      ∫ ω, V ω * G ω ∂P = ∫ x, ∫ ω, F x ω * G ω ∂P ∂ν := by
    intro G hG hGb
    rw [← integral_integral_swap (hFZ hG hGb)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [hVdef]
    rw [integral_mul_const]
  have h1 : ∫ ω, V ω * Z ω ∂P = ∫ ω, V ω * Z'' ω ∂P := by
    rw [hVG hZm hZb, hVG hZ''m0 hZ''b]
    refine integral_congr_ae ?_
    filter_upwards [hF.prod_right_ae] with x hx
    have hx' : Integrable (F x) P := hx
    have hxZ : Integrable (F x * Z) P := hx'.mul_bdd hZm.aestronglyMeasurable
      (c := 1) (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hZb ω)
    calc ∫ ω, F x ω * Z ω ∂P = ∫ ω, P[F x * Z | m] ω ∂P := (integral_condExp hm).symm
      _ = ∫ ω, (F x * P[Z | m]) ω ∂P :=
          integral_congr_ae (condExp_mul_of_stronglyMeasurable_left (hFx x) hxZ hZi)
      _ = ∫ ω, F x ω * Z'' ω ∂P := integral_congr_ae (hZZ''.mono fun ω h => by
          simp only [Pi.mul_apply, h])
  -- (ii) `E[V Z''] = E[V' Z'']` and (iii) `E[V' Z] = E[V' Z'']`
  have hVZ'' : Integrable (Z'' * V) P := hVi.bdd_mul hZ''m0.aestronglyMeasurable
    (c := 1) (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hZ''b ω)
  have h2 : ∫ ω, V ω * Z'' ω ∂P = ∫ ω, V' ω * Z'' ω ∂P := by
    calc ∫ ω, V ω * Z'' ω ∂P = ∫ ω, (Z'' * V) ω ∂P := by
          refine integral_congr_ae (Eventually.of_forall fun ω => ?_); simp only [Pi.mul_apply]; ring
      _ = ∫ ω, P[Z'' * V | m] ω ∂P := (integral_condExp hm).symm
      _ = ∫ ω, (Z'' * V') ω ∂P := integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hZ''m hVZ'' hVi)
      _ = ∫ ω, V' ω * Z'' ω ∂P := by
          refine integral_congr_ae (Eventually.of_forall fun ω => ?_); simp only [Pi.mul_apply]; ring
  have hV'Z : Integrable (V' * Z) P := hV'i.mul_bdd hZm.aestronglyMeasurable
    (c := 1) (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hZb ω)
  have h3 : ∫ ω, V' ω * Z ω ∂P = ∫ ω, V' ω * Z'' ω ∂P := by
    calc ∫ ω, V' ω * Z ω ∂P = ∫ ω, P[V' * Z | m] ω ∂P := (integral_condExp hm).symm
      _ = ∫ ω, (V' * P[Z | m]) ω ∂P := integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hV'm hV'Z hZi)
      _ = ∫ ω, V' ω * Z'' ω ∂P := integral_congr_ae (hZZ''.mono fun ω h => by
          simp only [Pi.mul_apply, h])
  -- conclusion: `E|V − V'| = 0`
  have hVZi : Integrable (fun ω => V ω * Z ω) P := hVi.mul_bdd hZm.aestronglyMeasurable
    (c := 1) (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hZb ω)
  have h4 : ∫ ω, |V ω - V' ω| ∂P = 0 := by
    calc ∫ ω, |V ω - V' ω| ∂P = ∫ ω, (V ω * Z ω - V' ω * Z ω) ∂P := by
          refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
          simp only
          rw [← hDZ ω]; ring
      _ = 0 := by
          have hV'Z' : Integrable (fun ω => V' ω * Z ω) P := hV'Z
          rw [integral_sub hVZi hV'Z', h1, h2, h3, sub_self]
  have hae : (fun ω => |V ω - V' ω|) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω => abs_nonneg _) ((hVi.sub hV'i).abs)).1 h4
  refine ⟨V', hV'm, ?_⟩
  filter_upwards [hae] with ω hω
  simpa [sub_eq_zero] using hω

end Fiber

/-! ## Cubes and colours -/

section Cubes

variable {d : ℕ}

/-- The cube index `κ(x) = (⌊x_i / ε⌋)_i` of `x ∈ ℝ^d` at side `ε`. -/
def cubeIdx (ε : ℝ) (x : Rd d) : Fin d → ℤ := fun i => ⌊x.ofLp i / ε⌋

/-- The half-open cube `Q_κ = {x : κ(x) = κ} = ε(κ + [0, 1)^d)`. -/
def cube (ε : ℝ) (κ : Fin d → ℤ) : Set (Rd d) := {x | cubeIdx ε x = κ}

theorem measurable_coord (i : Fin d) : Measurable fun x : Rd d => x.ofLp i :=
  ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).measurable

theorem measurable_cubeIdx (ε : ℝ) : Measurable (cubeIdx (d := d) ε) :=
  measurable_pi_iff.2 fun i => ((measurable_coord i).div_const ε).floor

theorem measurableSet_cube (ε : ℝ) (κ : Fin d → ℤ) : MeasurableSet (cube ε κ) :=
  measurable_cubeIdx ε (measurableSet_singleton κ)

theorem mem_cube_iff {ε : ℝ} (hε : 0 < ε) {κ : Fin d → ℤ} {x : Rd d} :
    x ∈ cube ε κ ↔ ∀ i, (κ i : ℝ) * ε ≤ x.ofLp i ∧ x.ofLp i < ((κ i : ℝ) + 1) * ε := by
  simp only [cube, cubeIdx, mem_ofPred_eq, funext_iff, Int.floor_eq_iff, le_div_iff₀ hε, div_lt_iff₀ hε]

theorem mem_cube_cubeIdx (ε : ℝ) (x : Rd d) : x ∈ cube ε (cubeIdx ε x) := rfl

/-- `|Q_κ| = ε^d`. -/
theorem volume_cube {ε : ℝ} (hε : 0 < ε) (κ : Fin d → ℤ) :
    volume (cube ε κ) = ENNReal.ofReal ε ^ d := by
  have e : cube ε κ = (fun x : Rd d => x.ofLp) ⁻¹'
      (univ.pi fun i => Ico ((κ i : ℝ) * ε) (((κ i : ℝ) + 1) * ε)) := by
    ext x
    simp only [mem_cube_iff hε, mem_preimage, Set.mem_pi, mem_univ, mem_Ico, true_imp_iff]
  rw [e, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  have h : ∀ i : Fin d, ENNReal.ofReal (((κ i : ℝ) + 1) * ε - (κ i : ℝ) * ε) = ENNReal.ofReal ε := fun i => by
    congr 1; ring
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Points of distinct cubes of the same colour mod `N` are at distance `≥ ε(N − 1)`. -/
theorem le_dist_of_cube {ε : ℝ} (hε : 0 < ε) {N : ℕ} {κ κ' : Fin d → ℤ} (hne : κ ≠ κ')
    (hc : ∀ i, κ i % (N : ℤ) = κ' i % (N : ℤ)) {x x' : Rd d} (hx : x ∈ cube ε κ) (hx' : x' ∈ cube ε κ') :
    ε * ((N : ℝ) - 1) ≤ dist x x' := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have hdvd : (N : ℤ) ∣ κ' i - κ i := Int.ModEq.dvd (hc i)
  have hx1 := (mem_cube_iff hε).1 hx i
  have hx2 := (mem_cube_iff hε).1 hx' i
  have hdist : |x.ofLp i - x'.ofLp i| ≤ dist x x' := by
    have h := PiLp.dist_apply_le x x' i
    rwa [Real.dist_eq] at h
  rcases lt_or_gt_of_ne hi with h | h
  · have hN : (N : ℤ) ≤ κ' i - κ i := Int.le_of_dvd (by omega) hdvd
    have hN' : (N : ℝ) ≤ (κ' i : ℝ) - κ i := by exact_mod_cast hN
    have h3 : ε * ((N : ℝ) - 1) ≤ x'.ofLp i - x.ofLp i := by nlinarith
    calc ε * ((N : ℝ) - 1) ≤ x'.ofLp i - x.ofLp i := h3
      _ ≤ |x.ofLp i - x'.ofLp i| := by rw [abs_sub_comm]; exact le_abs_self _
      _ ≤ dist x x' := hdist
  · have hdvd' : (N : ℤ) ∣ κ i - κ' i := by
      have h4 := dvd_neg.2 hdvd; rwa [neg_sub] at h4
    have hN : (N : ℤ) ≤ κ i - κ' i := Int.le_of_dvd (by omega) hdvd'
    have hN' : (N : ℝ) ≤ (κ i : ℝ) - κ' i := by exact_mod_cast hN
    have h3 : ε * ((N : ℝ) - 1) ≤ x.ofLp i - x'.ofLp i := by nlinarith
    calc ε * ((N : ℝ) - 1) ≤ x.ofLp i - x'.ofLp i := h3
      _ ≤ |x.ofLp i - x'.ofLp i| := le_abs_self _
      _ ≤ dist x x' := hdist

/-- The `Rε`-thickenings of distinct same-coloured cubes are disjoint when `2R < N − 1`. -/
theorem disjoint_thickening_cube {ε : ℝ} (hε : 0 < ε) {R : ℝ} {N : ℕ} (hRN : 2 * R < (N : ℝ) - 1)
    {κ κ' : Fin d → ℤ} (hne : κ ≠ κ') (hc : ∀ i, κ i % (N : ℤ) = κ' i % (N : ℤ)) :
    Disjoint (Metric.thickening (R * ε) (cube ε κ)) (Metric.thickening (R * ε) (cube ε κ')) := by
  rw [Set.disjoint_left]
  intro y hy hy'
  obtain ⟨x, hx, hyx⟩ := Metric.mem_thickening_iff.1 hy
  obtain ⟨x', hx', hyx'⟩ := Metric.mem_thickening_iff.1 hy'
  have h1 := le_dist_of_cube hε hne hc hx hx'
  have h2 : dist x x' < 2 * R * ε := by
    calc dist x x' ≤ dist x y + dist y x' := dist_triangle _ _ _
      _ < R * ε + R * ε := by rw [dist_comm] at hyx; linarith
      _ = 2 * R * ε := by ring
  nlinarith

/-- A compactly supported function lives on finitely many cubes. -/
theorem exists_finset_cubeIdx {E : Type*} [Zero E] {w : Rd d → E} (hwc : HasCompactSupport w) {ε : ℝ}
    (hε : 0 < ε) : ∃ F : Finset (Fin d → ℤ), ∀ x, w x ≠ 0 → cubeIdx ε x ∈ F := by
  obtain ⟨ρ, hρ⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hwc.isCompact.isBounded
  refine ⟨Fintype.piFinset fun _ => Finset.Icc ⌊-ρ / ε⌋ ⌊ρ / ε⌋, fun x hx => ?_⟩
  have hxb : ‖x‖ ≤ ρ := by
    have h := hρ (subset_tsupport _ hx)
    rwa [Metric.mem_closedBall, dist_zero_right] at h
  rw [Fintype.mem_piFinset]
  intro i
  have hi : |x.ofLp i| ≤ ρ := by
    have h := PiLp.norm_apply_le x i
    rw [Real.norm_eq_abs] at h
    linarith
  rw [Finset.mem_Icc]
  constructor
  · exact Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith [neg_abs_le (x.ofLp i)]) hε.le)
  · exact Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith [le_abs_self (x.ofLp i)]) hε.le)

/-- The cube decomposition of a function supported on the cubes of `F`. -/
theorem sum_indicator_cube {E : Type*} [AddCommMonoid E] {ε : ℝ} {F : Finset (Fin d → ℤ)}
    {g : Rd d → E} (hg : ∀ x, g x ≠ 0 → cubeIdx ε x ∈ F) (x : Rd d) :
    ∑ κ ∈ F, (cube ε κ).indicator g x = g x := by
  by_cases hx : g x = 0
  · rw [hx]
    refine Finset.sum_eq_zero fun κ _ => ?_
    by_cases h : x ∈ cube ε κ
    · rw [indicator_of_mem h, hx]
    · rw [indicator_of_notMem h]
  · rw [Finset.sum_eq_single (cubeIdx ε x)]
    · rw [indicator_of_mem (mem_cube_cubeIdx ε x)]
    · intro κ _ hκ
      exact indicator_of_notMem (fun h => hκ h.symm) _
    · intro h
      exact absurd (hg x hx) h

end Cubes

/-! ## Moment conversions and Hölder on a set -/

section Moments

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Hölder on a finite measure**: `(∫⁻ f)^p ≤ μ(univ)^{p-1} ∫⁻ f^p` (`p > 1`). -/
theorem lintegral_rpow_le {p : ℝ} (hp : 1 < p) {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) :
    (∫⁻ a, f a ∂μ) ^ p ≤ μ univ ^ (p - 1) * ∫⁻ a, f a ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have hpq := Real.HolderConjugate.conjExponent hp
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at h
  calc (∫⁻ a, f a ∂μ) ^ p ≤ ((∫⁻ a, f a ^ p ∂μ) ^ (1 / p) * μ univ ^ (1 / p.conjExponent)) ^ p :=
        ENNReal.rpow_le_rpow h hp0.le
    _ = (∫⁻ a, f a ^ p ∂μ) * μ univ ^ (p - 1) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        congr 2
        · rw [one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
        · rw [Real.conjExponent]
          field_simp
    _ = μ univ ^ (p - 1) * ∫⁻ a, f a ^ p ∂μ := mul_comm _ _

theorem integral_abs_rpow_eq_toReal {f : α → ℝ} {p : ℝ} (hp : 0 ≤ p) (hf : AEStronglyMeasurable f μ) :
    ∫ a, |f a| ^ p ∂μ = (∫⁻ a, ‖f a‖ₑ ^ p ∂μ).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun a => Real.rpow_nonneg (abs_nonneg _) _)
    ((hf.aemeasurable.abs.pow_const p).aestronglyMeasurable)]
  congr 1
  refine lintegral_congr fun a => ?_
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp]

theorem ofReal_integral_abs_rpow {f : α → ℝ} {p : ℝ} (hp : 0 ≤ p)
    (hf : Integrable (fun a => |f a| ^ p) μ) :
    ENNReal.ofReal (∫ a, |f a| ^ p ∂μ) = ∫⁻ a, ‖f a‖ₑ ^ p ∂μ := by
  rw [ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall fun a => Real.rpow_nonneg (abs_nonneg _) _)]
  refine lintegral_congr fun a => ?_
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp]

/-- `|u| ≤ 1 + |u|^p` (`p ≥ 1`). -/
theorem abs_le_one_add_rpow {p : ℝ} (hp : 1 ≤ p) (u : ℝ) : |u| ≤ 1 + |u| ^ p := by
  have h0 : 0 ≤ |u| ^ p := Real.rpow_nonneg (abs_nonneg _) _
  rcases le_total |u| 1 with h | h
  · linarith
  · have : |u| ^ (1 : ℝ) ≤ |u| ^ p := Real.rpow_le_rpow_of_exponent_le h hp
    rw [Real.rpow_one] at this
    linarith

end Moments

/-! ## Completeness of `𝓕_t` -/

section Complete

-- the sub-σ-algebra `m` is bound before the ambient instance, so that instance resolution picks the ambient one
variable {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {W : WN d → Ω → ℝ}

/-- `𝓕_t` contains every `P`-null set. -/
theorem measurableSet_filt_of_null {t : ℝ} {N : Set Ω} (hN : MeasurableSet N) (hN0 : P N = 0) :
    MeasurableSet[filt P W t] N :=
  ⟨hN, ∅, @MeasurableSet.empty Ω (MinkowskiContent.Field.filt0 W t), by rw [ae_eq_empty]; exact hN0⟩

/-- **A.e. measurability upgrades** for σ-algebras containing `𝓕_t` (which is complete): if `V` is measurable and
a.e. equal to a `(𝓕_t ⊔ m)`-measurable `V'`, then `V` is `(𝓕_t ⊔ m)`-measurable (blueprint F6 (c) asks "`U_x` a.e.
`𝓕_t ∨ 𝒢_t(B(x, Re^{-t}))`-measurable"; this turns it into the hypothesis of `integral_abs_integral_rpow_le`). -/
theorem measurable_filt_sup_of_ae_eq {t : ℝ} (hm : m ≤ mΩ) {V V' : Ω → ℝ}
    (hV : Measurable V) (hV' : Measurable[filt P W t ⊔ m] V') (hVV' : V =ᵐ[P] V') :
    Measurable[filt P W t ⊔ m] V := by
  have hle : filt P W t ⊔ m ≤ mΩ := sup_le (MinkowskiContent.Field.filt_le t) hm
  intro B hB
  have h1 : MeasurableSet (V ⁻¹' B) := hV hB
  have h2 : MeasurableSet[filt P W t ⊔ m] (V' ⁻¹' B) := hV' hB
  have h2' : MeasurableSet (V' ⁻¹' B) := hle _ h2
  have hae : V ⁻¹' B =ᵐ[P] V' ⁻¹' B := hVV'.preimage B
  have hN1 : P (V ⁻¹' B \ V' ⁻¹' B) = 0 := by
    rw [ae_eq_set] at hae; exact hae.1
  have hN2 : P (V' ⁻¹' B \ V ⁻¹' B) = 0 := by
    rw [ae_eq_set] at hae; exact hae.2
  have e : V ⁻¹' B = (V' ⁻¹' B ∪ (V ⁻¹' B \ V' ⁻¹' B)) \ (V' ⁻¹' B \ V ⁻¹' B) := by
    ext ω; simp only [Set.mem_sdiff, mem_union, mem_preimage]; tauto
  rw [e]
  refine (h2.union ?_).diff ?_
  · exact le_sup_left (a := filt P W t) (b := m) _ (measurableSet_filt_of_null (h1.diff h2') hN1)
  · exact le_sup_left (a := filt P W t) (b := m) _ (measurableSet_filt_of_null (h2'.diff h1) hN2)

end Complete

/-! ## F6 (c) -/

section Main

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- `E|U| ≤ 1 + E|U|^p` (`p ≥ 1`, probability space). -/
theorem integral_abs_le_one_add [IsProbabilityMeasure P] {f : Ω → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hf : MemLp f (ENNReal.ofReal p) P) : ∫ ω, |f ω| ∂P ≤ 1 + ∫ ω, |f ω| ^ p ∂P := by
  have hp0 : 0 < p := by linarith
  have h1 : Integrable f P := hf.integrable (by simpa using hp)
  have h2 := integrable_abs_rpow hp0 hf
  calc ∫ ω, |f ω| ∂P ≤ ∫ ω, (1 + |f ω| ^ p) ∂P :=
        integral_mono h1.abs ((integrable_const 1).add h2) fun ω => abs_le_one_add_rpow hp (f ω)
    _ = 1 + ∫ ω, |f ω| ^ p ∂P := by
        rw [integral_add (integrable_const 1) h2, integral_const, probReal_univ, one_smul]

/-- Joint integrability of `(x, ω) ↦ g(x) U_x(ω)` for integrable `g` and `E|U_x|^p ≤ K`. -/
theorem integrable_prod_mul [IsProbabilityMeasure P] {U : Rd d → Ω → ℝ}
    (hUm : Measurable (Function.uncurry U)) {p : ℝ} (hp1 : 1 < p)
    (hUp : ∀ x, MemLp (U x) (ENNReal.ofReal p) P) {K : ℝ} (hUK : ∀ x, ∫ ω, |U x ω| ^ p ∂P ≤ K)
    {g : Rd d → ℝ} (hgm : Measurable g) (hg : Integrable g) :
    Integrable (fun q : Rd d × Ω => g q.1 * U q.1 q.2) ((volume : Measure (Rd d)).prod P) := by
  have hm : Measurable fun q : Rd d × Ω => g q.1 * U q.1 q.2 := (hgm.comp measurable_fst).mul hUm
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun x => ((hUp x).integrable (by simpa using hp1.le)).const_mul (g x), ?_⟩
  refine (hg.abs.mul_const (1 + K)).mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact (hm.norm.stronglyMeasurable.integral_prod_right' (ν := P)).aestronglyMeasurable
  · simp only [Real.norm_eq_abs, abs_mul]
    rw [abs_of_nonneg (integral_nonneg fun ω => mul_nonneg (abs_nonneg _) (abs_nonneg _)),
      integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((integral_abs_le_one_add hp1.le (hUp x)).trans (by linarith [hUK x]))
      (abs_nonneg _)

/-- **Hölder on one cube** (`[0, ∞]` form): `E|∫_{Q_κ} w U_x dx|^p ≤ |Q_κ|^{p-1} ∫_{Q_κ} |w|^p E|U_x|^p`,
`|Q_κ| = ε^d`. -/
theorem lintegral_enorm_cube_rpow_le [SFinite P] {ε : ℝ} (hε : 0 < ε) (κ : Fin d → ℤ) {p : ℝ} (hp1 : 1 < p)
    {U : Rd d → Ω → ℝ} (hUm : Measurable (Function.uncurry U)) {w : Rd d → ℝ} (hwm : Measurable w) :
    ∫⁻ ω, ‖∫ x, (cube ε κ).indicator w x * U x ω‖ₑ ^ p ∂P ≤
      (ENNReal.ofReal ε ^ d) ^ (p - 1) * ∫⁻ x in cube ε κ, ‖w x‖ₑ ^ p * ∫⁻ ω, ‖U x ω‖ₑ ^ p ∂P := by
  have hp0 : 0 < p := by linarith
  have hQ : MeasurableSet (cube ε κ) := measurableSet_cube ε κ
  have hG : Measurable fun q : Rd d × Ω => ‖w q.1 * U q.1 q.2‖ₑ ^ p :=
    (((hwm.comp measurable_fst).mul hUm).enorm).pow_const p
  have hpt : ∀ ω, ‖∫ x, (cube ε κ).indicator w x * U x ω‖ₑ ^ p ≤
      (ENNReal.ofReal ε ^ d) ^ (p - 1) * ∫⁻ x in cube ε κ, ‖w x * U x ω‖ₑ ^ p := by
    intro ω
    have h1 : ‖∫ x, (cube ε κ).indicator w x * U x ω‖ₑ ≤ ∫⁻ x in cube ε κ, ‖w x * U x ω‖ₑ := by
      refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
      rw [← lintegral_indicator hQ]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ cube ε κ
      · rw [indicator_of_mem hx, indicator_of_mem hx]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul, enorm_zero]
    have h2 := lintegral_rpow_le (μ := volume.restrict (cube ε κ)) hp1
      (f := fun x => ‖w x * U x ω‖ₑ)
      ((hwm.mul (hUm.comp (measurable_id.prodMk measurable_const))).enorm.aemeasurable)
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, volume_cube hε κ] at h2
    exact (ENNReal.rpow_le_rpow h1 hp0.le).trans h2
  calc ∫⁻ ω, ‖∫ x, (cube ε κ).indicator w x * U x ω‖ₑ ^ p ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal ε ^ d) ^ (p - 1) * (∫⁻ x in cube ε κ, ‖w x * U x ω‖ₑ ^ p) ∂P :=
        lintegral_mono hpt
    _ = (ENNReal.ofReal ε ^ d) ^ (p - 1) * ∫⁻ ω, (∫⁻ x in cube ε κ, ‖w x * U x ω‖ₑ ^ p) ∂P := by
        rw [lintegral_const_mul _ (hG.lintegral_prod_left' (μ := volume.restrict (cube ε κ)))]
    _ = (ENNReal.ofReal ε ^ d) ^ (p - 1) * ∫⁻ x in cube ε κ, ∫⁻ ω, ‖w x * U x ω‖ₑ ^ p ∂P := by
        rw [lintegral_lintegral_swap (f := fun ω x => ‖w x * U x ω‖ₑ ^ p)
          (hG.comp measurable_swap).aemeasurable]
    _ = (ENNReal.ofReal ε ^ d) ^ (p - 1) * ∫⁻ x in cube ε κ, ‖w x‖ₑ ^ p * ∫⁻ ω, ‖U x ω‖ₑ ^ p ∂P := by
        congr 1
        refine lintegral_congr fun x => ?_
        rw [← lintegral_const_mul (f := fun ω => ‖U x ω‖ₑ ^ p) _
          ((hUm.comp (measurable_const.prodMk measurable_id)).enorm.pow_const p)]
        refine lintegral_congr fun ω => ?_
        rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]

/-- The number of colours per coordinate: `N = 2⌈R⌉ + 2`. -/
def colourN (R : ℝ) : ℕ := 2 * ⌈R⌉₊ + 2

theorem two_mul_lt_colourN (R : ℝ) : 2 * R < (colourN R : ℝ) - 1 := by
  have h := Nat.le_ceil R
  simp only [colourN]
  push_cast
  linarith

/-- The constant of F6 (c): `C(d, p, R) = (N^d)^{p-1} C_p`, `N = 2⌈R⌉ + 2`. -/
def spatialConst (d : ℕ) (p R : ℝ) : ℝ := ((colourN R : ℝ) ^ d) ^ (p - 1) * vbeConst p

/-- At most `N^d` colours `κ ↦ κ mod N`. -/
theorem card_image_mod_le (F : Finset (Fin d → ℤ)) (N : ℕ) (hN : 0 < N) :
    (F.image fun κ i => κ i % (N : ℤ)).card ≤ N ^ d := by
  have hsub : (F.image fun κ i => κ i % (N : ℤ)) ⊆ Fintype.piFinset fun _ : Fin d => Finset.Ico (0 : ℤ) N := by
    intro c hc
    obtain ⟨κ, -, rfl⟩ := Finset.mem_image.1 hc
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Ico]
    exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Ico, sub_zero,
    Int.toNat_natCast]

/-- **F6 (c), the spatial `p`-th moment bound** (blueprint C, F6 (c)): for `1 < p ≤ 2`, every `R` and `t`, every
jointly measurable `(U_x)` with `U_x` measurable for `𝓕_t ∨ 𝒢_t(B(x, R e^{-t}))`, `U_x ∈ L^p`, `E|U_x|^p ≤ K` and
`E[U_x 1_A] = 0` for `A ∈ 𝓕_t`, and every Borel `w` with compact support and `|w| ≤ C_w`:
`E|∫ w(x) U_x dx|^p ≤ C(d, p, R) e^{-d(p-1)t} ∫ |w(x)|^p E|U_x|^p dx`. -/
theorem integral_abs_integral_rpow_le (hW : IsWhiteNoise P W) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (R t : ℝ) {U : Rd d → Ω → ℝ} (hUm : Measurable (Function.uncurry U))
    (hUσ : ∀ x, Measurable[filt P W t ⊔ wnsSigma P W (Metric.ball x (R * Real.exp (-t))) (Real.exp (-t))]
      (U x))
    (hUp : ∀ x, MemLp (U x) (ENNReal.ofReal p) P) {K : ℝ} (hUK : ∀ x, ∫ ω, |U x ω| ^ p ∂P ≤ K)
    (hcent : ∀ x A, MeasurableSet[filt P W t] A → ∫ ω in A, U x ω ∂P = 0)
    {w : Rd d → ℝ} (hwm : Measurable w) (hwc : HasCompactSupport w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw) :
    ∫ ω, |∫ x, w x * U x ω| ^ p ∂P ≤
      spatialConst d p R * Real.exp (-(d * (p - 1) * t)) * ∫ x, |w x| ^ p * ∫ ω, |U x ω| ^ p ∂P := by
  have := hW.isProbabilityMeasure
  have hp0 : 0 < p := by linarith
  have hε : 0 < Real.exp (-t) := Real.exp_pos _
  have hRN : 2 * R < (colourN R : ℝ) - 1 := two_mul_lt_colourN R
  have hN0 : 0 < colourN R := by simp [colourN]
  obtain ⟨F, hF⟩ := exists_finset_cubeIdx hwc hε
  have hCw0 : 0 ≤ Cw := (abs_nonneg _).trans (hCw 0)
  have hK0 : 0 ≤ K := (integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _).trans (hUK 0)
  -- integrability of `w`
  have hwi : Integrable w := by
    rw [← integrableOn_iff_integrable_of_support_subset (subset_tsupport w)]
    exact IntegrableOn.of_bound hwc.isCompact.measure_lt_top hwm.aestronglyMeasurable Cw
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hCw x)
  -- the moment function `g(x) = |w(x)|^p E|U_x|^p`
  have hEUm : Measurable fun x => ∫ ω, |U x ω| ^ p ∂P :=
    ((hUm.abs.pow_const p).stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have hgm : Measurable fun x => |w x| ^ p * ∫ ω, |U x ω| ^ p ∂P := (hwm.abs.pow_const p).mul hEUm
  have hgb : ∀ x, |(|w x| ^ p * ∫ ω, |U x ω| ^ p ∂P)| ≤ Cw ^ p * K := fun x => by
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _))]
    exact mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) (hCw x) hp0.le) (hUK x)
      (integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hCw0 _)
  have hgsupp : ∀ x, |w x| ^ p * ∫ ω, |U x ω| ^ p ∂P ≠ 0 → cubeIdx (Real.exp (-t)) x ∈ F := by
    intro x hx
    refine hF x fun hw0 => hx ?_
    rw [hw0, abs_zero, Real.zero_rpow hp0.ne', zero_mul]
  have hgi : Integrable fun x => |w x| ^ p * ∫ ω, |U x ω| ^ p ∂P := by
    have hsupp : Function.support (fun x => |w x| ^ p * ∫ ω, |U x ω| ^ p ∂P) ⊆ tsupport w := by
      intro x hx
      refine subset_tsupport w fun hw0 => hx ?_
      simp only [hw0, abs_zero, Real.zero_rpow hp0.ne', zero_mul]
    rw [← integrableOn_iff_integrable_of_support_subset hsupp]
    exact IntegrableOn.of_bound hwc.isCompact.measure_lt_top hgm.aestronglyMeasurable (Cw ^ p * K)
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hgb x)
  -- the cube pieces `X_κ = ∫_{Q_κ} w U_x dx`
  set ε : ℝ := Real.exp (-t) with hεdef
  set X : (Fin d → ℤ) → Ω → ℝ := fun κ ω => ∫ x, (cube ε κ).indicator w x * U x ω with hXdef
  have hXi : ∀ κ, Integrable (fun q : Rd d × Ω => (cube ε κ).indicator w q.1 * U q.1 q.2)
      ((volume : Measure (Rd d)).prod P) := fun κ =>
    integrable_prod_mul hUm hp1 hUp hUK (hwm.indicator (measurableSet_cube ε κ))
      (hwi.indicator (measurableSet_cube ε κ))
  have hXmeas : ∀ κ, Measurable (X κ) := fun κ =>
    ((((hwm.indicator (measurableSet_cube ε κ)).comp measurable_fst).mul hUm).stronglyMeasurable.integral_prod_left'
      (μ := (volume : Measure (Rd d)))).measurable
  -- per-cube moment bound
  set RHS : (Fin d → ℤ) → ℝ := fun κ => ∫ x in cube ε κ, |w x| ^ p * ∫ ω, |U x ω| ^ p ∂P with hRHS
  have hεpow : (ENNReal.ofReal ε ^ d) ^ (p - 1) = ENNReal.ofReal (ε ^ ((d : ℝ) * (p - 1))) := by
    rw [← ENNReal.ofReal_pow hε.le, ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hε.le _) (by linarith),
      ← Real.rpow_natCast, ← Real.rpow_mul hε.le]
  have hRHSE : ∀ κ, ∫⁻ x in cube ε κ, ‖w x‖ₑ ^ p * ∫⁻ ω, ‖U x ω‖ₑ ^ p ∂P = ENNReal.ofReal (RHS κ) := by
    intro κ
    rw [hRHS, ofReal_integral_eq_lintegral_ofReal hgi.integrableOn
      (Eventually.of_forall fun x => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _))]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _),
      ofReal_integral_abs_rpow hp0.le (integrable_abs_rpow hp0 (hUp x)), Real.enorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  have hXb : ∀ κ, ∫⁻ ω, ‖X κ ω‖ₑ ^ p ∂P ≤ ENNReal.ofReal (ε ^ ((d : ℝ) * (p - 1)) * RHS κ) := by
    intro κ
    have h := lintegral_enorm_cube_rpow_le (P := P) hε κ hp1 hUm hwm
    rw [hεpow, hRHSE κ, ← ENNReal.ofReal_mul (Real.rpow_nonneg hε.le _)] at h
    exact h
  have hXmem : ∀ κ, MemLp (X κ) (ENNReal.ofReal p) P := by
    intro κ
    refine ⟨(hXmeas κ).aestronglyMeasurable, ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simpa using hp0) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
    exact (hXb κ).trans_lt ENNReal.ofReal_lt_top
  have hXreal : ∀ κ, ∫ ω, |X κ ω| ^ p ∂P ≤ ε ^ ((d : ℝ) * (p - 1)) * RHS κ := by
    intro κ
    have hR0 : 0 ≤ RHS κ := setIntegral_nonneg (measurableSet_cube ε κ) fun x _ =>
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _)
    rw [integral_abs_rpow_eq_toReal hp0.le (hXmeas κ).aestronglyMeasurable]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hXb κ)).trans (le_of_eq ?_)
    exact ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hε.le _) hR0)
  -- measurability of the cube pieces for the local σ-algebras (fibre lemma)
  have hXm : ∀ κ, AEStronglyMeasurable[filt P W t ⊔
      wnsSigma P W (Metric.thickening (R * ε) (cube ε κ)) ε] (X κ) P := by
    intro κ
    have hle : filt P W t ⊔ wnsSigma P W (Metric.thickening (R * ε) (cube ε κ)) ε ≤ mΩ :=
      sup_le (MinkowskiContent.Field.filt_le t) (HigherDimLQGMetric.wnsComplete_le _ P)
    refine aestronglyMeasurable_integral_of_fiber (ν := (volume : Measure (Rd d))) hle
      (F := fun x ω => (cube ε κ).indicator w x * U x ω)
      (((hwm.indicator (measurableSet_cube ε κ)).comp measurable_fst).mul hUm) (hXi κ) fun x => ?_
    by_cases hx : x ∈ cube ε κ
    · simp only [indicator_of_mem hx]
      refine ((hUσ x).mono (sup_le_sup_left (MinkowskiContent.Field.wnsSigma_mono
        (Metric.ball_subset_thickening hx _) _) _) le_rfl).stronglyMeasurable.const_mul (w x)
    · simp only [indicator_of_notMem hx, zero_mul]
      exact stronglyMeasurable_const
  -- centring of the cube pieces
  have hXc : ∀ κ A, MeasurableSet[filt P W t] A → ∫ ω in A, X κ ω ∂P = 0 := by
    intro κ A hA
    have e : (volume : Measure (Rd d)).prod (P.restrict A) =
        ((volume : Measure (Rd d)).prod P).restrict (univ ×ˢ A) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    have hint : Integrable (Function.uncurry fun x ω => (cube ε κ).indicator w x * U x ω)
        ((volume : Measure (Rd d)).prod (P.restrict A)) := by
      rw [e]; exact (hXi κ).restrict
    calc ∫ ω in A, X κ ω ∂P = ∫ x, ∫ ω in A, (cube ε κ).indicator w x * U x ω ∂P :=
          (integral_integral_swap hint).symm
      _ = ∫ x, (cube ε κ).indicator w x * ∫ ω in A, U x ω ∂P := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only
          rw [integral_const_mul]
      _ = 0 := by simp [hcent _ A hA]
  -- colours
  set N : ℕ := colourN R with hNdef
  set col : (Fin d → ℤ) → (Fin d → ℤ) := fun κ i => κ i % (N : ℤ) with hcol
  set Cs : Finset (Fin d → ℤ) := F.image col with hCs
  -- per colour: the conditional von Bahr–Esseen inequality
  have hcolour : ∀ c, ∫ ω, |∑ κ ∈ F with col κ = c, X κ ω| ^ p ∂P ≤
      vbeConst p * ∑ κ ∈ F with col κ = c, ∫ ω, |X κ ω| ^ p ∂P := by
    intro c
    have hS : Pairwise fun i j : {κ : Fin d → ℤ // col κ = c} =>
        Disjoint (Metric.thickening (R * ε) (cube ε i.1)) (Metric.thickening (R * ε) (cube ε j.1)) := by
      intro i j hij
      refine disjoint_thickening_cube hε hRN (fun h => hij (Subtype.ext h)) fun l => ?_
      have h1 := congrFun i.2 l
      have h2 := congrFun j.2 l
      simp only [hcol] at h1 h2
      rw [h1, h2]
    have hind := MinkowskiContent.Field.iIndep_wnsSigma_filt hW hS t
    have hle : ∀ k : Option {κ : Fin d → ℤ // col κ = c}, (Option.elim k (filt P W t) fun i =>
        wnsSigma P W (Metric.thickening (R * ε) (cube ε i.1)) (Real.exp (-t))) ≤ mΩ := by
      rintro (_ | i)
      · exact MinkowskiContent.Field.filt_le t
      · exact HigherDimLQGMetric.wnsComplete_le _ P
    have h := integral_abs_sum_rpow_le hp1 hp2 hle hind (F.subtype fun κ => col κ = c)
      (X := fun i => X i.1) (fun i _ => hXm i.1) (fun i _ => hXmem i.1) (fun i _ => hXc i.1)
    have e1 : ∀ ω, ∑ i ∈ F.subtype (fun κ => col κ = c), X i.1 ω = ∑ κ ∈ F with col κ = c, X κ ω :=
      fun ω => Finset.sum_subtype_eq_sum_filter (fun κ => X κ ω)
    have e2 : ∑ i ∈ F.subtype (fun κ => col κ = c), ∫ ω, |X i.1 ω| ^ p ∂P =
        ∑ κ ∈ F with col κ = c, ∫ ω, |X κ ω| ^ p ∂P :=
      Finset.sum_subtype_eq_sum_filter (fun κ => ∫ ω, |X κ ω| ^ p ∂P)
    simp only [e1, e2] at h
    exact h
  -- the decomposition into cubes and colours
  have hdec : ∀ᵐ ω ∂P, ∫ x, w x * U x ω = ∑ c ∈ Cs, ∑ κ ∈ F with col κ = c, X κ ω := by
    have hWU := integrable_prod_mul hUm hp1 hUp hUK hwm hwi
    filter_upwards [hWU.prod_left_ae] with ω hω
    rw [Finset.sum_fiberwise_of_maps_to (fun κ hκ => Finset.mem_image_of_mem col hκ)]
    have e : (fun x => w x * U x ω) = fun x => ∑ κ ∈ F, (cube ε κ).indicator w x * U x ω := by
      funext x
      rw [← Finset.sum_mul, sum_indicator_cube hF x]
    rw [e, integral_finsetSum _ fun κ _ => ?_]
    refine (hω.indicator (measurableSet_cube ε κ)).congr (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ cube ε κ
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, zero_mul]
  -- assembly
  have hSc : ∀ c, MemLp (fun ω => ∑ κ ∈ F with col κ = c, X κ ω) (ENNReal.ofReal p) P := fun c =>
    memLp_finsetSum _ (f := X) fun κ _ => hXmem κ
  have hCsN : (Cs.card : ℝ) ^ (p - 1) ≤ ((N : ℝ) ^ d) ^ (p - 1) := by
    refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by linarith)
    exact_mod_cast card_image_mod_le F N hN0
  have hRHS0 : ∀ κ, 0 ≤ RHS κ := fun κ => setIntegral_nonneg (measurableSet_cube ε κ) fun x _ =>
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _)
  have hsumg : ∑ κ ∈ F, RHS κ = ∫ x, |w x| ^ p * ∫ ω, |U x ω| ^ p ∂P := by
    calc ∑ κ ∈ F, RHS κ
        = ∑ κ ∈ F, ∫ x, (cube ε κ).indicator (fun x => |w x| ^ p * ∫ ω, |U x ω| ^ p ∂P) x := by
          refine Finset.sum_congr rfl fun κ _ => ?_
          rw [hRHS, integral_indicator (measurableSet_cube ε κ)]
      _ = ∫ x, ∑ κ ∈ F, (cube ε κ).indicator (fun x => |w x| ^ p * ∫ ω, |U x ω| ^ p ∂P) x :=
          (integral_finsetSum _ fun κ _ => hgi.indicator (measurableSet_cube ε κ)).symm
      _ = ∫ x, |w x| ^ p * ∫ ω, |U x ω| ^ p ∂P :=
          integral_congr_ae (Eventually.of_forall fun x => sum_indicator_cube hgsupp x)
  have hexp : ε ^ ((d : ℝ) * (p - 1)) = Real.exp (-(d * (p - 1) * t)) := by
    rw [hεdef, ← Real.exp_mul]; ring_nf
  have hvbe : 0 ≤ vbeConst p := zero_le_one.trans (one_le_vbeConst hp0.le)
  have hεp : 0 ≤ ε ^ ((d : ℝ) * (p - 1)) := Real.rpow_nonneg hε.le _
  calc ∫ ω, |∫ x, w x * U x ω| ^ p ∂P
      = ∫ ω, |∑ c ∈ Cs, ∑ κ ∈ F with col κ = c, X κ ω| ^ p ∂P :=
        integral_congr_ae (hdec.mono fun ω h => by simp only [h])
    _ ≤ ∫ ω, (Cs.card : ℝ) ^ (p - 1) * ∑ c ∈ Cs, |∑ κ ∈ F with col κ = c, X κ ω| ^ p ∂P := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun ω => Real.rpow_nonneg (abs_nonneg _) _)
          ((integrable_finsetSum _ fun c _ => integrable_abs_rpow hp0 (hSc c)).const_mul _)
          (Eventually.of_forall fun ω => ?_)
        calc |∑ c ∈ Cs, ∑ κ ∈ F with col κ = c, X κ ω| ^ p
            ≤ (∑ c ∈ Cs, |∑ κ ∈ F with col κ = c, X κ ω|) ^ p :=
              Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) hp0.le
          _ ≤ (Cs.card : ℝ) ^ (p - 1) * ∑ c ∈ Cs, |∑ κ ∈ F with col κ = c, X κ ω| ^ p :=
              Real.rpow_sum_le_const_mul_sum_rpow _ _ hp1.le
    _ = (Cs.card : ℝ) ^ (p - 1) * ∑ c ∈ Cs, ∫ ω, |∑ κ ∈ F with col κ = c, X κ ω| ^ p ∂P := by
        rw [integral_const_mul, integral_finsetSum _ fun c _ => integrable_abs_rpow hp0 (hSc c)]
    _ ≤ (Cs.card : ℝ) ^ (p - 1) * ∑ c ∈ Cs, vbeConst p *
          ∑ κ ∈ F with col κ = c, ε ^ ((d : ℝ) * (p - 1)) * RHS κ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        exact (hcolour c).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun κ _ => hXreal κ) hvbe)
    _ = (Cs.card : ℝ) ^ (p - 1) * vbeConst p * ε ^ ((d : ℝ) * (p - 1)) * ∑ κ ∈ F, RHS κ := by
        rw [← Finset.sum_fiberwise_of_maps_to (fun κ hκ => Finset.mem_image_of_mem col hκ) RHS]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun κ _ => ?_
        ring
    _ ≤ ((N : ℝ) ^ d) ^ (p - 1) * vbeConst p * ε ^ ((d : ℝ) * (p - 1)) * ∑ κ ∈ F, RHS κ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCsN hvbe) hεp)
          (Finset.sum_nonneg fun κ _ => hRHS0 κ)
    _ = spatialConst d p R * Real.exp (-(d * (p - 1) * t)) * ∫ x, |w x| ^ p * ∫ ω, |U x ω| ^ p ∂P := by
        rw [hsumg, hexp, spatialConst]

end Main

end MinkowskiContent.Filtration
