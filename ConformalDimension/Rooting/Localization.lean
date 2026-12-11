import ConformalDimension.Rooting.RFieldShift

/-!
# The unrooted localization events `A_T(x)` (blueprint C §C.7.3.3; packet PC7a item 3)

* `sphDist M x ρ = M(x, ∂B^E(x, ρ)) = inf_{|y − x| = ρ} M(x, y)` for a continuous metric `M : ContMetric d`: jointly
  continuous in `(M, x)` (`continuous_sphDist`), positive for `ρ > 0` (`sphDist_pos`), Borel in `(g, x)` for a measurable
  metric assignment `D` (`measurable_sphDist_comp`).
* **`locSet D ξ γ a Q T ρ`**: the localization event as a Borel set of the inputs `((g, (f, z)), x)` of the rooting
  identity `lintegral_canonGMC_rooted_coarse`:
  `jF ξ Q f x ∈ [T⁻¹, T]`, `|kappaF γ a g z x| ≤ T`, `3/T ≤ sphDist (D g) x ρ` (`measurableSet_locSet`).
  At the unrooted inputs `(h̄, (H, Z))` it is `A_T(x) = {J_X(x) ∈ [T⁻¹, T], |κ_x| ≤ T, D(h̄)(x, ∂B^E(x, ρ)) ≥ 3/T}`
  (`mem_locSet_iff`), jointly measurable in `(ω, x)` (`measurableSet_locEvent`).
* **`ae_exists_locSet`**: almost surely, for every compact `K` and every `ρ > 0` there is `T ∈ ℕ`, `T ≥ 1`, with
  `x ∈ A_T(x)` for all `x ∈ K` (`J_X` continuous and positive (PC1), `κ_x` continuous, `D(h̄)(x, ∂B(x, ρ))` continuous and
  positive; compactness).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal RealInnerProductSpace

namespace ConformalDimension.Rooting

open HigherDimLQGMetric LBMHigherDim ConformalDimension.Chaos ConformalDimension.Field
open HigherDimLFPP (Rd WN IsWhiteNoise)

variable {d : ℕ}

/-! ### The distance to a Euclidean sphere -/

/-- `M(x, ∂B^E(x, ρ)) = inf_{|y − x| = ρ} M(x, y)`. -/
def sphDist (M : ContMetric d) (x : Rd d) (ρ : ℝ) : ℝ := sInf ((fun y => M.1 (x, y)) '' sphere x ρ)

/-- The sphere around `x` is the translate of the sphere around `0`. -/
theorem sphDist_eq (M : ContMetric d) (x : Rd d) (ρ : ℝ) :
    sphDist M x ρ = sInf ((fun u => M.1 (x, x + u)) '' sphere (0 : Rd d) ρ) := by
  rw [sphDist]
  congr 1
  ext r
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y - x, ?_, by simp only [add_sub_cancel]⟩
    rw [mem_sphere, dist_zero_right, ← dist_eq_norm]; exact hy
  · rintro ⟨u, hu, rfl⟩
    refine ⟨x + u, ?_, rfl⟩
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, ← dist_zero_right]; exact hu

/-- Joint continuity of `(M, (x, u)) ↦ M(x, x + u)`. -/
theorem continuous_metric_shift :
    Continuous fun q : (ContMetric d × Rd d) × Rd d => q.1.1.1 (q.1.2, q.1.2 + q.2) := by
  have hev : Continuous fun p : ContMetric d × (Rd d × Rd d) => p.1.1 p.2 :=
    continuous_eval.comp (continuous_subtype_val.prodMap continuous_id)
  exact hev.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk (continuous_fst.snd.add continuous_snd)))

/-- `(M, x) ↦ M(x, ∂B^E(x, ρ))` is jointly continuous. -/
theorem continuous_sphDist (ρ : ℝ) : Continuous fun p : ContMetric d × Rd d => sphDist p.1 p.2 ρ := by
  have h := (isCompact_sphere (0 : Rd d) ρ).continuous_sInf
    (f := fun (p : ContMetric d × Rd d) (u : Rd d) => p.1.1 (p.2, p.2 + u)) continuous_metric_shift
  refine h.congr fun p => ?_
  rw [sphDist_eq]

theorem continuous_sphDist_right (M : ContMetric d) (ρ : ℝ) : Continuous fun x => sphDist M x ρ := by
  have h := (continuous_sphDist (d := d) ρ).comp' (continuous_const (y := M) |>.prodMk continuous_id)
  exact h

/-- `M(x, ∂B^E(x, ρ)) > 0` for `ρ > 0` (`d ≥ 1`). -/
theorem sphDist_pos [NeZero d] (M : ContMetric d) (x : Rd d) {ρ : ℝ} (hρ : 0 < ρ) : 0 < sphDist M x ρ := by
  have hne : (sphere x ρ).Nonempty := NormedSpace.sphere_nonempty.2 hρ.le
  have hc : IsCompact ((fun y => M.1 (x, y)) '' sphere x ρ) :=
    (isCompact_sphere x ρ).image ((M.1.continuous).comp (continuous_const.prodMk continuous_id))
  obtain ⟨y, hy, hyv⟩ := hc.sInf_mem (hne.image _)
  rw [sphDist, ← hyv]
  have h0 : 0 ≤ M.1 (x, y) := by
    have h1 := M.2.triangle x y x
    rw [M.2.self_eq_zero, M.2.symm y x] at h1
    linarith
  refine lt_of_le_of_ne h0 fun h => ?_
  have hxy : x = y := M.eq_of_apply_eq_zero h.symm
  rw [mem_sphere, ← hxy, dist_self] at hy
  exact hρ.ne' hy.symm

/-- `(g, x) ↦ D(g)(x, ∂B^E(x, ρ))` is Borel for a measurable metric assignment `D`. -/
theorem measurable_sphDist_left (x : Rd d) (ρ : ℝ) : Measurable fun M : ContMetric d => sphDist M x ρ := by
  have h := (continuous_sphDist (d := d) ρ).comp' (continuous_id.prodMk (continuous_const (y := x)))
  exact h.measurable

theorem measurable_sphDist_comp {D : DistRd d → ContMetric d} (hD : Measurable D) (ρ : ℝ) :
    Measurable fun q : DistRd d × Rd d => sphDist (D q.1) q.2 ρ := by
  have hm : ∀ x : Rd d, Measurable fun g : DistRd d => sphDist (D g) x ρ := fun x => by
    have h := (measurable_sphDist_left x ρ).comp hD
    exact h
  have h := measurable_uncurry_of_continuous_of_measurable (u := fun (x : Rd d) (g : DistRd d) => sphDist (D g) x ρ)
    (fun g => continuous_sphDist_right (D g) ρ) hm
  have h2 := h.comp (measurable_swap (α := DistRd d) (β := Rd d))
  exact h2

/-! ### The localization events -/

/-- **The localization event** `A_T(x)` as a Borel set of the inputs `((g, (f, z)), x)`: `jF ξ Q f x ∈ [T⁻¹, T]`,
`|kappaF γ a g z x| ≤ T`, `3/T ≤ D(g)(x, ∂B^E(x, ρ))`. -/
def locSet [NeZero d] (D : DistRd d → ContMetric d) (ξ γ a Q : ℝ) (T : ℕ) (ρ : ℝ) :
    Set ((DistRd d × (C(ℝ × Rd d, ℝ) × C(Rd d, ℝ))) × Rd d) :=
  {q | jF ξ Q q.1.2.1 q.2 ∈ Icc ((T : ℝ)⁻¹) T ∧ |kappaF γ a q.1.1 q.1.2.2 q.2| ≤ T ∧
    3 / (T : ℝ) ≤ sphDist (D q.1.1) q.2 ρ}

theorem measurableSet_locSet [NeZero d] (hd : 2 ≤ d) {D : DistRd d → ContMetric d} (hD : Measurable D)
    (ξ γ a Q : ℝ) (T : ℕ) (ρ : ℝ) : MeasurableSet (locSet D ξ γ a Q T ρ) := by
  have m1 : Measurable fun q : (DistRd d × (C(ℝ × Rd d, ℝ) × C(Rd d, ℝ))) × Rd d => (q.1.2.1, q.2) :=
    measurable_fst.snd.fst.prodMk measurable_snd
  have m2 : Measurable fun q : (DistRd d × (C(ℝ × Rd d, ℝ) × C(Rd d, ℝ))) × Rd d => ((q.1.1, q.1.2.2), q.2) :=
    (measurable_fst.fst.prodMk measurable_fst.snd.snd).prodMk measurable_snd
  have m3 : Measurable fun q : (DistRd d × (C(ℝ × Rd d, ℝ) × C(Rd d, ℝ))) × Rd d => (q.1.1, q.2) :=
    measurable_fst.fst.prodMk measurable_snd
  have hJ : Measurable fun q : (DistRd d × (C(ℝ × Rd d, ℝ) × C(Rd d, ℝ))) × Rd d => jF ξ Q q.1.2.1 q.2 := by
    have h := (measurable_jF (d := d) ξ Q).comp m1
    exact h
  have hK : Measurable fun q : (DistRd d × (C(ℝ × Rd d, ℝ) × C(Rd d, ℝ))) × Rd d =>
      kappaF γ a q.1.1 q.1.2.2 q.2 := by
    have h := (measurable_kappaF hd γ a).comp m2
    exact h
  have hS : Measurable fun q : (DistRd d × (C(ℝ × Rd d, ℝ) × C(Rd d, ℝ))) × Rd d =>
      sphDist (D q.1.1) q.2 ρ := by
    have h := (measurable_sphDist_comp hD ρ).comp m3
    exact h
  refine (hJ measurableSet_Icc).inter ((measurableSet_le hK.abs measurable_const).inter
    (measurableSet_le measurable_const hS))

section Event

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {H : ℝ → Rd d → Ω → ℝ}

/-- At the unrooted inputs, `locSet` is `A_T(x) = {J_X(x) ∈ [T⁻¹, T], |κ_x| ≤ T, D(h̄)(x, ∂B^E(x, ρ)) ≥ 3/T}`. -/
theorem mem_locSet_iff [NeZero d] (hH : IsBandField P W H) (D : DistRd d → ContMetric d) (ξ γ a Q : ℝ) (T : ℕ)
    (ρ : ℝ) (ω : Ω) (x : Rd d) :
    ((hbar P W ω, (bandC H ω, coarseC P W ω)), x) ∈ locSet D ξ γ a Q T ρ ↔
      jX H ξ Q x ω ∈ Icc ((T : ℝ)⁻¹) T ∧ |kappaX γ a P W x ω| ≤ T ∧
        3 / (T : ℝ) ≤ sphDist (D (hbar P W ω)) x ρ := by
  simp only [locSet, mem_ofPred_eq, jF_bandC hH, kappaX_eq_kappaF]

/-- **Joint measurability of the localization event** in `(ω, x)`. -/
theorem measurableSet_locEvent [NeZero d] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) (hH : IsBandField P W H)
    {D : DistRd d → ContMetric d} (hD : Measurable D) (ξ γ a Q : ℝ) (T : ℕ) (ρ : ℝ) :
    MeasurableSet {p : Ω × Rd d | ((hbar P W p.1, (bandC H p.1, coarseC P W p.1)), p.2) ∈ locSet D ξ γ a Q T ρ} := by
  have hin : Measurable fun p : Ω × Rd d => ((hbar P W p.1, (bandC H p.1, coarseC P W p.1)), p.2) :=
    ((((isNormalizedLGF_hbar hd hW).1.measurable.comp measurable_fst).prodMk
      (((measurable_bandC hH).comp measurable_fst).prodMk ((measurable_coarseC hW).comp measurable_fst))).prodMk
        measurable_snd)
  exact hin (measurableSet_locSet hd hD ξ γ a Q T ρ)

/-- **The unrooted localization** (blueprint C §C.7.3.3): almost surely, for every compact `K` and every `ρ > 0`
there is `T ∈ ℕ`, `T ≥ 1`, with `x ∈ A_T(x)` for all `x ∈ K` (`0 < ξ`, `√(2d) < Q`; any metric assignment `D`). -/
theorem ae_exists_locSet [NeZero d] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) (hH : IsBandField P W H)
    (D : DistRd d → ContMetric d) {ξ : ℝ} (γ a : ℝ) {Q : ℝ} (hξ : 0 < ξ) (hQ : √(2 * d) < Q) :
    ∀ᵐ ω ∂P, ∀ K : Set (Rd d), IsCompact K → ∀ ρ : ℝ, 0 < ρ → ∃ T : ℕ, 0 < T ∧ ∀ x ∈ K,
      ((hbar P W ω, (bandC H ω, coarseC P W ω)), x) ∈ locSet D ξ γ a Q T ρ := by
  filter_upwards [hH.ae_jX hW hξ hQ] with ω hω K hK ρ hρ
  obtain ⟨-, -, -, -, hb⟩ := hω
  obtain ⟨A, B, hA, hAB⟩ := hb K hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (continuous_kappaX hd γ a ω (P := P) (W := W)).continuousOn
  -- a positive lower bound of the escape distance on `K`
  obtain ⟨m, hm, hmK⟩ : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ K, m ≤ sphDist (D (hbar P W ω)) x ρ := by
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · exact ⟨1, one_pos, fun x hx => by rw [hKe] at hx; exact absurd hx (notMem_empty x)⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hKne (continuous_sphDist_right (D (hbar P W ω)) ρ).continuousOn
      exact ⟨sphDist (D (hbar P W ω)) x₀ ρ, sphDist_pos _ _ hρ, fun x hx => hmin hx⟩
  obtain ⟨T, hT⟩ := exists_nat_gt (max (max A⁻¹ B) (max C (3 / m)))
  have hT0 : (0 : ℝ) < T := lt_of_le_of_lt (le_max_of_le_left (le_max_of_le_left (inv_pos.2 hA).le)) hT
  refine ⟨T, by exact_mod_cast hT0, fun x hx => ?_⟩
  rw [mem_locSet_iff hH]
  obtain ⟨h1, h2⟩ := hAB x hx
  have hA' : A⁻¹ < T := lt_of_le_of_lt (le_max_of_le_left (le_max_left _ _)) hT
  have hB' : B < T := lt_of_le_of_lt (le_max_of_le_left (le_max_right _ _)) hT
  have hC' : C < T := lt_of_le_of_lt (le_max_of_le_right (le_max_left _ _)) hT
  have hm' : 3 / m < T := lt_of_le_of_lt (le_max_of_le_right (le_max_right _ _)) hT
  refine ⟨⟨?_, h2.trans hB'.le⟩, ?_, ?_⟩
  · calc (T : ℝ)⁻¹ ≤ A := by
          rw [inv_le_comm₀ hT0 hA]; exact hA'.le
      _ ≤ jX H ξ Q x ω := h1
  · have := hC x hx
    rw [Real.norm_eq_abs] at this
    exact this.trans hC'.le
  · calc 3 / (T : ℝ) ≤ m := by
          rw [div_le_iff₀ hT0]; rw [div_lt_iff₀ hm] at hm'; linarith
      _ ≤ sphDist (D (hbar P W ω)) x ρ := hmK x hx

/-- **The rooted localization event controls `J₀` and `κ_x`** (blueprint C §C.7.3.4 (i)): for every root `x`, almost
surely, for every phase `ϑ`, if the rooted inputs lie in `A_T(x)`, then
`T⁻¹ ≤ J₀(Env(W^x)) ≤ e^{ξγB_*} T`, `|κ_x| ≤ T + |δ(x)|` and `D(R_x)(x, ∂B^E(x, ρ)) ≥ 3/T`, where `κ_x = f_x(0)` is the
constant of `ae_affineComp_rooted_eq` and `R_x = h̄ + γK̄(x,·)` (`0 ≤ ξ`, `0 ≤ γ`, `Q = a + γ`). -/
theorem rooted_locSet_bounds [NeZero d] (hd : 2 ≤ d) (hW : IsWhiteNoise P W) (hH : IsBandField P W H)
    (D : DistRd d → ContMetric d) {ξ γ a Q : ℝ} (hξ : 0 ≤ ξ) (hγ : 0 ≤ γ) (hQ : Q = a + γ) (T : ℕ) (ρ : ℝ)
    (x : Rd d) :
    ∀ᵐ ω ∂P, ∀ ϑ : UnitAddCircle,
      ((hbar P W ω + GMCTilings.Normalizer.insF γ x, (bandC H ω + γ • cTYx x, coarseC P W ω + γ • cZx d x)), x) ∈
          locSet D ξ γ a Q T ρ →
        (T : ℝ)⁻¹ ≤ Radial.jInt ξ (envMap P (wnTranslate W x) a (ω, ϑ)) 0 ∧
        Radial.jInt ξ (envMap P (wnTranslate W x) a (ω, ϑ)) 0 ≤ Real.exp (ξ * γ * bStar d) * T ∧
        |kappaX γ a P W x ω| ≤ T + |deltaR d γ x| ∧
        3 / (T : ℝ) ≤ sphDist (D (hbar P W ω + GMCTilings.Normalizer.insF γ x)) x ρ := by
  filter_upwards [rooted_shift hd hW hH hξ hγ hQ x] with ω hω ϑ hmem
  obtain ⟨hlo, hhi, hκ⟩ := hω ϑ
  obtain ⟨⟨hJ1, hJ2⟩, hK, hS⟩ := hmem
  refine ⟨hJ1.trans hhi, ?_, ?_, hS⟩
  · set J₀ := Radial.jInt ξ (envMap P (wnTranslate W x) a (ω, ϑ)) 0
    calc J₀ = Real.exp (ξ * γ * bStar d) * (Real.exp (-(ξ * γ * bStar d)) * J₀) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (ξ * γ * bStar d) * T :=
          mul_le_mul_of_nonneg_left (hlo.trans hJ2) (Real.exp_pos _).le
  · have hK' : |kappaX γ a P W x ω + deltaR d γ x| ≤ T := by rw [← hκ]; exact hK
    calc |kappaX γ a P W x ω| = |(kappaX γ a P W x ω + deltaR d γ x) - deltaR d γ x| := by ring_nf
      _ ≤ |kappaX γ a P W x ω + deltaR d γ x| + |deltaR d γ x| := abs_sub _ _
      _ ≤ T + |deltaR d γ x| := by linarith

end Event

end ConformalDimension.Rooting
