import AlmostSureLFPP.PdiPoint
import AlmostSureLFPP.NerNrm
import AlmostSureLFPP.Fat0Main
import AlmostSureLFPP.SlfLevel
import NonposCharge.Proofs.S16EscFld

/-!
# Step D3, `d = 2`, part 2: from an exact point to a small power of the cutoff

* `unit_ge`: if `m_ε⁻¹ T_ε → D(h)` in probability, then `m_ε ≥ ε^{1-ψq+ζ}` for small `ε`.
* `zoom_le`: the distance near `z` at the size `r` and the cutoff `rε`, against the distance at `0` at the size one and the cutoff `ε`.
* `meso`: `T_ε/m_ε` between `z` and `z + (r/2)w`, inside the `r`-cube of `z`, `r = ε^β`, tends to `0` in probability (`q > 0`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (normLGFLaw IsNormalizedLGF sphereAvg)
open AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Pdi

/-- a property which holds with a probability bounded below for all large `n` and a property which holds almost surely hold together for infinitely many `n` -/
theorem exists_often {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Set Ω} {q : ℝ≥0∞} (hq : q < 1) (hA : ∀ᶠ n in atTop, P (A n)ᶜ ≤ q) {p : Ω → Prop} (hp : ∀ᵐ ω ∂P, p ω) :
    ∃ ω, p ω ∧ ∃ᶠ n in atTop, ω ∈ A n := by
  have h1 := Fat0.main P (fun n _ => A n) q (fun n => antitone_const) fun _ => hA
  by_contra hcon
  push Not at hcon
  have h2 : (univ : Set Ω) ⊆ {ω | ¬ p ω} ∪ {ω | ∀ J : ℕ, ∃ᶠ n in atTop, ω ∈ A n}ᶜ := fun ω _ => by
    by_cases h : p ω
    · exact Or.inr fun h3 => h3 0 (hcon ω h)
    · exact Or.inl h
  have h3 := (measure_mono (μ := P) h2).trans (measure_union_le _ _)
  rw [measure_univ, ae_iff.1 hp, zero_add] at h3
  exact absurd (h3.trans h1) (not_le.2 hq)

/-- a property which fails for arbitrarily small cutoffs fails along a sequence -/
theorem exists_scales {p : Scale → Prop} (h : ¬ ∀ᶠ ε in Assembly.smallScales, p ε) : ∃ ε : ℕ → Scale, Tendsto ε atTop Assembly.smallScales ∧ ∀ n, ¬ p (ε n) := by
  have : (Assembly.smallScales : Filter Scale).IsCountablyGenerated := by unfold Assembly.smallScales; infer_instance
  obtain ⟨ε, h1, h2⟩ := exists_seq_forall_of_frequently (not_eventually.1 h)
  exact ⟨ε, h1, h2⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem law_le {h : Ω → Distribution 2} (hh : IsNormalizedLGF h P) (S : Set (Distribution 2)) : P {ω | h ω ∈ S} ≤ normLGFLaw 2 S := by
  rw [← ST.map_eq_normLGFLaw le_rfl hh]
  exact Measure.le_map_apply hh.1.measurable.aemeasurable S

theorem unit_ge {ψ q : ℝ} (hψ : ψ ∈ Ioi (0 : ℝ)) (hq : SupercriticalLQGUniqueness.IsLFPPExponent ⟨ψ, hψ⟩ q) {D : Distribution 2 → LSCMetric (Space 2)} (hD : IsLQGMetric ψ q D) {h : Ω → Distribution 2} (hh : IsNormalizedLGF h P)
    (ϱ : Mollifier 2) {m : Scale → ℝ} (hm : ∀ ε, 0 < m ε) (H : ConvP P ψ m (fun ε ω => mollifiedField ϱ ε (h ω)) fun ω => D (h ω)) {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ ε : Scale in Assembly.smallScales, ε.1 ^ (1 - ψ * q + ζ) ≤ m ε := by
  by_contra hcon
  obtain ⟨ε, hε, hbad⟩ := exists_scales hcon
  obtain ⟨s, hs, h1⟩ := H ε hε
  have hsε : Tendsto (fun n => ε (s n)) atTop Assembly.smallScales := hε.comp hs.tendsto_atTop
  have hT := hsε.eventually (Exq.plane_tails hψ hq ϱ (show (0 : ℝ) < 5 / 4 by norm_num) (show (5 / 4 : ℝ) < 7 / 4 by norm_num) (half_pos hζ))
  let A : ℕ → Set Ω := fun n => {ω | ENNReal.ofReal ((ε (s n)).1 ^ (1 - ψ * q + ζ / 2)) ≤ Ner.crs ψ (mollifiedField ϱ (ε (s n)) (h ω))}
  have hA : ∀ᶠ n in atTop, P (A n)ᶜ ≤ 2⁻¹ := by
    filter_upwards [hT] with n hn
    refine le_trans ?_ hn.1.le
    refine le_trans (measure_mono fun ω hω => ?_) (law_le hh {g | Exq.cross ψ ϱ (5 / 4) (7 / 4) (ε (s n)) g < ENNReal.ofReal ((ε (s n)).1 ^ (1 - ψ * q + ζ / 2))})
    have hω' : ¬ (ENNReal.ofReal ((ε (s n)).1 ^ (1 - ψ * q + ζ / 2)) ≤ Ner.crs ψ (mollifiedField ϱ (ε (s n)) (h ω))) := hω
    exact not_le.1 hω'
  obtain ⟨ω, ⟨h2, h3⟩, h4⟩ := exists_often (by norm_num) hA (h1.and (Nzr.ae_shell_lt_top P h le_rfl hD hh one_pos))
  have hD1 : crossT (D (h ω)) 1 2 < ∞ := by
    refine lt_of_le_of_lt ?_ h3
    rw [shell, mul_one]
    exact iInf₂_mono fun x _ => iInf₂_mono fun y _ => AllChargeCovariance.Plane.le_intDist_self (D (h ω)).toExtMetric univ x y
  obtain ⟨l, M, -, hM, h5⟩ := Ner.crs_bounds (fun n => inv_pos.2 (hm _)) h2 hD1
  have h0 : Tendsto (fun n => (ε (s n)).1) atTop (𝓝 0) := ST.tendsto_smallScales.1 hsε
  have h6 : Tendsto (fun n => (ε (s n)).1 ^ (ζ / 2) * M) atTop (𝓝 0) := by
    have := (h0.rpow_const (Or.inr (half_pos hζ).le)).mul_const M
    rwa [Real.zero_rpow (half_pos hζ).ne', zero_mul] at this
  obtain ⟨n, h7, h8, h9⟩ := (h4.and_eventually (h5.and (h6.eventually (gt_mem_nhds one_pos)))).exists
  have he : 0 < (ε (s n)).1 := (ε (s n)).2
  have hb : m (ε (s n)) < (ε (s n)).1 ^ (1 - ψ * q + ζ) := not_le.1 (hbad _)
  have h10 : ENNReal.ofReal ((m (ε (s n)))⁻¹ * (ε (s n)).1 ^ (1 - ψ * q + ζ / 2)) ≤ ENNReal.ofReal M := by
    rw [ENNReal.ofReal_mul (inv_pos.2 (hm _)).le]
    exact (mul_le_mul_right h7 _).trans h8.2
  have h11 := (ENNReal.ofReal_le_ofReal_iff hM.le).1 h10
  rw [inv_mul_le_iff₀ (hm _)] at h11
  have e : (ε (s n)).1 ^ (1 - ψ * q + ζ) = (ε (s n)).1 ^ (1 - ψ * q + ζ / 2) * (ε (s n)).1 ^ (ζ / 2) := by rw [← Real.rpow_add he]; congr 1; ring
  have h12 := Real.rpow_pos_of_pos he (1 - ψ * q + ζ / 2)
  rw [e] at hb
  nlinarith

/-- the zoom, for one realization -/
theorem zoom_le {d : ℕ} {ψ : ℝ} (hψ : 0 < ψ) {a : ℝ} (ha : 0 < a) (r : PosReal) (z : Space d) {c : ℝ} {φ φ' : C(Space d, ℝ)} (h : ∀ x, φ (z + (r : ℝ) • x) = φ' x + c) (w : Space d) :
    NonposCharge.intDist (pathMet ψ (nfld ψ a φ)) (obox z r) z (z + (r : ℝ) • w) ≤ ENNReal.ofReal (r * Real.exp (ψ * c) * a⁻¹) * weightedDistanceIn ψ φ' (obox 0 1) 0 w := by
  set k : ℝ := c - Real.log a / ψ with hk
  have h1 := Apx.affMet_pathMet ψ (nfld ψ a φ) (φ' + ContinuousMap.const _ k) 1 r z fun x => by
    change φ _ - Real.log a / ψ = φ' x + k
    rw [h, hk]; ring
  have h2 := affMet_intDist 1 r z (pathMet ψ (nfld ψ a φ)) (obox 0 1) 0 w
  have e1 : affE r z '' obox (0 : Space d) 1 = obox z r := by
    ext y
    obtain ⟨x, rfl⟩ := (affE r z).surjective y
    rw [(affE r z).injective.mem_set_image]
    have := affE_mem_obox (ϱ := r) (z := z) (w := 0) (x := x) (t := 1)
    rw [mul_one, show affE r z 0 = z by simp [affE_apply]] at this
    exact this.symm
  rw [e1, show affE r z 0 = z by simp [affE_apply], affE_apply, h1] at h2
  have h3 : NonposCharge.intDist (smulMet (1 * r) (pathMet ψ (φ' + ContinuousMap.const _ k))) (obox 0 1) 0 w = ENNReal.ofReal r * NonposCharge.intDist (pathMet ψ (φ' + ContinuousMap.const _ k)) (obox 0 1) 0 w := by
    rw [smulMet, affMet_intDist, affE_one]; simp
  rw [h3] at h2
  have h4 : NonposCharge.intDist (pathMet ψ (nfld ψ a φ)) (obox z r) z (z + (r : ℝ) • w) = ENNReal.ofReal r * NonposCharge.intDist (pathMet ψ (φ' + ContinuousMap.const _ k)) (obox 0 1) 0 w := by
    rw [h2]; simp
  have h5 : Real.exp (ψ * k) = Real.exp (ψ * c) * a⁻¹ := by
    rw [show ψ * k = ψ * c - Real.log a by rw [hk]; field_simp, Real.exp_sub, Real.exp_log ha, div_eq_mul_inv]
  have hf : (⇑(φ' + ContinuousMap.const (Space d) k) : Space d → ℝ) = fun u => φ' u + k := rfl
  have h6 := S16Esc.intDist_pathMet_le ψ (φ' + ContinuousMap.const _ k) (obox 0 1) 0 w
  rw [hf, PositiveQMetric.Bridges.weightedDistanceIn_add_const ψ φ'.continuous k (obox 0 1) 0 w] at h6
  rw [h4, mul_assoc, ENNReal.ofReal_mul r.2.le, ← h5, mul_assoc]
  exact mul_le_mul_right h6 _

/-- **from an exact point to the distance `ε^β/2`** -/
theorem meso {ψ q : ℝ} (hψ : ψ ∈ Ioi (0 : ℝ)) (hq : SupercriticalLQGUniqueness.IsLFPPExponent ⟨ψ, hψ⟩ q) (hq0 : 0 < q) {D : Distribution 2 → LSCMetric (Space 2)} (hD : IsLQGMetric ψ q D) {h : Ω → Distribution 2} (hh : IsNormalizedLGF h P)
    (ϱ : Mollifier 2) {m : Scale → ℝ} (hm : ∀ ε, 0 < m ε) (H : ConvP P ψ m (fun ε ω => mollifiedField ϱ ε (h ω)) fun ω => D (h ω)) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {w : Space 2} (hw : w ∈ obox (0 : Space 2) 1) (hw0 : w ≠ 0) (z : Space 2)
    {η ζ : ℝ} (hη : 0 < η) (hζ : 0 < ζ) :
    ∀ᶠ ε : Scale in Assembly.smallScales, P {ω | ENNReal.ofReal η < NonposCharge.intDist (pathMet ψ (nfld ψ (m ε) (mollifiedField ϱ ε (h ω)))) (obox z (ε.1 ^ β)) z (z + (ε.1 ^ β) • w)} ≤ ENNReal.ofReal ζ := by
  have hψ0 : 0 < ψ := hψ
  have hpq : 0 < ψ * q := mul_pos hψ0 hq0
  set t : ℝ := β * (ψ * q) / 8 with ht
  have ht0 : 0 < t := by positivity
  obtain ⟨r₀, hr₀, -, hS⟩ := sphere_small le_rfl hh (show 0 < q / 4 by positivity) (half_pos hζ) ‖z‖
  have hv : Tendsto (Subtype.val : Scale → ℝ) Assembly.smallScales (𝓝 0) := tendsto_comap
  have h1β : 0 < 1 - β := by linarith
  let g : Scale → Scale := fun ε => ⟨ε.1 ^ (1 - β), Real.rpow_pos_of_pos ε.2 _⟩
  have hg : Tendsto g Assembly.smallScales Assembly.smallScales := ST.tendsto_smallScales.2 (by
    have := hv.rpow_const (Or.inr h1β.le)
    rwa [Real.zero_rpow h1β.ne'] at this)
  have hβv : Tendsto (fun ε : Scale => ε.1 ^ β) Assembly.smallScales (𝓝 0) := by
    have := hv.rpow_const (Or.inr hβ.le)
    rwa [Real.zero_rpow hβ.ne'] at this
  have hlast : Tendsto (fun ε : Scale => ε.1 ^ (4 * t)) Assembly.smallScales (𝓝 0) := by
    have := hv.rpow_const (Or.inr (show 0 ≤ 4 * t by positivity))
    rwa [Real.zero_rpow (by positivity)] at this
  filter_upwards [hg.eventually (point_bound hψ hq ϱ hw hw0 ht0 (half_pos hζ)), unit_ge hψ hq hD hh ϱ hm H ht0, hβv.eventually (gt_mem_nhds hr₀), hlast.eventually (gt_mem_nhds hη), Exp.eventually_scale_lt one_pos]
    with ε e1 e2 e3 e4 e5
  have hε := ε.2
  have hr : 0 < ε.1 ^ β := Real.rpow_pos_of_pos hε _
  obtain ⟨W', hk, -, hcut, -⟩ := Slf.self_similar le_rfl P (World.field h hh) z ⟨ε.1 ^ β, hr⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 ϱ.1.hasCompactSupport.isCompact.isBounded
  have hcut := hcut (some ϱ) R hR (g ε) (Or.inl rfl)
  have hee : (⟨ε.1 ^ β * (g ε).1, mul_pos hr (g ε).2⟩ : Scale) = ε := Subtype.ext (by
    change ε.1 ^ β * ε.1 ^ (1 - β) = ε.1
    rw [← Real.rpow_add hε]; simp)
  match W', hk with
  | .field h' hh', _ =>
  let B₁ : Set Ω := {ω | ENNReal.ofReal ((g ε).1 ^ (1 - ψ * q - t)) < weightedDistanceIn ψ (mollify ϱ (g ε) (h' ω)) (obox 0 1) 0 w}
  let B₂ : Set Ω := {ω | q / 4 * -Real.log (ε.1 ^ β) < |sphereAvg (h ω) (ε.1 ^ β) z|}
  let N : Set Ω := {ω | ¬ ∀ x, mollifiedField ϱ ε (h ω) (z + (ε.1 ^ β) • x) = mollifiedField ϱ (g ε) (h' ω) x + sphereAvg (h ω) (ε.1 ^ β) z}
  have hN : P N = 0 := by
    change ∀ᵐ ω ∂P, ∀ x, mollifiedField ϱ ε (h ω) (z + (ε.1 ^ β) • x) = mollifiedField ϱ (g ε) (h' ω) x + sphereAvg (h ω) (ε.1 ^ β) z
    rw [hee] at hcut
    exact hcut
  have hB₁ : P B₁ ≤ ENNReal.ofReal (ζ / 2) :=
    (law_le hh' {g' | ENNReal.ofReal ((g ε).1 ^ (1 - ψ * q - t)) < weightedDistanceIn ψ (mollify ϱ (g ε) g') (obox 0 1) 0 w}).trans e1
  refine (measure_mono (t := (B₁ ∪ B₂) ∪ N) fun ω hω => ?_).trans ((measure_union_le _ _).trans ?_)
  swap
  · rw [hN, add_zero]
    refine (measure_union_le _ _).trans ((add_le_add hB₁ (hS _ hr e3.le z le_rfl)).trans ?_)
    rw [← ENNReal.ofReal_add (half_pos hζ).le (half_pos hζ).le, add_halves]
  by_contra hno
  simp only [mem_union, not_or] at hno
  obtain ⟨⟨k1, k2⟩, k3⟩ := hno
  refine (not_lt.2 ?_) (show ENNReal.ofReal η < _ from hω)
  have k1 : weightedDistanceIn ψ (mollifiedField ϱ (g ε) (h' ω)) (obox 0 1) 0 w ≤ ENNReal.ofReal ((g ε).1 ^ (1 - ψ * q - t)) := not_lt.1 k1
  have k2 : |sphereAvg (h ω) (ε.1 ^ β) z| ≤ q / 4 * -Real.log (ε.1 ^ β) := not_lt.1 k2
  refine (zoom_le hψ0 (hm ε) ⟨ε.1 ^ β, hr⟩ z (not_not.1 k3) w).trans ((mul_le_mul_right k1 _).trans ?_)
  have hp : ∀ x : ℝ, 0 < ε.1 ^ x := fun x => Real.rpow_pos_of_pos hε x
  rw [← ENNReal.ofReal_mul (by have := hm ε; positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ e4.le)
  change ε.1 ^ β * Real.exp (ψ * sphereAvg (h ω) (ε.1 ^ β) z) * (m ε)⁻¹ * (ε.1 ^ (1 - β)) ^ (1 - ψ * q - t) ≤ _
  have f1 : Real.exp (ψ * sphereAvg (h ω) (ε.1 ^ β) z) ≤ ε.1 ^ (-(2 * t)) := by
    rw [Real.rpow_def_of_pos hε (-(2 * t))]
    refine Real.exp_le_exp.2 ?_
    have a1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans k2) hψ0.le
    refine a1.trans (le_of_eq ?_)
    rw [Real.log_rpow hε, ht]; ring
  have f2 : (m ε)⁻¹ ≤ ε.1 ^ (-(1 - ψ * q + t)) := by
    rw [Real.rpow_neg hε.le]; exact inv_anti₀ (hp _) e2
  rw [← Real.rpow_mul hε.le]
  calc _ ≤ ε.1 ^ β * ε.1 ^ (-(2 * t)) * ε.1 ^ (-(1 - ψ * q + t)) * ε.1 ^ ((1 - β) * (1 - ψ * q - t)) := by
        have := hm ε
        gcongr
    _ = ε.1 ^ (β * (ψ * q) - 4 * t + β * t) := by
        rw [← Real.rpow_add hε, ← Real.rpow_add hε, ← Real.rpow_add hε]; congr 1; ring
    _ ≤ ε.1 ^ (4 * t) := Real.rpow_le_rpow_of_exponent_ge hε e5.le (by rw [ht]; nlinarith [mul_pos hβ ht0, mul_pos hβ hpq])

end AlmostSureLFPP.Pdi
