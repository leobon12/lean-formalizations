import GMCTilings.Voronoi.WalkKernel
import GMCTilings.Cone.Discharged
import GMCTilings.ConeMass.ScaleInvariance

/-!
# `ConeMassInput`: T1 Lemma 3.2(i) for `M_h` (GST-CONEMASS)

For the `α`-quantum cone `h` and every open cone `Γ` with vertex `0`, almost surely `M_h(Γ) = ∞`, where `M_h = gmc γ h`.

**Route (not T1's).** By (2.6) (`RadialLawInput.scaling`, discharged as `Cone.radialLawInput`), `T h = h(r ·) + Q log r + 1` has the law of
`h`, with a field-measurable `r = r_1(h) > 0`. By (1.6) (`GMCInput.coneMove`, deterministic at every scale, ruling G8) and
`γQ - γ²/2 - d = 0`, `M_{T h}(Γ) = e^γ M_h(r Γ) = e^γ M_h(Γ)`, as `Γ` is invariant under dilations. So `Y = M_h(Γ)` and `e^γ Y` have the
same law, and `Y ∈ {0, ∞}` almost surely (`ae_eq_zero_or_eq_top_of_map_mul`). Lemma 3.1 (`MassBoundsInput`: a lower bound `c r^ℓ` on balls)
gives `Y > 0`. A countable dense family of cones then gives all cones at once.

* `gmc_coneMove_dirCone`: (1.6) on a cone at level `a`;
* `ae_gmc_dirCone_eq_zero_or_top`: the zero–infinity law, from `GMCInput` and (2.6) only;
* `coneMassInput_of_gmcInput`: **`GMCInput → MassBoundsInput → ConeMassInput`**.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Metric Filter Topology
open scoped ENNReal

namespace GMCTilings.ConeMass

open BouRabeeGwynne HigherDimLQGMetric GMCTilings.Voronoi

variable {d : ℕ}

/-! ### Cones with vertex `0` -/

lemma dir_smul_of_pos {c : ℝ} (hc : 0 < c) (x : Euc d) : dir (c • x) = dir x := by
  unfold dir
  rw [norm_smul, Real.norm_of_nonneg hc.le, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- A cone with vertex `0` is invariant under the dilations `x ↦ r⁻¹ x`, `r > 0`. -/
lemma preimage_dirCone_smul {r : ℝ} (hr : 0 < r) (u : Euc d) (ε : ℝ) :
    (fun x : Euc d => r⁻¹ • (x - 0)) ⁻¹' dirCone u ε = dirCone u ε := by
  ext x
  simp only [mem_preimage, sub_zero, dirCone, mem_ofPred_eq, dir_smul_of_pos (inv_pos.2 hr), ne_eq, smul_eq_zero,
    inv_eq_zero, hr.ne', false_or]

lemma dir_of_norm_eq_one {q : Euc d} (hq : ‖q‖ = 1) : dir q = q := by
  simp [dir, hq]

/-- The cone around a unit vector `q` contains a ball around `q`. -/
lemma ball_subset_dirCone {q : Euc d} (hq : ‖q‖ = 1) (δ : ℝ) : ball q (min (δ / 2) 1) ⊆ dirCone q δ := by
  intro x hx
  rw [mem_ball, dist_eq_norm] at hx
  have h1 : ‖x - q‖ < 1 := hx.trans_le (min_le_right _ _)
  have h2 : ‖x - q‖ < δ / 2 := hx.trans_le (min_le_left _ _)
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [hq] at h1
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hq
  refine ⟨hx0, ?_⟩
  have := norm_dir_sub_dir_le hx0 hq0
  rw [dir_of_norm_eq_one hq, hq, div_one] at this
  linarith

lemma dirCone_subset_dirCone {q u : Euc d} {δ ε : ℝ} (h : ‖q - u‖ + δ ≤ ε) : dirCone q δ ⊆ dirCone u ε := by
  rintro x ⟨hx0, hx⟩
  refine ⟨hx0, ?_⟩
  have := norm_sub_le_norm_sub_add_norm_sub (dir x) q u
  linarith

/-! ### The zero–infinity law -/

/-- (1.6) on a cone with vertex `0`: `M_{T f}(Γ) = e^{γ a} M_f(Γ)` for `T f = f(r ·) + Q log r + a`, since `γQ - γ²/2 - d = 0`. -/
lemma gmc_coneMove_dirCone (hg : GMCInput) {γ : ℝ} (hγ : InRange d γ) {f : DistRd d} (hf : ∃ μ, IsGMCLimit γ f μ)
    {r : ℝ} (hr : 0 < r) (a : ℝ) (u : Euc d) (ε : ℝ) :
    gmc γ (coneMove (coupling d γ) 0 r a f) (dirCone u ε) =
      ENNReal.ofReal (Real.exp (γ * a)) * gmc γ f (dirCone u ε) := by
  have h1 := hg.coneMove (β := γ) (Q := coupling d γ) (0 : Euc d) hr a f hf
  have e1 : γ * coupling d γ - γ ^ 2 / 2 - d = 0 := by
    rw [hγ.gamma_identity]
    ring
  rw [e1, Real.rpow_zero, mul_one] at h1
  have hm : Measurable (fun x : Euc d => r⁻¹ • (x - 0)) := by fun_prop
  rw [gmc_eq_of_isGMCLimit h1, Measure.smul_apply, Measure.map_apply hm (measurableSet_dirCone u ε),
    preimage_dirCone_smul hr, smul_eq_mul]

/-- **The zero–infinity law for the cone mass.** For the cone `h` and a fixed cone `Γ` with vertex `0`, almost surely
`M_h(Γ) ∈ {0, ∞}`. Only `GMCInput` and (2.6) are used. -/
theorem ae_gmc_dirCone_eq_zero_or_top (hg : GMCInput) {γ : ℝ} (hγ : InRange d γ) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hcone : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) (u : Euc d) (ε : ℝ) :
    ∀ᵐ ω ∂P, gmc γ (h ω) (dirCone u ε) = 0 ∨ gmc γ (h ω) (dirCone u ε) = ⊤ := by
  obtain ⟨r, -, hrpos, -, hTmeas, hTlaw⟩ :=
    Cone.radialLawInput.scaling d γ hγ Ω inferInstance P inferInstance h hcone 1
  set Y : DistRd d → ℝ≥0∞ := fun f => gmc γ f (dirCone u ε) with hYdef
  have hY : Measurable Y := (Measure.measurable_coe (measurableSet_dirCone u ε)).comp (hg.measurable_gmc d γ)
  have hYh : Measurable fun ω => Y (h ω) := hY.comp hcone.measurable
  have hc : 1 < ENNReal.ofReal (Real.exp (γ * 1)) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).2 (Real.one_lt_exp_iff.2 (by simpa using hγ.pos))
  refine ae_eq_zero_or_eq_top_of_map_mul hYh hc ?_
  have hae : (fun ω => Y (coneMove (coupling d γ) 0 (r (h ω)) 1 (h ω))) =ᵐ[P]
      fun ω => ENNReal.ofReal (Real.exp (γ * 1)) * Y (h ω) := by
    filter_upwards [hg.ae_isGMCLimit d γ hγ Ω inferInstance P inferInstance h hcone] with ω hω
    exact gmc_coneMove_dirCone hg hγ ⟨_, hω.1⟩ (hrpos _) 1 u ε
  calc P.map (fun ω => ENNReal.ofReal (Real.exp (γ * 1)) * Y (h ω))
      = P.map (fun ω => Y (coneMove (coupling d γ) 0 (r (h ω)) 1 (h ω))) := (Measure.map_congr hae).symm
    _ = (P.map fun ω => coneMove (coupling d γ) 0 (r (h ω)) 1 (h ω)).map Y :=
        (AEMeasurable.map_map_of_aemeasurable hY.aemeasurable hTmeas).symm
    _ = (P.map h).map Y := by rw [hTlaw]
    _ = P.map (fun ω => Y (h ω)) := Measure.map_map hY hcone.measurable

/-! ### Positivity and the discharge -/

/-- Lemma 3.1's lower bound gives positive mass to every ball. -/
lemma measure_ball_pos_of_isMassBounded {M ν : Measure (Euc d)} (hM : IsMassBounded M ν) (z : Euc d) {s : ℝ}
    (hs : 0 < s) : 0 < M (ball z s) := by
  obtain ⟨C, c, -, hc, hb⟩ := hM.bounds ‖z‖
  have hs1 : 0 < min s 1 := lt_min hs one_pos
  have hlow := (hb z (by simp) (min s 1) hs1 (min_le_right _ _)).2.1
  refine lt_of_lt_of_le ?_ (hlow.trans (measure_mono (ball_subset_ball (min_le_left _ _))))
  exact ENNReal.ofReal_pos.2 (by positivity)

/-- **`ConeMassInput`** (T1 Lemma 3.2(i) for `M_h`), from `GMCInput` and `MassBoundsInput`. -/
theorem coneMassInput_of_gmcInput (hg : GMCInput) (hm : MassBoundsInput) : ConeMassInput := by
  intro d γ hγ Ω mΩ P hP h hcone
  have hfam : ∀ q ∈ denseSphere d, ∀ j : ℕ, ∀ᵐ ω ∂P, gmc γ (h ω) (dirCone q (1 / ((j : ℝ) + 1))) = ⊤ := by
    intro q hq j
    have hq1 : ‖q‖ = 1 := by
      simpa using (exists_countable_dense_sphere (d := d)).choose_spec.2.1 hq
    have hδ : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    filter_upwards [ae_gmc_dirCone_eq_zero_or_top hg hγ hcone q (1 / ((j : ℝ) + 1)), hm d γ hγ Ω mΩ P hP h hcone]
      with ω h01 hb
    refine h01.resolve_left (ne_of_gt ?_)
    exact (measure_ball_pos_of_isMassBounded hb q (lt_min (half_pos hδ) one_pos)).trans_le
      (measure_mono (ball_subset_dirCone hq1 _))
  have hall : ∀ᵐ ω ∂P, ∀ q ∈ denseSphere d, ∀ j : ℕ, gmc γ (h ω) (dirCone q (1 / ((j : ℝ) + 1))) = ⊤ :=
    (ae_ball_iff denseSphere_countable).2 fun q hq => ae_all_iff.2 (hfam q hq)
  filter_upwards [hall] with ω hω u hu ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hε)
  have hu' : u ∈ closure (denseSphere d) := denseSphere_dense (by simpa using hu)
  obtain ⟨q, hq, hqu⟩ := Metric.mem_closure_iff.1 hu' (ε / 2) (half_pos hε)
  rw [dist_eq_norm, norm_sub_rev] at hqu
  exact measure_mono_top (dirCone_subset_dirCone (by linarith)) (hω q hq j)

end GMCTilings.ConeMass
