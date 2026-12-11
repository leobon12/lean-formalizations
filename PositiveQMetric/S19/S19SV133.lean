import PositiveQMetric.S10.LimitUpper
import PositiveQMetric.S09.R7FieldOne
import PositiveQMetric.S18.AssemblyMeasurable
import PositiveQMetric.S18.AssemblyActivity
import PositiveQMetric.S19.ShellMeshB2
import PositiveQMetric.S13.CrossingLaw
import PositiveQMetric.S21.OptimalStrong
import PositiveQMetric.S21.LabelShell

/-!
# S19-SV133: §19's input SV-13.3, the deterministic-point moment, for the canonical rule

Target: `S19.SV13_3PointMomentInput` (`S19/B_Inputs.lean:194`) for a canonical strong rule `Ecan`
under the normalized law `normLGFLaw p.d`, on the patch buffers, reference pairs, edge boxes and
local units of SV-19.13's shell mesh, exactly as `T4ShellInputsAt` (`S21/LabelShell.lean`) consumes
it (centre `0`, scale `1`): `s19_sv133_holds`. The general configuration `(z, ρ)` is
`s19_sv133_holds_at`.

**Route.**
1. *One configuration* (`s19sv133_base_moment`): Theorem 11.1(3) for coupled limits
   (`S14.s10l_raw_upper_moment`, from `UniformEstimates`, `s09_uniformEstimates_holds` under
   `0 < Q`) at scale `1`, centre `0`, region `W = Kc` a compact set containing an open connected
   `V ∋ x, y`: the coupled limit's distance in `W` divided by `c₁ e^{ξ h₁(0)}` has a bounded
   `q`-th moment. The field is normalized (`h₁(0) = 0` a.s.), `c₁ > 0` is a constant, and the
   canonical rule agrees with the coupled limit a.s. (`Canonical`), so the `q`-th moment of the
   canonical internal distance in `W` is finite under `normLGFLaw`. `q` is fixed before `(V, x, y, W)`.
2. *Transport in law* (`s19sv133_transport`): for a strong rule, `g' = g(c + r·) − g_r(c)` has the law
   of `g` and `E_g(c + r x, c + r y) = s_r(c) E_{g'}(x, y)` a.s. (`S13.ae_strong_similarity`), with
   `s_r(c) = fieldUnit ξ Q g r c`. The internal distance in any set containing `c + r K₀` divided by
   `s_r(c)` is at most the base internal distance in `K₀` of `g'` (`s19sv133_pairInternal_le_of_similarity`),
   so its moment is at most the base moment.
3. *Mesh geometry*: each patch `(j, v)` is the image of the base configuration `(0, 3e₁)` in the cube
   `|x|∞ ≤ 4` under `x ↦ c + ρη_j x`, `c` the actual anchor; each edge `{n, n'}` (king move) is the
   image of `(−δ/4, δ/4)`, `δ = n' − n ∈ {−1,0,1}^d`, in the cube `|x|∞ ≤ 3/4` under
   `x ↦ m + 2ρη_j x`, `m` the actual midpoint. Finitely many base configurations; `K` is the sum of
   their bounds. Measurability: compact internal distances of a Borel rule are Borel
   (`s18_measurable_internal_rule`, Lemma A.2).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open HigherDimLQGMetric.DGZ (linfDist)
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open Assembly HigherDimLQGMetric

/-! ### Measurability -/

section Meas

variable {p : Parameters}

/-- Internal distances between two fixed points in a compact set are Borel functions of the field
for a Borel rule (Lemma A.2); outside the set the value is the constant `∞`. -/
theorem s19sv133_measurable_pairInternal {E : Rule p} (hE : BorelRule E)
    {K : Set (Space p.d)} (hK : IsCompact K) (x y : Space p.d) :
    Measurable fun g : Distribution p.d => S19.pairInternal (E g).toExtMetric K x y := by
  unfold S19.pairInternal
  by_cases h : x ∈ K ∧ y ∈ K
  · simp only [h, and_self, dite_true]
    exact s18_measurable_internal_rule hE hK ⟨x, h.1⟩ ⟨y, h.2⟩
  · simp only [h, dite_false]
    exact measurable_const

/-- The literal local unit is a Borel function of the field. -/
theorem s19sv133_measurable_fieldUnit (ξ Qv r : ℝ) (c : Space p.d) :
    Measurable fun g : Distribution p.d => S19.fieldUnit ξ Qv g r c := by
  unfold S19.fieldUnit
  exact ENNReal.measurable_ofReal.comp (measurable_const.mul
    (Real.measurable_exp.comp (measurable_const.mul (measurable_sphereAvg_left r c))))

end Meas

/-! ### One outcome: internal distances under a similarity -/

section Sim

variable {d : ℕ}

/-- If `D₁(e x, e y) = σ D₂(x, y)` for a bijection `e` and `σ > 0`, then the internal distance of
`D₁` in any set containing `e '' K₀` between `e x` and `e y` is at most `σ` times the internal
distance of `D₂` in `K₀` between `x` and `y`. -/
theorem s19sv133_pairInternal_le_of_similarity {D₁ D₂ : ExtMetric (Space d)}
    (e : Space d ≃ Space d) {σ : ℝ} (hσ : 0 < σ)
    (hD : ∀ x y, D₁ (e x, e y) = ENNReal.ofReal σ * D₂ (x, y))
    {K₀ K : Set (Space d)} (hK : e '' K₀ ⊆ K) (x y : Space d) :
    S19.pairInternal D₁ K (e x) (e y) ≤ ENNReal.ofReal σ * S19.pairInternal D₂ K₀ x y := by
  have hσ0 : ENNReal.ofReal σ ≠ 0 := (ENNReal.ofReal_pos.mpr hσ).ne'
  by_cases h : x ∈ K₀ ∧ y ∈ K₀
  · have hx : e x ∈ K := hK (mem_image_of_mem e h.1)
    have hy : e y ∈ K := hK (mem_image_of_mem e h.2)
    let f : D₂.Space ≃ D₁.Space :=
      { toFun := fun a => D₁.pt (e (D₂.val a))
        invFun := fun b => D₂.pt (e.symm (D₁.val b))
        left_inv := fun a => e.symm_apply_apply a
        right_inv := fun b => e.apply_symm_apply b }
    have hf : ∀ a b, edist (f a) (f b) = ENNReal.ofReal σ * edist a b := fun a b => hD _ _
    have ht := internalEDist_image_of_edist_eq f hσ0 ENNReal.ofReal_ne_top hf (D₂.pt '' K₀)
      (D₂.pt x) (D₂.pt y)
    have hU : f '' (D₂.pt '' K₀) = D₁.pt '' (e '' K₀) := by
      rw [image_image, image_image]
      rfl
    rw [hU] at ht
    unfold S19.pairInternal
    simp only [hx, hy, h.1, h.2, and_self, dite_true]
    calc D₁.internal K (⟨e x, hx⟩, ⟨e y, hy⟩)
        ≤ D₁.internal (e '' K₀) (⟨e x, mem_image_of_mem e h.1⟩, ⟨e y, mem_image_of_mem e h.2⟩) :=
          D₁.internal_anti hK ⟨e x, mem_image_of_mem e h.1⟩ ⟨e y, mem_image_of_mem e h.2⟩
      _ = ENNReal.ofReal σ * D₂.internal K₀ (⟨x, h.1⟩, ⟨y, h.2⟩) := ht
  · have hR : S19.pairInternal D₂ K₀ x y = ⊤ := by
      unfold S19.pairInternal
      simp only [h, dite_false]
    rw [hR, ENNReal.mul_top hσ0]
    exact le_top

end Sim

/-! ### Transport in law for a strong rule -/

section Transport

variable {p : Parameters}

/-- **Transport in law.** For a strong rule, the internal distance in any set `K ⊇ c + r K₀` between
`c + r x` and `c + r y`, in the local unit `fieldUnit ξ Q g r c`, has every moment at most the
corresponding moment of the base internal distance in the compact `K₀` between `x` and `y`. -/
theorem s19sv133_transport {E : Rule p} (hE : Strong p E) (r : Scale) (c : Space p.d)
    {K₀ K : Set (Space p.d)} (hK₀ : IsCompact K₀)
    (hK : (fun x => c + r.1 • x) '' K₀ ⊆ K) (x y : Space p.d) {q : ℝ} (hq : 0 ≤ q) :
    ∫⁻ g, (S19.pairInternal (E g).toExtMetric K (c + r.1 • x) (c + r.1 • y) /
        S19.fieldUnit p.ξ.1 (Q p) g r.1 c) ^ q ∂(HigherDimLQGMetric.normLGFLaw p.d) ≤
      ∫⁻ g, (S19.pairInternal (E g).toExtMetric K₀ x y) ^ q
        ∂(HigherDimLQGMetric.normLGFLaw p.d) := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, hplus⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  set μ := HigherDimLQGMetric.normLGFLaw p.d with hμ
  set gm : Distribution p.d → Distribution p.d := fun h =>
    HigherDimLQGMetric.addConst (HigherDimLQGMetric.affineComp r.1 c h)
      (-HigherDimLQGMetric.sphereAvg h r.1 c) with hgmdef
  have hsim := S13.ae_strong_similarity p E hE.2.1 (Q p) μ id hnorm r c
    (hE.2.2 μ id hplus r c)
  have hg : Measurable gm := (hnorm.1.measurable.affineComp r.1 c).addConst
    ((measurable_sphereAvg_left r.1 c).comp hnorm.1.measurable).neg
  have hmap : μ.map gm = μ := by
    have := hnorm.map_affineComp_sub_sphereAvg hd2 r.2 c
    simpa [Measure.map_id] using this
  have hGm : Measurable fun g : Distribution p.d =>
      (S19.pairInternal (E g).toExtMetric K₀ x y) ^ q :=
    (s19sv133_measurable_pairInternal hE.2.1.borel hK₀ x y).pow_const q
  have hpt : ∀ᵐ g ∂μ, (S19.pairInternal (E g).toExtMetric K (c + r.1 • x) (c + r.1 • y) /
      S19.fieldUnit p.ξ.1 (Q p) g r.1 c) ^ q ≤
        (S19.pairInternal (E (gm g)).toExtMetric K₀ x y) ^ q := by
    filter_upwards [hsim] with g hgs
    apply ENNReal.rpow_le_rpow _ hq
    set σ := r.1 ^ (p.ξ.1 * Q p) * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r.1 c)
      with hσdef
    have hσ : 0 < σ := mul_pos (Real.rpow_pos_of_pos r.2 _) (Real.exp_pos _)
    have hunit : S19.fieldUnit p.ξ.1 (Q p) g r.1 c = ENNReal.ofReal σ := rfl
    let e : Space p.d ≃ Space p.d :=
      { toFun := fun x => c + r.1 • x
        invFun := fun y => r.1⁻¹ • (y - c)
        left_inv := fun x => by
          simp only [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ r.2.ne', one_smul]
        right_inv := fun y => by
          simp only [smul_smul, mul_inv_cancel₀ r.2.ne', one_smul, add_sub_cancel] }
    have hD : ∀ x y, (E g).toExtMetric (e x, e y) =
        ENNReal.ofReal σ * (E (gm g)).toExtMetric (x, y) := fun x y => hgs x y
    have hle := s19sv133_pairInternal_le_of_similarity e hσ hD hK x y
    rw [hunit]
    exact ENNReal.div_le_of_le_mul (by rw [mul_comm]; exact hle)
  calc ∫⁻ g, (S19.pairInternal (E g).toExtMetric K (c + r.1 • x) (c + r.1 • y) /
        S19.fieldUnit p.ξ.1 (Q p) g r.1 c) ^ q ∂μ
      ≤ ∫⁻ g, (S19.pairInternal (E (gm g)).toExtMetric K₀ x y) ^ q ∂μ := lintegral_mono_ae hpt
    _ = ∫⁻ g, (S19.pairInternal (E g).toExtMetric K₀ x y) ^ q ∂(μ.map gm) :=
        (lintegral_map hGm hg).symm
    _ = ∫⁻ g, (S19.pairInternal (E g).toExtMetric K₀ x y) ^ q ∂μ := by rw [hmap]

end Transport

/-! ### One configuration: Theorem 11.1(3) for the coupled limit at scale one -/

section Base

variable {p : Parameters}

/-- **The base moment.** For a canonical rule under `0 < Q`, one order `q > 0` (fixed first) such that
for every open connected `V`, points `x, y ∈ V` and compact `K ⊇ V`, the internal distance in `K`
between `x` and `y` has a finite `q`-th moment under the normalized law. From Theorem 11.1(3) for
the coupling that represents the rule (`S14.s10l_raw_upper_moment` at scale `1`, centre `0`,
region `K`), the normalization `h₁(0) = 0` and the positive constant profile `c₁`. -/
theorem s19sv133_base_moment (hQ : 0 < Q p) {E : Rule p} (hcan : Canonical p E) :
    ∃ q : ℝ, 0 < q ∧ ∀ V : TopologicalSpace.Opens (Space p.d), IsConnected (V : Set (Space p.d)) →
      ∀ x y : Space p.d, x ∈ V → y ∈ V → ∀ K : Set (Space p.d), IsCompact K →
        (V : Set (Space p.d)) ⊆ K → ∃ M : ℝ≥0∞, M ≠ ⊤ ∧
          ∫⁻ g, (S19.pairInternal (E g).toExtMetric K x y) ^ q
            ∂(HigherDimLQGMetric.normLGFLaw p.d) ≤ M := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨-, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have est : UniformEstimates p := s09_uniformEstimates_holds p hQ
  obtain ⟨q, hq, hmom⟩ := S14.s10l_raw_upper_moment est
  refine ⟨q, hq, fun V hV x y hx hy K hK hVK => ?_⟩
  obtain ⟨M, hM, hbound⟩ := hmom V hV x y hx hy K hK hVK
  obtain ⟨hB, ε, C, hC, hEC⟩ := hcan
  have hε0 : Tendsto (fun n => (ε n).1) atTop (𝓝 0) := tendsto_comap_iff.mp hC.1
  set c₁ : ℝ := s10lProfile p ε 1 with hc₁def
  have hc₁ : 0 < c₁ := s10lProfile_pos p est hε0 one_pos
  have hc₁0 : ENNReal.ofReal c₁ ≠ 0 := (ENNReal.ofReal_pos.mpr hc₁).ne'
  have hbase := hbound ε C hC ⟨1, one_pos⟩ 0 K (by
    rintro _ ⟨u, hu, rfl⟩
    simpa using hu)
  have hxK : x ∈ K := hVK hx
  have hyK : y ∈ K := hVK hy
  have hmeasF := hC.2.2.2.1
  have hmapF : C.P.map C.field = HigherDimLQGMetric.normLGFLaw p.d := hC.2.2.2.2.1
  have hF : Measurable fun g : Distribution p.d => (S19.pairInternal (E g).toExtMetric K x y) ^ q :=
    (s19sv133_measurable_pairInternal hB hK x y).pow_const q
  have hsph : ∀ᵐ ω ∂C.P, HigherDimLQGMetric.sphereAvg (C.field ω) 1 0 = 0 := by
    refine ae_of_ae_map hmeasF.aemeasurable (p := fun g => HigherDimLQGMetric.sphereAvg g 1 0 = 0) ?_
    rw [hmapF]
    exact hnorm.2
  refine ⟨ENNReal.ofReal c₁ ^ q * M, ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top) hM, ?_⟩
  have hpt : ∀ᵐ ω ∂C.P, (S19.pairInternal (E (C.field ω)).toExtMetric K x y) ^ q =
      ENNReal.ofReal c₁ ^ q * ((C.metric ω).toExtMetric.weightedDistOn (fun _ => 1) K
        (0 + (⟨1, one_pos⟩ : Scale).1 • x, 0 + (⟨1, one_pos⟩ : Scale).1 • y) /
        ENNReal.ofReal (s10lProfile p ε (⟨1, one_pos⟩ : Scale).1 * Real.exp (p.ξ.1 *
          HigherDimLQGMetric.sphereAvg (C.field ω) (⟨1, one_pos⟩ : Scale).1 0))) ^ q := by
    filter_upwards [hEC, hsph] with ω hω hs
    have hs' : HigherDimLQGMetric.sphereAvg (C.field ω) (⟨1, one_pos⟩ : Scale).1 0 = 0 := hs
    rw [hs', mul_zero, Real.exp_zero, mul_one, ← ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    congr 1
    have hpi : S19.pairInternal (C.metric ω).toExtMetric K x y =
        (C.metric ω).toExtMetric.weightedDistOn (fun _ => 1) K (x, y) := by
      unfold S19.pairInternal
      simp only [hxK, hyK, and_self, dite_true]
      rw [weightedDistOn_one_eq_internalEDist]
      rfl
    have hc1 : s10lProfile p ε (⟨1, one_pos⟩ : Scale).1 = c₁ := rfl
    rw [hω, hpi, hc1, mul_comm, ENNReal.div_mul_cancel hc₁0 ENNReal.ofReal_ne_top]
    simp only [zero_add, one_smul]
  calc ∫⁻ g, (S19.pairInternal (E g).toExtMetric K x y) ^ q ∂(HigherDimLQGMetric.normLGFLaw p.d)
      = ∫⁻ ω, (S19.pairInternal (E (C.field ω)).toExtMetric K x y) ^ q ∂C.P := by
        rw [← hmapF, lintegral_map hF hmeasF]
    _ = ∫⁻ ω, ENNReal.ofReal c₁ ^ q * ((C.metric ω).toExtMetric.weightedDistOn (fun _ => 1) K
        (0 + (⟨1, one_pos⟩ : Scale).1 • x, 0 + (⟨1, one_pos⟩ : Scale).1 • y) /
        ENNReal.ofReal (s10lProfile p ε (⟨1, one_pos⟩ : Scale).1 * Real.exp (p.ξ.1 *
          HigherDimLQGMetric.sphereAvg (C.field ω) (⟨1, one_pos⟩ : Scale).1 0))) ^ q ∂C.P :=
        lintegral_congr_ae hpt
    _ = ENNReal.ofReal c₁ ^ q * ∫⁻ ω, ((C.metric ω).toExtMetric.weightedDistOn (fun _ => 1) K
        (0 + (⟨1, one_pos⟩ : Scale).1 • x, 0 + (⟨1, one_pos⟩ : Scale).1 • y) /
        ENNReal.ofReal (s10lProfile p ε (⟨1, one_pos⟩ : Scale).1 * Real.exp (p.ξ.1 *
          HigherDimLQGMetric.sphereAvg (C.field ω) (⟨1, one_pos⟩ : Scale).1 0))) ^ q ∂C.P :=
        lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top)
    _ ≤ ENNReal.ofReal c₁ ^ q * M := by gcongr

end Base

/-! ### The base configurations: open sup-norm balls -/

section Balls

variable {d : ℕ}

/-- The open sup-norm ball `{|x|∞ < R}` as an open set. -/
def s19sv133Open (d : ℕ) (R : ℝ) : TopologicalSpace.Opens (Space d) :=
  ⟨{x | linfDist 0 x < R}, isOpen_lt (HigherDimLQGMetric.DGZ.continuous_linfDist 0) continuous_const⟩

theorem s19sv133_mem_open {R : ℝ} {x : Space d} : x ∈ s19sv133Open d R ↔ linfDist 0 x < R :=
  Iff.rfl

/-- Open sup-norm balls of positive radius are connected (convex and nonempty). -/
theorem s19sv133Open_isConnected {R : ℝ} (hR : 0 < R) :
    IsConnected ((s19sv133Open d R : Set (Space d))) := by
  apply Convex.isConnected
  · intro x hx y hy a b ha hb hab
    show linfDist 0 (a • x + b • y) < R
    have hx' : linfDist 0 x < R := hx
    have hy' : linfDist 0 y < R := hy
    rw [s19_linfDist_eq] at hx' hy' ⊢
    simp only [sub_zero, WithLp.ofLp_add, WithLp.ofLp_smul] at hx' hy' ⊢
    have hR' : a * R + b * R = R := by rw [← add_mul, hab, one_mul]
    calc ‖a • (WithLp.ofLp x : Fin d → ℝ) + b • (WithLp.ofLp y : Fin d → ℝ)‖
        ≤ ‖a • (WithLp.ofLp x : Fin d → ℝ)‖ + ‖b • (WithLp.ofLp y : Fin d → ℝ)‖ := norm_add_le _ _
      _ = a * ‖(WithLp.ofLp x : Fin d → ℝ)‖ + b * ‖(WithLp.ofLp y : Fin d → ℝ)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ < R := by
          rcases ha.eq_or_lt with h0 | ha'
          · subst h0
            have hb1 : b = 1 := by linarith
            subst hb1
            simpa using hy'
          · have h1 := mul_lt_mul_of_pos_left hx' ha'
            have h2 := mul_le_mul_of_nonneg_left hy'.le hb
            linarith
  · exact ⟨0, show linfDist 0 0 < R by rw [HigherDimLQGMetric.DGZ.linfDist_self]; exact hR⟩

theorem s19sv133_open_subset_closed (R : ℝ) :
    ((s19sv133Open d R : Set (Space d))) ⊆ {x | linfDist 0 x ≤ R} :=
  fun x hx => show linfDist 0 x ≤ R from le_of_lt hx

/-- `|3 e₁|∞ ≤ 3`. -/
theorem s19sv133_linfDist_three_e₁ : linfDist 0 ((3 : ℝ) • HigherDimLFPP.e₁ d) ≤ 3 := by
  apply s19_linfDist_le_of_forall (by norm_num)
  intro i
  rw [PiLp.zero_apply, sub_zero]
  change |((3 : ℝ) • (WithLp.ofLp (HigherDimLFPP.e₁ d) : Fin d → ℝ)) i| ≤ 3
  rw [Pi.smul_apply, smul_eq_mul, HigherDimLFPP.e₁_ofLp]
  split_ifs <;> norm_num

/-- `|t δ|∞ ≤ |t|` for an integer vector `δ ∈ {−1,0,1}^d` (as the grid point `s19GridPt 1 δ`). -/
theorem s19sv133_linfDist_smul_grid {δ : Fin d → ℤ} (hδ : ∀ i, |δ i| ≤ 1) (t : ℝ) :
    linfDist 0 (t • s19GridPt 1 δ) ≤ |t| := by
  apply s19_linfDist_le_of_forall (abs_nonneg t)
  intro i
  rw [PiLp.zero_apply, sub_zero, PiLp.smul_apply, s19GridPt_apply, smul_eq_mul, one_mul, abs_mul]
  have h : |((δ i : ℤ) : ℝ)| ≤ 1 := by
    rw [← Int.cast_abs]; exact_mod_cast hδ i
  nlinarith [abs_nonneg t, abs_nonneg ((δ i : ℤ) : ℝ)]

/-- The affine map `y ↦ z + ρ y` on `a + t b`. -/
theorem s19sv133_aff_add_smul (z : Space d) {ρ : ℝ} (hρ : ρ ≠ 0) (a b : Space d) (t : ℝ) :
    s19Aff z hρ (a + t • b) = s19Aff z hρ a + (ρ * t) • b := by
  rw [s19Aff_apply, s19Aff_apply, smul_add, smul_smul, add_assoc]

/-- `|(a + t x) − a|∞ = |t| |x|∞`. -/
theorem s19sv133_linfDist_add_smul (a x : Space d) (t : ℝ) :
    linfDist a (a + t • x) = |t| * linfDist 0 x := by
  rw [s19_linfDist_eq, s19_linfDist_eq, add_sub_cancel_left, sub_zero, WithLp.ofLp_smul, norm_smul,
    Real.norm_eq_abs]

end Balls

/-! ### The mesh: every patch and every edge is an image of a base configuration -/

section Mesh

variable {p : Parameters}

/-- The set of king-move offsets `{−1,0,1}^d`. -/
def s19sv133Offsets (d : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d => Finset.Icc (-1 : ℤ) 1

theorem s19sv133_mem_offsets {d : ℕ} {δ : Fin d → ℤ} :
    δ ∈ s19sv133Offsets d ↔ ∀ i, |δ i| ≤ 1 := by
  simp only [s19sv133Offsets, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

/-- Edge boxes of SV-19.13's mesh are compact. -/
theorem s19sv133_isCompact_box {d : ℕ} (M : ℕ → S19ShellMeshData) (j : ℕ) (v w : Fin d → ℤ) :
    IsCompact (s19FamBox M j s(v, w)) := by
  have : s19FamBox M j s(v, w) =
      {x | linfDist ((M j).anchor v) x ≤ 2 * (M j).η} ∪
        {x | linfDist ((M j).anchor w) x ≤ 2 * (M j).η} := by
    ext x
    simp only [s19FamBox, Sym2.mem_iff, mem_ofPred_eq, mem_union]
    constructor
    · rintro ⟨n, rfl | rfl, hx⟩
      · exact Or.inl hx
      · exact Or.inr hx
    · rintro (hx | hx)
      · exact ⟨v, Or.inl rfl, hx⟩
      · exact ⟨w, Or.inr rfl, hx⟩
  rw [this]
  exact (s19_isCompact_linfBall _ _).union (s19_isCompact_linfBall _ _)

/-- **SV-13.3 on any SV-19.13 mesh, at any centre and scale**, for a canonical strong rule. The
patch units are `fieldUnit ξ Q g (ρ η_j)` at the actual anchors and the edge units
`fieldUnit ξ Q g (ρ · 2η_j)` at the actual midpoints. -/
theorem s19sv133_mesh {E : Rule p} (hcan : Canonical p E) (hE : Strong p E)
    (M : ℕ → S19ShellMeshData) (z : Space p.d) {ρ : ℝ} (hρ : 0 < ρ) :
    S19.SV13_3PointMomentInput (HigherDimLQGMetric.normLGFLaw p.d) (fun g => (E g).toExtMetric)
      (s19FamV (d := p.d) M) (s19FamEd (d := p.d) M)
      (fun j v => s19Aff z hρ.ne' '' s19FamBuf M j v)
      (fun j v => s19Aff z hρ.ne' (s19FamU M j v))
      (fun j v => s19Aff z hρ.ne' (s19FamU' M j v))
      (fun j e => s19Aff z hρ.ne' '' s19FamBox M j e)
      (fun j v g => S19.fieldUnit p.ξ.1 (Q p) g (ρ * ((M j).η : ℝ))
        (s19Centers z hρ.ne' M j (Sum.inl v)))
      (fun j e g => S19.fieldUnit p.ξ.1 (Q p) g (ρ * (2 * ((M j).η : ℝ)))
        (s19Centers z hρ.ne' M j (Sum.inr e))) := by
  obtain ⟨q, hq, hbase⟩ := s19sv133_base_moment hE.1 hcan
  have hB : BorelRule E := hcan.1
  -- the patch base configuration: `0` and `3e₁` in `|x|∞ ≤ 4`
  set e1 : Space p.d := (3 : ℝ) • HigherDimLFPP.e₁ p.d with he1
  set KP : Set (Space p.d) := {x | linfDist 0 x ≤ 4} with hKP
  have hKPc : IsCompact KP := s19_isCompact_linfBall 0 4
  obtain ⟨MP, hMP, hP⟩ := hbase (s19sv133Open p.d 4) (s19sv133Open_isConnected (by norm_num)) 0 e1
    (show linfDist 0 (0 : Space p.d) < 4 by rw [HigherDimLQGMetric.DGZ.linfDist_self]; norm_num)
    (show linfDist 0 e1 < 4 from lt_of_le_of_lt s19sv133_linfDist_three_e₁ (by norm_num))
    KP hKPc (s19sv133_open_subset_closed 4)
  -- the edge base configurations: `∓δ/4` in `|x|∞ ≤ 3/4`, one for each offset `δ ∈ {−1,0,1}^d`
  set KE : Set (Space p.d) := {x | linfDist 0 x ≤ 3 / 4} with hKE
  have hKEc : IsCompact KE := s19_isCompact_linfBall 0 (3 / 4)
  have hEb : ∀ δ ∈ s19sv133Offsets p.d, ∃ Mδ : ℝ≥0∞, Mδ ≠ ⊤ ∧
      ∫⁻ g, (S19.pairInternal (E g).toExtMetric KE ((-(1 / 4 : ℝ)) • s19GridPt 1 δ)
        ((1 / 4 : ℝ) • s19GridPt 1 δ)) ^ q ∂(HigherDimLQGMetric.normLGFLaw p.d) ≤ Mδ := by
    intro δ hδ
    have hδ' := s19sv133_mem_offsets.mp hδ
    have hm : ∀ t : ℝ, |t| = 1 / 4 → t • s19GridPt 1 δ ∈ s19sv133Open p.d (3 / 4) := by
      intro t ht
      exact lt_of_le_of_lt (s19sv133_linfDist_smul_grid hδ' t) (by rw [ht]; norm_num)
    exact hbase (s19sv133Open p.d (3 / 4)) (s19sv133Open_isConnected (by norm_num)) _ _
      (hm _ (by norm_num [abs_neg])) (hm _ (by norm_num)) KE hKEc (s19sv133_open_subset_closed _)
  choose! ME hME using hEb
  have hMEt : ∑ δ ∈ s19sv133Offsets p.d, ME δ ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun δ hδ => (hME δ hδ).1
  refine ⟨q, hq, MP + ∑ δ ∈ s19sv133Offsets p.d, ME δ,
    lt_top_iff_ne_top.mpr (ENNReal.add_ne_top.mpr ⟨hMP, hMEt⟩), ?_, ?_⟩
  · -- patches
    intro j v _
    have hη : 0 < ((M j).η : ℝ) := (M j).η_pos
    set c : Space p.d := s19Aff z hρ.ne' ((M j).anchor v) with hc
    let r : Scale := ⟨ρ * (M j).η, mul_pos hρ hη⟩
    have hbufc : IsCompact (s19Aff z hρ.ne' '' s19FamBuf M j v) :=
      (s19_isCompact_linfBall ((M j).anchor v) (4 * (M j).η)).image (s19Aff z hρ.ne').continuous
    refine ⟨((s19sv133_measurable_pairInternal hB hbufc _ _).div
      (s19sv133_measurable_fieldUnit _ _ _ _)).aemeasurable, ?_⟩
    have hu : s19Aff z hρ.ne' (s19FamU M j v) = c + r.1 • (0 : Space p.d) := by
      rw [smul_zero, add_zero]; rfl
    have hu' : s19Aff z hρ.ne' (s19FamU' M j v) = c + r.1 • e1 := by
      have : s19FamU' M j v = (M j).anchor v + ((M j).η : ℝ) • e1 := by
        rw [s19FamU', he1, smul_smul, mul_comm]
      rw [this, s19sv133_aff_add_smul]
    have hsub : (fun x => c + r.1 • x) '' KP ⊆ s19Aff z hρ.ne' '' s19FamBuf M j v := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨(M j).anchor v + ((M j).η : ℝ) • x, ?_, s19sv133_aff_add_smul _ _ _ _ _⟩
      show linfDist ((M j).anchor v) ((M j).anchor v + ((M j).η : ℝ) • x) ≤ 4 * (M j).η
      have hx' : linfDist 0 x ≤ 4 := hx
      rw [s19sv133_linfDist_add_smul, abs_of_pos hη]
      nlinarith
    have hunit : ∀ g, S19.fieldUnit p.ξ.1 (Q p) g (ρ * ((M j).η : ℝ))
        (s19Centers z hρ.ne' M j (Sum.inl v)) = S19.fieldUnit p.ξ.1 (Q p) g r.1 c := fun g => rfl
    simp only [hunit, hu, hu']
    calc _ ≤ _ := s19sv133_transport hE r c hKPc hsub 0 e1 hq.le
      _ ≤ MP := hP
      _ ≤ MP + ∑ δ ∈ s19sv133Offsets p.d, ME δ := le_self_add
  · -- edges
    intro j e he
    simp only [s19FamEd, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at he
    obtain ⟨⟨n, n'⟩, ⟨-, hadj⟩, rfl⟩ := he
    have hη : 0 < ((M j).η : ℝ) := (M j).η_pos
    set δ : Fin p.d → ℤ := n' - n with hδdef
    have hδ : ∀ i, |δ i| ≤ 1 := fun i => by
      rw [hδdef, Pi.sub_apply, abs_sub_comm]; exact hadj.2.2.2 i
    have hδm : δ ∈ s19sv133Offsets p.d := s19sv133_mem_offsets.mpr hδ
    set mid : Space p.d := s19EdgeMid (M j) s(n, n') with hmid
    have hmid' : mid = (1 / 2 : ℝ) • ((M j).anchor n + (M j).anchor n') := rfl
    set c : Space p.d := s19Aff z hρ.ne' mid with hc
    let r : Scale := ⟨ρ * (2 * (M j).η), mul_pos hρ (by positivity)⟩
    have hboxc : IsCompact (s19Aff z hρ.ne' '' s19FamBox M j s(n, n')) :=
      (s19sv133_isCompact_box M j n n').image (s19Aff z hρ.ne').continuous
    refine ⟨((s19sv133_measurable_pairInternal hB hboxc _ _).div
      (s19sv133_measurable_fieldUnit _ _ _ _)).aemeasurable, ?_⟩
    -- the anchors in the normalized coordinates of the edge
    have han : (M j).anchor n = mid + (2 * ((M j).η : ℝ)) • ((-(1 / 4 : ℝ)) • s19GridPt 1 δ) := by
      rw [hmid']
      ext i
      simp only [S19ShellMeshData.anchor, PiLp.add_apply, PiLp.smul_apply, s19GridPt_apply,
        smul_eq_mul, hδdef, Pi.sub_apply, Int.cast_sub]
      ring
    have han' : (M j).anchor n' = mid + (2 * ((M j).η : ℝ)) • ((1 / 4 : ℝ) • s19GridPt 1 δ) := by
      rw [hmid']
      ext i
      simp only [S19ShellMeshData.anchor, PiLp.add_apply, PiLp.smul_apply, s19GridPt_apply,
        smul_eq_mul, hδdef, Pi.sub_apply, Int.cast_sub]
      ring
    have hu : s19Aff z hρ.ne' (s19FamU M j n) = c + r.1 • ((-(1 / 4 : ℝ)) • s19GridPt 1 δ) := by
      rw [s19FamU, han, s19sv133_aff_add_smul]
    have hu' : s19Aff z hρ.ne' (s19FamU M j n') = c + r.1 • ((1 / 4 : ℝ) • s19GridPt 1 δ) := by
      rw [s19FamU, han', s19sv133_aff_add_smul]
    have hsub : (fun x => c + r.1 • x) '' KE ⊆ s19Aff z hρ.ne' '' s19FamBox M j s(n, n') := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨mid + (2 * ((M j).η : ℝ)) • x, ⟨n, Sym2.mem_mk_left n n', ?_⟩,
        s19sv133_aff_add_smul _ _ _ _ _⟩
      have hx' : linfDist 0 x ≤ 3 / 4 := hx
      have h0 : linfDist 0 ((-(1 / 4 : ℝ)) • s19GridPt 1 δ) ≤ 1 / 4 := by
        have := s19sv133_linfDist_smul_grid hδ (-(1 / 4 : ℝ))
        rwa [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at this
      have htri := s19_linfDist_triangle ((-(1 / 4 : ℝ)) • s19GridPt 1 δ) 0 x
      rw [s19_linfDist_comm _ 0] at htri
      have hscale : linfDist ((M j).anchor n) (mid + (2 * ((M j).η : ℝ)) • x) =
          (2 * ((M j).η : ℝ)) * linfDist ((-(1 / 4 : ℝ)) • s19GridPt 1 δ) x := by
        rw [han]
        have h2 : (2 * ((M j).η : ℝ)) ≠ 0 := by positivity
        have := s19_linfDist_aff mid h2 ((-(1 / 4 : ℝ)) • s19GridPt 1 δ) x
        rw [s19Aff_apply, s19Aff_apply, abs_of_pos (by positivity)] at this
        exact this
      rw [hscale]
      nlinarith
    have hunit : ∀ g, S19.fieldUnit p.ξ.1 (Q p) g (ρ * (2 * ((M j).η : ℝ)))
        (s19Centers z hρ.ne' M j (Sum.inr s(n, n'))) = S19.fieldUnit p.ξ.1 (Q p) g r.1 c :=
      fun g => rfl
    simp only [hunit, S19.edgeInternal_mk, hu, hu']
    calc _ ≤ _ := s19sv133_transport hE r c hKEc hsub _ _ hq.le
      _ ≤ ME δ := (hME δ hδm).2
      _ ≤ ∑ δ' ∈ s19sv133Offsets p.d, ME δ' := Finset.single_le_sum (fun _ _ => bot_le) hδm
      _ ≤ MP + ∑ δ' ∈ s19sv133Offsets p.d, ME δ' := le_add_self

end Mesh

/-! ### The target: SV-19.13's shell family, as `T4ShellInputsAt` consumes it -/

section Target

/-- **SV-13.3 for the shell family at any centre `z` and scale `ρ`**, verbatim the third conjunct of
`T4ShellInputsAt p Ecan r n₀ hr0 hmono hgap hn₀ z hρ`, for a canonical strong rule. -/
theorem s19_sv133_holds_at (p : Parameters) {Ecan : Rule p} (hcan : Canonical p Ecan)
    (hE : Strong p Ecan) (r : ℕ → ℝ) {a : ℝ} (n₀ : ℕ) (hr0 : 0 < r 0) (hmono : Monotone r)
    (hgap : ∀ j, a * (1 / 2 : ℝ) ^ j ≤ r (j + 1) - r j) (hn₀ : 16 * (1 / 2 : ℝ) ^ n₀ ≤ a)
    (z : Space p.d) {ρ : ℝ} (hρ : 0 < ρ) :
    S19.SV13_3PointMomentInput (HigherDimLQGMetric.normLGFLaw p.d) (fun g => (Ecan g).toExtMetric)
      (s19FamV (d := p.d) (s19FamilyMesh r n₀ hr0 hmono hgap hn₀))
      (s19FamEd (d := p.d) (s19FamilyMesh r n₀ hr0 hmono hgap hn₀))
      (fun j v => s19Aff z hρ.ne' '' s19FamBuf (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j v)
      (fun j v => s19Aff z hρ.ne' (s19FamU (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j v))
      (fun j v => s19Aff z hρ.ne' (s19FamU' (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j v))
      (fun j e => s19Aff z hρ.ne' '' s19FamBox (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j e)
      (fun j v g => S19.fieldUnit p.ξ.1 (Q p) g
        (ρ * s19FamDelta (d := p.d) r n₀ hr0 hmono hgap hn₀ j (Sum.inl v))
        (s19Centers z hρ.ne' (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j (Sum.inl v)))
      (fun j e g => S19.fieldUnit p.ξ.1 (Q p) g
        (ρ * s19FamDelta (d := p.d) r n₀ hr0 hmono hgap hn₀ j (Sum.inr e))
        (s19Centers z hρ.ne' (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j (Sum.inr e))) :=
  s19sv133_mesh hcan hE _ z hρ

/-- **S19-SV133: SV-13.3 (the deterministic-point positive moment) for the canonical rule at centre
`0`, scale `1`**, for every admissible shell family (in particular every family with radii in
`(r₀, 15/4)`), exactly the third conjunct of `T4ShellInputsAt p Ecan r n₀ hr0 hmono hgap hn₀ 0
one_pos`. `0 < Q p` is part of `Strong p Ecan`. -/
theorem s19_sv133_holds (p : Parameters) {Ecan : Rule p} (hcan : Canonical p Ecan)
    (hE : Strong p Ecan) (r : ℕ → ℝ) {a : ℝ} (n₀ : ℕ) (hr0 : 0 < r 0) (hmono : Monotone r)
    (hgap : ∀ j, a * (1 / 2 : ℝ) ^ j ≤ r (j + 1) - r j) (hn₀ : 16 * (1 / 2 : ℝ) ^ n₀ ≤ a) :
    S19.SV13_3PointMomentInput (HigherDimLQGMetric.normLGFLaw p.d) (fun g => (Ecan g).toExtMetric)
      (s19FamV (d := p.d) (s19FamilyMesh r n₀ hr0 hmono hgap hn₀))
      (s19FamEd (d := p.d) (s19FamilyMesh r n₀ hr0 hmono hgap hn₀))
      (fun j v => s19Aff 0 (one_pos : (0 : ℝ) < 1).ne' ''
        s19FamBuf (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j v)
      (fun j v => s19Aff 0 (one_pos : (0 : ℝ) < 1).ne'
        (s19FamU (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j v))
      (fun j v => s19Aff 0 (one_pos : (0 : ℝ) < 1).ne'
        (s19FamU' (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j v))
      (fun j e => s19Aff 0 (one_pos : (0 : ℝ) < 1).ne' ''
        s19FamBox (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j e)
      (fun j v g => S19.fieldUnit p.ξ.1 (Q p) g
        (1 * s19FamDelta (d := p.d) r n₀ hr0 hmono hgap hn₀ j (Sum.inl v))
        (s19Centers 0 (one_pos : (0 : ℝ) < 1).ne'
          (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j (Sum.inl v)))
      (fun j e g => S19.fieldUnit p.ξ.1 (Q p) g
        (1 * s19FamDelta (d := p.d) r n₀ hr0 hmono hgap hn₀ j (Sum.inr e))
        (s19Centers 0 (one_pos : (0 : ℝ) < 1).ne'
          (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j (Sum.inr e))) :=
  s19_sv133_holds_at p hcan hE r n₀ hr0 hmono hgap hn₀ 0 one_pos

/-- **The consumer's named input with SV-13.3 discharged**: for a canonical strong rule,
`T4ShellInputsAt … 0 one_pos` (T4-ShellProb's input at centre `0`, scale `1`) follows from its other
two conjuncts, U3 and (13.1) on the patch templates. -/
theorem s19sv133_t4ShellInputsAt (p : Parameters) {Ecan : Rule p} (hcan : Canonical p Ecan)
    (hE : Strong p Ecan) (r : ℕ → ℝ) {a : ℝ} (n₀ : ℕ) (hr0 : 0 < r 0) (hmono : Monotone r)
    (hgap : ∀ j, a * (1 / 2 : ℝ) ^ j ≤ r (j + 1) - r j) (hn₀ : 16 * (1 / 2 : ℝ) ^ n₀ ≤ a)
    (hU3 : ∃ (L : Type) (_ : TopologicalSpace L) (_ : PolishSpace L) (_ : MeasurableSpace L)
      (_ : BorelSpace L) (loc : Distribution p.d → L) (Rl : L → ExtMetric (Space p.d)),
      S19.U3LocalReconstructionInput loc Rl (fun g => (Ecan g).toExtMetric))
    (hcore : ∃ Y : ℕ × (Fin p.d → ℤ) → ℝ → Distribution p.d → ℝ≥0∞,
      S19.SV13_2CoreConnectionInput (HigherDimLQGMetric.normLGFLaw p.d)
        (fun g => (Ecan g).toExtMetric)
        (s19FamV (d := p.d) (s19FamilyMesh r n₀ hr0 hmono hgap hn₀))
        (fun j v => s19Aff 0 (one_pos : (0 : ℝ) < 1).ne' ''
          s19FamBuf (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j v)
        (fun j v => S19.codeArm (s19PatchCodes 0 one_pos
          (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j v))
        (fun j v g => S19.fieldUnit p.ξ.1 (Q p) g
          (1 * s19FamDelta (d := p.d) r n₀ hr0 hmono hgap hn₀ j (Sum.inl v))
          (s19Centers 0 (one_pos : (0 : ℝ) < 1).ne'
            (s19FamilyMesh r n₀ hr0 hmono hgap hn₀) j (Sum.inl v))) Y) :
    T4ShellInputsAt p Ecan r n₀ hr0 hmono hgap hn₀ 0 one_pos := by
  obtain ⟨Y, hY⟩ := hcore
  exact ⟨hU3, Y, hY, s19_sv133_holds p hcan hE r n₀ hr0 hmono hgap hn₀⟩

end Target

end PositiveQMetric

#print axioms PositiveQMetric.s19sv133_measurable_pairInternal
#print axioms PositiveQMetric.s19sv133_pairInternal_le_of_similarity
#print axioms PositiveQMetric.s19sv133_transport
#print axioms PositiveQMetric.s19sv133_base_moment
#print axioms PositiveQMetric.s19sv133Open_isConnected
#print axioms PositiveQMetric.s19sv133_mesh
#print axioms PositiveQMetric.s19_sv133_holds_at
#print axioms PositiveQMetric.s19_sv133_holds
#print axioms PositiveQMetric.s19sv133_t4ShellInputsAt
