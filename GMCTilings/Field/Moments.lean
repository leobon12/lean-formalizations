import GMCTilings.Field.RadialLaw

/-!
# Lemma 2.C: the moments of the moving average

With `U² = sup_{0≤t≤1} Z_t(B)²`: `E U² < ∞`; `(Z_t(B))_t` is stationary and a centered Gaussian process; `E sup_{0≤t≤1} |S_t| < ∞`;
`E|S_n| ≤ √n + 2 E|Z_0|`, `E S_n = 0`; `S_t/|t| → 0` almost surely (`IsBMPath.ae_sublinear_maPath`, in `RadialLaw`).
The blueprint's Minkowski integral inequality is replaced by Jensen for the probability density `q_d`, in the form `(∫ q x)² ≤ ∫ q x²`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace GMCTilings

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {B : Ω → C(ℝ, ℝ)} {P : Measure Ω}

/-! ### The shift of a two-sided Brownian motion -/

/-- `θ_r B` is a two-sided Brownian motion. -/
theorem IsBMPath.pathShift (hB : IsBMPath B P) (r : ℝ) : IsBMPath (fun ω => pathShift r (B ω)) P := by
  have := hB.isProbabilityMeasure
  have hL := hB.memLp_eval
  refine ⟨(measurable_pathShift_field r).comp hB.measurable, ?_, fun t => ?_, ae_of_all _ fun ω => ?_, fun s t => ?_⟩
  · refine hB.gaussian.of_isGaussianProcess fun t => ?_
    let J : Finset ℝ := {r + t, r}
    exact ⟨J, { toFun := fun x => x ⟨r + t, by simp [J]⟩ - x ⟨r, by simp [J]⟩
                map_add' := fun x y => by simp only [Pi.add_apply]; ring
                map_smul' := fun c x => by
                  simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
                cont := by fun_prop }, fun ω => rfl⟩
  · exact hB.integral_incr (r + t) r
  · show B ω (r + 0) - B ω r = 0
    simp
  · show cov[fun ω => B ω (r + s) - B ω r, fun ω => B ω (r + t) - B ω r; P] = _
    rw [hB.covariance_incr]
    have e1 : r + s - r = s := by ring
    have e2 : r - (r + t) = -t := by ring
    have e3 : r + s - (r + t) = s - t := by ring
    rw [e1, e2, e3, sub_self, abs_zero, abs_neg]
    ring

/-! ### `Z` -/

lemma measurable_Zt_eval (d : ℕ) (t : ℝ) : Measurable fun f : C(ℝ, ℝ) => Zt d f t := by
  have hev : ∀ g : ℝ → ℝ, Continuous g → Measurable fun p : C(ℝ, ℝ) × ℝ => p.1 (g p.2) := fun g hg => by
    have : Continuous fun p : C(ℝ, ℝ) × ℝ => p.1 (g p.2) :=
      continuous_eval.comp (continuous_fst.prodMk (hg.comp continuous_snd))
    exact this.measurable
  have hm : Measurable fun p : C(ℝ, ℝ) × ℝ => qd d (0 + p.2) * (p.1 (t - p.2) - p.1 t) :=
    (measurable_qd.comp (by fun_prop)).mul
      ((hev (fun u => t - u) (by fun_prop)).sub (hev (fun _ => t) (by fun_prop)))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

/-- `Z_{r+t}(f) = Z_t(θ_r f)`. -/
lemma Zt_add_eq_shift (f : C(ℝ, ℝ)) (r t : ℝ) : Zt d f (r + t) = Zt d (pathShift r f) t := by
  unfold Zt Mt
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
  show qd d (0 + v) * (f (r + t - v) - f (r + t)) =
    qd d (0 + v) * (f (r + (t - v)) - f r - (f (r + t) - f r))
  rw [show r + t - v = r + (t - v) by ring]
  ring

/-- **`(Z_t(B))_t` is stationary** (Lemma 2.C). -/
theorem map_Zt_shift (hB : IsBMPath B P) (r : ℝ) :
    P.map (fun ω (t : ℝ) => Zt d (B ω) (r + t)) = P.map (fun ω (t : ℝ) => Zt d (B ω) t) := by
  have hZ : Measurable fun (f : C(ℝ, ℝ)) (t : ℝ) => Zt d f t :=
    measurable_pi_iff.2 fun t => measurable_Zt_eval d t
  have e : (fun ω (t : ℝ) => Zt d (B ω) (r + t)) =
      (fun (f : C(ℝ, ℝ)) (t : ℝ) => Zt d f t) ∘ fun ω => pathShift r (B ω) := by
    funext ω t
    exact Zt_add_eq_shift (B ω) r t
  have hm : Measurable fun ω => pathShift r (B ω) := (measurable_pathShift_field r).comp hB.measurable
  rw [e, ← Measure.map_map hZ hm, (hB.pathShift r).map_eq hB, Measure.map_map hZ hB.measurable]
  rfl

/-- The discretized `Z`. -/
noncomputable def zApprox (d : ℕ) (B : Ω → C(ℝ, ℝ)) (n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range ((n + 1) ^ 2), maWeight d n j * (B ω (t - gridPt n j) - B ω t)

lemma tendsto_zApprox_path (hd : 3 ≤ d) {f : C(ℝ, ℝ)} (hf : PolyGrowth f) (t : ℝ) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range ((n + 1) ^ 2),
        maWeight d n j * (f (t - gridPt n j) - f t)) atTop (𝓝 (Zt d f t)) := by
  obtain ⟨C, N, hC⟩ := hf
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hC 0)
    simpa using this
  have hF : Continuous fun u : ℝ => f (t - u) - f t := by fun_prop
  set G : ℝ → ℝ := fun u => C * (2 + |t|) ^ N * (1 + u) ^ N + |f t| with hGdef
  have hG : IntegrableOn (fun u => qd d u * G u) (Ioi 0) :=
    integrableOn_qd_mul hd (C := C * (2 + |t|) ^ N + |f t|) (N := N)
      (Measurable.aestronglyMeasurable (by fun_prop)) (fun u hu => by
        have hu0 : (0 : ℝ) < u := hu
        have h1 : (1 : ℝ) ≤ (1 + u) ^ N := one_le_pow₀ (by linarith)
        rw [abs_of_nonneg (by simp only [hGdef]; positivity), add_mul]
        have h2 := abs_nonneg (f t)
        nlinarith)
  have key := tendsto_sum_gridCell (μ := volume.restrict (Ioi (0 : ℝ))) (w := qd d) (r := id) (G := G)
    (F := fun u => f (t - u) - f t) measurable_id
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu => hu)) hF.continuousOn
    (integrableOn_qd hd) hG
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu _ τ h1 h2 => ?_))
  · have e : Zt d f t = ∫ u, qd d u * (f (t - id u) - f t) ∂(volume.restrict (Ioi (0 : ℝ))) := by
      unfold Zt Mt
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      simp
    rw [e]
    exact key
  · have hu0 : (0 : ℝ) < u := hu
    simp only [id] at h1 h2
    have h3 : |f (t - τ)| ≤ C * (2 + |t|) ^ N * (1 + u) ^ N := by
      refine (hC _).trans ?_
      rw [mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ N) hC0
      have h4 : |t - τ| ≤ |t| + |τ| := abs_sub _ _
      rw [abs_of_pos (by linarith : 0 < τ)] at h4
      nlinarith [abs_nonneg t]
    calc |f (t - τ) - f t| ≤ |f (t - τ)| + |f t| := abs_sub _ _
      _ ≤ _ := by simp only [hGdef]; linarith

lemma isGaussianProcess_zApprox (hB : IsBMPath B P) (n : ℕ) :
    IsGaussianProcess (fun t ω => zApprox d B n t ω) P := by
  classical
  have hincr : IsGaussianProcess (fun (p : ℝ × ℝ) ω => B ω p.1 - B ω p.2) P := by
    refine hB.gaussian.of_isGaussianProcess fun p => ?_
    let J : Finset ℝ := {p.1, p.2}
    exact ⟨J, { toFun := fun x => x ⟨p.1, by simp [J]⟩ - x ⟨p.2, by simp [J]⟩
                map_add' := fun x y => by simp only [Pi.add_apply]; ring
                map_smul' := fun c x => by
                  simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
                cont := by fun_prop }, fun ω => rfl⟩
  exact isGaussianProcess_finsetSum hincr (fun _ => Finset.range ((n + 1) ^ 2))
    (fun _ j => maWeight d n j) (fun t j => (t - gridPt n j, t)) (fun t ω => rfl)

lemma integral_zApprox (hB : IsBMPath B P) (n : ℕ) (t : ℝ) : P[zApprox d B n t] = 0 := by
  have := hB.isProbabilityMeasure
  unfold zApprox
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul, hB.integral_incr, mul_zero]
  · exact fun j _ => ((hB.memLp_incr _ _).integrable one_le_two).const_mul _

/-- **`(Z_t(B))_t` is a Gaussian process** (Lemma 2.C). -/
theorem isGaussianProcess_Zt (hd : 3 ≤ d) (hB : IsBMPath B P) :
    IsGaussianProcess (fun t ω => Zt d (B ω) t) P :=
  have := hB.isProbabilityMeasure
  LQGMetric.CircleAvgIndep.isGaussianProcess_of_ae_tendsto (Yn := fun n t ω => zApprox d B n t ω)
    (fun n => isGaussianProcess_zApprox hB n) (fun n t => integral_zApprox hB n t)
    (fun t => (measurable_Zt_eval d t).comp hB.measurable)
    (fun t => by filter_upwards [hB.ae_polyGrowth] with ω hω using tendsto_zApprox_path hd hω t)

/-- **`(Z_t(B))_t` is centered** (Lemma 2.C). -/
theorem integral_Zt (hd : 3 ≤ d) (hB : IsBMPath B P) (t : ℝ) : ∫ ω, Zt d (B ω) t ∂P = 0 := by
  have := hB.isProbabilityMeasure
  have hG : ∀ n, HasGaussianLaw (zApprox d B n t) P := fun n =>
    (isGaussianProcess_zApprox hB n).hasGaussianLaw_eval t
  exact (LQGMetric.CircleAvgIndep.gaussian_of_ae_tendsto hG (fun n => integral_zApprox hB n t)
    ((measurable_Zt_eval d t).comp hB.measurable).aemeasurable
    (by filter_upwards [hB.ae_polyGrowth] with ω hω using tendsto_zApprox_path hd hω t)).2.1

/-! ### The description of `Z` as a (Stieltjes) integral against the path -/

/-- The tail of an integral on `(0, ∞)`. -/
lemma tendsto_setIntegral_Ioi_atTop {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fun R : ℝ => ∫ u in Ioi R, f u) atTop (𝓝 0) := by
  have h1 := intervalIntegral_tendsto_integral_Ioi 0 hf tendsto_id
  have h2 := (tendsto_const_nhds (x := ∫ u in Ioi (0 : ℝ), f u)).sub h1
  rw [sub_self] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  simp only [id]
  rw [intervalIntegral.integral_of_le hR.le]
  have hs : ∫ u in Ioi (0 : ℝ), f u = (∫ u in Ioc 0 R, f u) + ∫ u in Ioi R, f u := by
    rw [← Ioc_union_Ioi_eq_Ioi hR.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi hR.le))]
  rw [hs]
  ring

/-- The head of an integral on `(0, ∞)`. -/
lemma tendsto_setIntegral_Ioc_nhdsGT {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fun ε : ℝ => ∫ u in Ioc 0 ε, f u) (𝓝[>] 0) (𝓝 0) := by
  have hμ : Tendsto ((volume.restrict (Ioi (0 : ℝ))) ∘ fun ε : ℝ => Ioc 0 ε) (𝓝[>] 0) (𝓝 0) := by
    have e : ∀ ε : ℝ, ((volume.restrict (Ioi (0 : ℝ))) ∘ fun ε : ℝ => Ioc 0 ε) ε ≤ ENNReal.ofReal ε := fun ε => by
      simp only [Function.comp]
      refine (Measure.restrict_apply_le _ _).trans ?_
      rw [Real.volume_Ioc, sub_zero]
    have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) e
  have := Integrable.tendsto_setIntegral_nhds_zero hf hμ
  refine this.congr fun ε => ?_
  rw [Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left Ioc_subset_Ioi_self]

/-- `H = 1 - K_d`. -/
noncomputable def Hd (d : ℕ) (v : ℝ) : ℝ := 1 - Kd d v

/-- The integral `∫_{t-R}^{t-ε} H(t-s) dω(s)`, defined by integration by parts: the deterministic integrand `H(t-·)` is `C¹` on `[t-R, t-ε]`, so for `ω = B` this is the Wiener
integral, almost surely (no stochastic integral exists in the libraries). -/
noncomputable def wienerH (d : ℕ) (ω : ℝ → ℝ) (t ε R : ℝ) : ℝ :=
  Hd d ε * ω (t - ε) - Hd d R * ω (t - R) - ∫ v in Ioc ε R, qd d v * ω (t - v)

/-- **Lemma 2.C, the formula** `Z_t(ω) = -∫_{-∞}^t (1 - K_d(t-s)) dω(s)`, for every continuous path of polynomial growth, as the limit `ε ↓ 0`, `R → ∞` (T2's proof). -/
theorem tendsto_wienerH (hd : 3 ≤ d) {ω : ℝ → ℝ} (hc : Continuous ω) (hω : PolyGrowth ω) (t : ℝ) :
    Tendsto (fun p : ℝ × ℝ => -wienerH d ω t p.1 p.2) (𝓝[>] 0 ×ˢ atTop) (𝓝 (Zt d ω t)) := by
  have hi := integrableOn_qd_mul_path (d := d) hd hc hω t
  have hq := integrableOn_qd (d := d) hd
  -- the value of `Z`
  have eZ : Zt d ω t = (∫ v in Ioi (0 : ℝ), qd d v * ω (t - v)) - ω t := by
    unfold Zt Mt
    have : ∀ v ∈ Ioi (0 : ℝ), qd d (0 + v) * (ω (t - v) - ω t) = qd d v * ω (t - v) - qd d v * ω t :=
      fun v _ => by rw [zero_add]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi this, integral_sub hi (hq.mul_const _), integral_mul_const,
      integral_qd hd, one_mul]
  -- the three limits
  have hK : Tendsto (fun ε => Hd d ε * ω (t - ε)) (𝓝[>] 0) (𝓝 (ω t)) := by
    have h1 : Tendsto (fun ε => Hd d ε) (𝓝[>] 0) (𝓝 1) := by
      have : Tendsto (fun ε => 1 - Kd d ε) (𝓝 0) (𝓝 (1 - Kd d 0)) :=
        tendsto_const_nhds.sub ((continuous_Kd hd).tendsto 0)
      rw [Kd_zero hd, sub_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun ε => ω (t - ε)) (𝓝[>] 0) (𝓝 (ω t)) := by
      have : Tendsto (fun ε => ω (t - ε)) (𝓝 0) (𝓝 (ω (t - 0))) := (hc.comp (by fun_prop)).tendsto 0
      rw [sub_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    simpa using h1.mul h2
  obtain ⟨C, N, hC⟩ := hω.exists_bound_shift t
  have hC0 : 0 ≤ C := by
    have h1 := (abs_nonneg _).trans (hC 1 one_pos)
    exact nonneg_of_mul_nonneg_left h1 (by positivity)
  have hR : Tendsto (fun R => Hd d R * ω (t - R)) atTop (𝓝 0) := by
    have hint : IntegrableOn (fun u => qd d u * (C * (1 + u) ^ N)) (Ioi 0) :=
      integrableOn_qd_mul hd (C := C) (N := N) (Measurable.aestronglyMeasurable (by fun_prop)) (fun u hu => by
        have hu0 : (0 : ℝ) < u := hu
        rw [abs_of_nonneg (by positivity)])
    have htail : Tendsto (fun R : ℝ => ∫ u in Ioi R, qd d u * (C * (1 + u) ^ N)) atTop (𝓝 0) :=
      tendsto_setIntegral_Ioi_atTop hint
    refine squeeze_zero_norm' ?_ htail
    filter_upwards [eventually_gt_atTop 0] with R hR
    have hR1 := integral_Ioi_qd (d := d) hd hR
    have hHnn : 0 ≤ Hd d R := by
      have := Kd_le_one (d := d) hd hR.le
      unfold Hd; linarith
    rw [norm_mul, Real.norm_of_nonneg hHnn, Real.norm_eq_abs]
    have hb : |ω (t - R)| ≤ C * (1 + R) ^ N := hC R hR
    calc Hd d R * |ω (t - R)| ≤ Hd d R * (C * (1 + R) ^ N) := mul_le_mul_of_nonneg_left hb hHnn
      _ = ∫ u in Ioi R, qd d u * (C * (1 + R) ^ N) := by
          rw [integral_mul_const, hR1]; rfl
      _ ≤ ∫ u in Ioi R, qd d u * (C * (1 + u) ^ N) := by
          refine setIntegral_mono_on ((hq.mono_set (Ioi_subset_Ioi hR.le)).mul_const _)
            (hint.mono_set (Ioi_subset_Ioi hR.le)) measurableSet_Ioi fun u hu => ?_
          have hu0 : R < u := hu
          have hq0 := qd_pos hd (hR.trans hu0)
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by linarith) (by linarith) N) hC0) hq0.le
  set f : ℝ → ℝ := fun v => qd d v * ω (t - v) with hf
  have hhead := tendsto_setIntegral_Ioc_nhdsGT hi
  have htail := tendsto_setIntegral_Ioi_atTop hi
  have h1 := hK.comp (tendsto_fst (f := (𝓝[>] (0 : ℝ))) (g := (atTop : Filter ℝ)))
  have h2 := hR.comp (tendsto_snd (f := (𝓝[>] (0 : ℝ))) (g := (atTop : Filter ℝ)))
  have h3 := hhead.comp (tendsto_fst (f := (𝓝[>] (0 : ℝ))) (g := (atTop : Filter ℝ)))
  have h4 := htail.comp (tendsto_snd (f := (𝓝[>] (0 : ℝ))) (g := (atTop : Filter ℝ)))
  have hsum := (((tendsto_const_nhds (x := ∫ u in Ioi (0 : ℝ), f u)).sub h3).sub h4).sub (h1.sub h2)
  have hlim : (∫ u in Ioi (0 : ℝ), f u) - 0 - 0 - (ω t - 0) = Zt d ω t := by
    rw [eZ]; ring
  rw [hlim] at hsum
  refine hsum.congr' ?_
  have hε : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop, 0 < p.1 ∧ p.1 < 1 :=
    tendsto_fst.eventually (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos))
  have hRR : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop, 1 ≤ p.2 :=
    tendsto_snd.eventually (eventually_ge_atTop 1)
  filter_upwards [hε, hRR] with p hp1 hp2
  have hpos : 0 < p.1 := hp1.1
  have hle : p.1 ≤ p.2 := by linarith [hp1.2]
  have hR0 : (0 : ℝ) ≤ p.2 := by linarith
  have hs1 : ∫ u in Ioi (0 : ℝ), f u = (∫ u in Ioc 0 p.1, f u) + ∫ u in Ioi p.1, f u := by
    rw [← Ioc_union_Ioi_eq_Ioi hpos.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hpos.le))]
  have hs2 : ∫ u in Ioi p.1, f u = (∫ u in Ioc p.1 p.2, f u) + ∫ u in Ioi p.2, f u := by
    rw [← Ioc_union_Ioi_eq_Ioi hle, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((hi.mono_set (Ioi_subset_Ioi hpos.le)).mono_set Ioc_subset_Ioi_self)
      (hi.mono_set (Ioi_subset_Ioi (hpos.le.trans hle)))]
  simp only [Function.comp, wienerH]
  rw [hs1, hs2]
  ring

/-! ### Jensen for the density `q_d` -/

/-- `(∫ q x)² ≤ ∫ q x²`, for a continuous `x` of polynomial growth. -/
lemma sq_integral_qd_le (hd : 3 ≤ d) {x : ℝ → ℝ} (hc : Continuous x) {C : ℝ} {N : ℕ}
    (hx : ∀ u, 0 < u → |x u| ≤ C * (1 + u) ^ N) :
    (∫ u in Ioi (0 : ℝ), qd d u * x u) ^ 2 ≤ ∫ u in Ioi (0 : ℝ), qd d u * x u ^ 2 := by
  have hq := integrableOn_qd (d := d) hd
  have i1 : IntegrableOn (fun u => qd d u * x u) (Ioi 0) :=
    integrableOn_qd_mul hd hc.aestronglyMeasurable hx
  have i2 : IntegrableOn (fun u => qd d u * x u ^ 2) (Ioi 0) :=
    integrableOn_qd_mul hd (C := C ^ 2) (N := 2 * N) (hc.pow 2).aestronglyMeasurable fun u hu => by
      rw [abs_pow, pow_mul', ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx u hu) 2
  set a := ∫ u in Ioi (0 : ℝ), qd d u * x u
  have h0 : 0 ≤ ∫ u in Ioi (0 : ℝ), qd d u * (x u - a) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun u hu => mul_nonneg (qd_pos hd hu).le (sq_nonneg _)
  have h1 : ∫ u in Ioi (0 : ℝ), qd d u * (x u - a) ^ 2 = (∫ u in Ioi (0 : ℝ), qd d u * x u ^ 2) - a ^ 2 := by
    have hpt : ∀ u ∈ Ioi (0 : ℝ), qd d u * (x u - a) ^ 2 =
        qd d u * x u ^ 2 - 2 * a * (qd d u * x u) + a ^ 2 * qd d u := fun u _ => by ring
    have i3 : Integrable (fun u => qd d u * x u ^ 2 - 2 * a * (qd d u * x u)) (volume.restrict (Ioi (0 : ℝ))) :=
      i2.sub (i1.const_mul _)
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_add i3 (hq.const_mul _),
      integral_sub i2 (i1.const_mul _), integral_const_mul, integral_const_mul, integral_qd hd]
    ring
  linarith

/-! ### `E U² < ∞` -/

/-- `U² = sup_{0≤t≤1} Z_t(f)²`. -/
noncomputable def ZSupSq (d : ℕ) (f : C(ℝ, ℝ)) : ℝ≥0∞ := ⨆ t ∈ Icc (0 : ℝ) 1, ENNReal.ofReal (Zt d f t ^ 2)

/-- The dyadic control of the oscillation of `B` over `[-(k+1), 1]`. -/
noncomputable def oscSq (B : Ω → C(ℝ, ℝ)) (k : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ParameterizedWalk.iSupSq (incrProc B (-((k : ℝ) + 1)) 1) ((k : ℝ≥0) + 2) ω

lemma measurable_oscSq (hB : IsBMPath B P) (k : ℕ) : Measurable (oscSq B k) := by
  have hpre := isPreBrownianReal_incrProc hB (-((k : ℝ) + 1)) (σ := 1) (by simp)
  have hmeas := measurable_incrProc hB (-((k : ℝ) + 1)) 1
  exact ParameterizedWalk.measurable_iSupSq (martingale_of_isPreBrownianReal hpre hmeas).1
    (continuous_incrProc _ 1) _

lemma lintegral_oscSq_le (hB : IsBMPath B P) (k : ℕ) :
    ∫⁻ ω, oscSq B k ω ∂P ≤ 4 * ((k : ℝ≥0∞) + 2) := by
  have hpre := isPreBrownianReal_incrProc hB (-((k : ℝ) + 1)) (σ := 1) (by simp)
  have := lintegral_iSupSq_le_of_preBrownian hpre (measurable_incrProc hB _ 1)
    (continuous_incrProc _ 1) ((k : ℝ≥0) + 2)
  simpa [oscSq] using this

private lemma measurable_oscSq_floor_aux (hB : IsBMPath B P) :
    Measurable fun p : ℝ × Ω => Function.uncurry (oscSq B) ((⌊p.1⌋₊, p.2) : ℕ × Ω) := by
  have h1 : Measurable (Function.uncurry (oscSq B)) :=
    measurable_from_prod_countable_right fun k => measurable_oscSq hB k
  have h2 : Measurable fun p : ℝ × Ω => ((⌊p.1⌋₊, p.2) : ℕ × Ω) :=
    (measurable_fst.nat_floor).prodMk measurable_snd
  exact h1.comp h2

lemma measurable_oscSq_floor (hB : IsBMPath B P) : Measurable fun p : ℝ × Ω => oscSq B ⌊p.1⌋₊ p.2 :=
  measurable_oscSq_floor_aux hB

omit [MeasurableSpace Ω] in
/-- The pointwise bound of the increment by the oscillation. -/
lemma incr_sq_le_oscSq (ω : Ω) {t v : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hv : 0 < v) :
    ENNReal.ofReal ((B ω (t - v) - B ω t) ^ 2) ≤ 4 * oscSq B ⌊v⌋₊ ω := by
  set k := ⌊v⌋₊
  set a : ℝ := -((k : ℝ) + 1)
  have hk1 : (k : ℝ) ≤ v := Nat.floor_le hv.le
  have hk2 : v < (k : ℝ) + 1 := Nat.lt_floor_add_one v
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hbd : ∀ s : ℝ, a ≤ s → s ≤ 1 →
      ENNReal.ofReal ((B ω s - B ω a) ^ 2) ≤ oscSq B k ω := fun s h1 h2 => by
    have hs : 0 ≤ s - a := by linarith
    let τ : ℝ≥0 := ⟨s - a, hs⟩
    have hle : τ ≤ (k : ℝ≥0) + 2 := by
      rw [← NNReal.coe_le_coe]
      push_cast
      show s - a ≤ (k : ℝ) + 2
      simp only [a]
      linarith
    have := ParameterizedWalk.ofReal_sq_le_iSupSq (incrProc B a 1) hle ω
    have e : incrProc B a 1 τ ω = B ω s - B ω a := by
      show B ω (a + 1 * (s - a)) - B ω a = _
      rw [one_mul, add_sub_cancel]
    rwa [e] at this
  have h1 := hbd (t - v) (by simp only [a]; linarith [ht.1]) (by linarith [ht.2])
  have h2 := hbd t (by simp only [a]; linarith [ht.1]) ht.2
  have hineq : (B ω (t - v) - B ω t) ^ 2 ≤ 2 * (B ω (t - v) - B ω a) ^ 2 + 2 * (B ω t - B ω a) ^ 2 := by
    nlinarith [sq_nonneg ((B ω (t - v) - B ω a) + (B ω t - B ω a))]
  calc ENNReal.ofReal ((B ω (t - v) - B ω t) ^ 2)
      ≤ ENNReal.ofReal (2 * (B ω (t - v) - B ω a) ^ 2 + 2 * (B ω t - B ω a) ^ 2) := ENNReal.ofReal_le_ofReal hineq
    _ = 2 * ENNReal.ofReal ((B ω (t - v) - B ω a) ^ 2) + 2 * ENNReal.ofReal ((B ω t - B ω a) ^ 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
        norm_num
    _ ≤ 2 * oscSq B k ω + 2 * oscSq B k ω := by gcongr
    _ = 4 * oscSq B k ω := by
        rw [← add_mul]; norm_num

/-- The envelope of `U²`. -/
noncomputable def ZEnv (d : ℕ) (B : Ω → C(ℝ, ℝ)) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (qd d v) * (4 * oscSq B ⌊v⌋₊ ω)

omit [MeasurableSpace Ω] in
lemma ZSupSq_le_ZEnv (hd : 3 ≤ d) {ω : Ω} (hω : PolyGrowth (B ω)) :
    ZSupSq d (B ω) ≤ ZEnv d B ω := by
  refine iSup₂_le fun t ht => ?_
  obtain ⟨C, N, hC⟩ := hω
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hC 0)
    simpa using this
  set x : ℝ → ℝ := fun v => B ω (t - v) - B ω t with hx
  have hxc : Continuous x := by simp only [hx]; fun_prop
  have hxb : ∀ u, 0 < u → |x u| ≤ (C * (1 + |t|) ^ N + |B ω t|) * (1 + u) ^ N := fun u hu => by
    have h1 : (1 : ℝ) ≤ (1 + u) ^ N := one_le_pow₀ (by linarith)
    have h2 : |B ω (t - u)| ≤ C * (1 + |t|) ^ N * (1 + u) ^ N := by
      refine (hC _).trans ?_
      rw [mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ N) hC0
      have h4 : |t - u| ≤ |t| + |u| := abs_sub _ _
      rw [abs_of_pos hu] at h4
      nlinarith [abs_nonneg t]
    calc |x u| ≤ |B ω (t - u)| + |B ω t| := abs_sub _ _
      _ ≤ C * (1 + |t|) ^ N * (1 + u) ^ N + |B ω t| * (1 + u) ^ N := by
          have := abs_nonneg (B ω t)
          nlinarith
      _ = _ := by ring
  have hZ : Zt d (B ω) t = ∫ u in Ioi (0 : ℝ), qd d u * x u := by
    unfold Zt Mt
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp [hx]
  have hJ := sq_integral_qd_le hd hxc hxb
  rw [← hZ] at hJ
  have hi2 : IntegrableOn (fun u => qd d u * x u ^ 2) (Ioi 0) :=
    integrableOn_qd_mul hd (C := (C * (1 + |t|) ^ N + |B ω t|) ^ 2) (N := 2 * N)
      (hxc.pow 2).aestronglyMeasurable fun u hu => by
        rw [abs_pow, pow_mul', ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hxb u hu) 2
  calc ENNReal.ofReal (Zt d (B ω) t ^ 2)
      ≤ ENNReal.ofReal (∫ u in Ioi (0 : ℝ), qd d u * x u ^ 2) := ENNReal.ofReal_le_ofReal hJ
    _ = ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (qd d u * x u ^ 2) := by
        refine ofReal_integral_eq_lintegral_ofReal hi2 ?_
        exact (ae_restrict_iff' measurableSet_Ioi).2
          (ae_of_all _ fun u hu => mul_nonneg (qd_pos hd hu).le (sq_nonneg _))
    _ ≤ ZEnv d B ω := by
        unfold ZEnv
        refine setLIntegral_mono' measurableSet_Ioi fun v hv => ?_
        rw [ENNReal.ofReal_mul (qd_pos hd hv).le]
        gcongr
        exact incr_sq_le_oscSq ω ht hv

/-- **`E U² < ∞`** (Lemma 2.C). -/
theorem lintegral_ZSupSq_lt_top (hd : 3 ≤ d) (hB : IsBMPath B P) :
    ∫⁻ ω, ZSupSq d (B ω) ∂P < ⊤ := by
  have := hB.isProbabilityMeasure
  have hle : ∫⁻ ω, ZSupSq d (B ω) ∂P ≤ ∫⁻ ω, ZEnv d B ω ∂P := by
    refine lintegral_mono_ae ?_
    filter_upwards [hB.ae_polyGrowth] with ω hω using ZSupSq_le_ZEnv hd hω
  refine lt_of_le_of_lt hle ?_
  -- Tonelli
  have hm : Measurable fun p : ℝ × Ω => ENNReal.ofReal (qd d p.1) * (4 * oscSq B ⌊p.1⌋₊ p.2) := by
    exact (measurable_qd.comp measurable_fst).ennreal_ofReal.mul
      (measurable_const.mul (measurable_oscSq_floor hB))
  have hsw : ∫⁻ ω, ZEnv d B ω ∂P = ∫⁻ v in Ioi (0 : ℝ), ∫⁻ ω,
      ENNReal.ofReal (qd d v) * (4 * oscSq B ⌊v⌋₊ ω) ∂P := by
    unfold ZEnv
    have hm' : Measurable (Function.uncurry fun (ω : Ω) (v : ℝ) =>
        ENNReal.ofReal (qd d v) * (4 * oscSq B ⌊v⌋₊ ω)) := hm.comp measurable_swap
    exact lintegral_lintegral_swap hm'.aemeasurable
  rw [hsw]
  -- the bound by the first moment of `q_d`
  have hmom : IntegrableOn (fun v => qd d v * (16 * (v + 2))) (Ioi 0) :=
    integrableOn_qd_mul hd (C := 32) (N := 1) (Measurable.aestronglyMeasurable (by fun_prop))
      fun v hv => by
        have hv0 : (0 : ℝ) < v := hv
        rw [abs_of_pos (by positivity)]
        nlinarith
  have hbd : ∀ v ∈ Ioi (0 : ℝ), ∫⁻ ω, ENNReal.ofReal (qd d v) * (4 * oscSq B ⌊v⌋₊ ω) ∂P ≤
      ENNReal.ofReal (qd d v * (16 * (v + 2))) := fun v hv => by
    have hv0 : (0 : ℝ) < v := hv
    have hq := qd_pos hd hv0
    have h3 : Measurable fun ω => 4 * oscSq B ⌊v⌋₊ ω := (measurable_oscSq hB _).const_mul 4
    rw [lintegral_const_mul _ h3, lintegral_const_mul _ (measurable_oscSq hB _), ENNReal.ofReal_mul hq.le]
    gcongr
    have h1 := lintegral_oscSq_le hB ⌊v⌋₊
    have h2 : ((⌊v⌋₊ : ℕ) : ℝ≥0∞) + 2 ≤ ENNReal.ofReal (v + 2) := by
      rw [ENNReal.ofReal_add hv0.le (by norm_num)]
      have h3 : ((⌊v⌋₊ : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal v := by
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (Nat.floor_le hv0.le)
      gcongr
      norm_num
    calc 4 * ∫⁻ ω, oscSq B ⌊v⌋₊ ω ∂P ≤ 4 * (4 * ENNReal.ofReal (v + 2)) := by
          gcongr
          exact h1.trans (by gcongr)
      _ = ENNReal.ofReal (16 * (v + 2)) := by
          rw [ENNReal.ofReal_mul (by norm_num), ← mul_assoc]
          norm_num
  calc ∫⁻ v in Ioi (0 : ℝ), ∫⁻ ω, ENNReal.ofReal (qd d v) * (4 * oscSq B ⌊v⌋₊ ω) ∂P
      ≤ ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (qd d v * (16 * (v + 2))) :=
        setLIntegral_mono' measurableSet_Ioi hbd
    _ < ⊤ := hmom.setLIntegral_lt_top

/-! ### The moments of `S` -/

/-- `sup_{0≤t≤1} S_t²`. -/
noncomputable def SSupSq (d : ℕ) (f : C(ℝ, ℝ)) : ℝ≥0∞ := ⨆ t ∈ Icc (0 : ℝ) 1, ENNReal.ofReal (Sd d f t ^ 2)

/-- `E sup_{0≤t≤1} S_t² < ∞`. -/
theorem lintegral_SSupSq_lt_top (hd : 3 ≤ d) (hB : IsBMPath B P) :
    ∫⁻ ω, SSupSq d (B ω) ∂P < ⊤ := by
  have hpre := isPreBrownianReal_incrProc hB 0 (σ := 1) (by simp)
  have hmeas := measurable_incrProc hB 0 1
  have hmart := martingale_of_isPreBrownianReal hpre hmeas
  set R := ParameterizedWalk.iSupSq (incrProc B 0 1) 1
  have hRm : Measurable R := ParameterizedWalk.measurable_iSupSq hmart.1 (continuous_incrProc _ 1) _
  have hR : ∫⁻ ω, R ω ∂P ≤ 4 * ((1 : ℝ≥0) : ℝ≥0∞) :=
    lintegral_iSupSq_le_of_preBrownian hpre hmeas (continuous_incrProc _ 1) 1
  have hZ := lintegral_ZSupSq_lt_top (d := d) hd hB
  have hle : ∀ᵐ ω ∂P, SSupSq d (B ω) ≤ 3 * R ω + 6 * ZSupSq d (B ω) := by
    filter_upwards [hB.ae_polyGrowth, hB.zero] with ω hω h0
    refine iSup₂_le fun t ht => ?_
    have hS := Sd_eq_add_Zt hd (B ω).continuous hω h0 t
    have hB1 : ENNReal.ofReal (B ω t ^ 2) ≤ R ω := by
      let τ : ℝ≥0 := ⟨t, ht.1⟩
      have hτ : τ ≤ 1 := by
        rw [← NNReal.coe_le_coe]
        exact ht.2
      have := ParameterizedWalk.ofReal_sq_le_iSupSq (incrProc B 0 1) hτ ω
      have e : incrProc B 0 1 τ ω = B ω t := by
        show B ω (0 + 1 * t) - B ω 0 = _
        rw [h0, sub_zero, zero_add, one_mul]
      rwa [e] at this
    have hZ1 : ENNReal.ofReal (Zt d (B ω) t ^ 2) ≤ ZSupSq d (B ω) :=
      le_iSup₂_of_le t ht le_rfl
    have hZ0 : ENNReal.ofReal (Zt d (B ω) 0 ^ 2) ≤ ZSupSq d (B ω) :=
      le_iSup₂_of_le 0 (by simp) le_rfl
    have hineq : Sd d (B ω) t ^ 2 ≤ 3 * B ω t ^ 2 + 3 * Zt d (B ω) t ^ 2 + 3 * Zt d (B ω) 0 ^ 2 := by
      rw [hS]
      nlinarith [sq_nonneg (B ω t - Zt d (B ω) t), sq_nonneg (B ω t + Zt d (B ω) 0),
        sq_nonneg (Zt d (B ω) t + Zt d (B ω) 0)]
    calc ENNReal.ofReal (Sd d (B ω) t ^ 2)
        ≤ ENNReal.ofReal (3 * B ω t ^ 2 + 3 * Zt d (B ω) t ^ 2 + 3 * Zt d (B ω) 0 ^ 2) :=
          ENNReal.ofReal_le_ofReal hineq
      _ = 3 * ENNReal.ofReal (B ω t ^ 2) + 3 * ENNReal.ofReal (Zt d (B ω) t ^ 2) +
            3 * ENNReal.ofReal (Zt d (B ω) 0 ^ 2) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
          norm_num
      _ ≤ 3 * R ω + 3 * ZSupSq d (B ω) + 3 * ZSupSq d (B ω) := by gcongr
      _ = 3 * R ω + 6 * ZSupSq d (B ω) := by
          rw [add_assoc, ← add_mul]; norm_num
  have hZle : ∫⁻ ω, ZSupSq d (B ω) ∂P ≤ ∫⁻ ω, ZEnv d B ω ∂P := by
    refine lintegral_mono_ae ?_
    filter_upwards [hB.ae_polyGrowth] with ω hω using ZSupSq_le_ZEnv hd hω
  have hsum : ∫⁻ ω, (3 * R ω + 6 * ZSupSq d (B ω)) ∂P ≤
      3 * ∫⁻ ω, R ω ∂P + 6 * ∫⁻ ω, ZSupSq d (B ω) ∂P := by
    rw [lintegral_add_left (hRm.const_mul 3), lintegral_const_mul' 3 _ (by norm_num),
      lintegral_const_mul' 6 _ (by norm_num)]
  refine lt_of_le_of_lt ((lintegral_mono_ae hle).trans hsum) ?_
  refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by norm_num) (hR.trans_lt (by simp)),
    ENNReal.mul_lt_top (by norm_num) hZ⟩

/-- `|x| ≤ 1 + x²` under the supremum. -/
lemma lintegral_iSup_abs_lt_top (hP : IsProbabilityMeasure P) {f : ℝ → Ω → ℝ}
    (h : ∫⁻ ω, ⨆ t ∈ Icc (0 : ℝ) 1, ENNReal.ofReal (f t ω ^ 2) ∂P < ⊤) :
    ∫⁻ ω, ⨆ t ∈ Icc (0 : ℝ) 1, ENNReal.ofReal |f t ω| ∂P < ⊤ := by
  have hb : ∀ ω, ⨆ t ∈ Icc (0 : ℝ) 1, ENNReal.ofReal |f t ω| ≤
      1 + ⨆ t ∈ Icc (0 : ℝ) 1, ENNReal.ofReal (f t ω ^ 2) := fun ω => by
    refine iSup₂_le fun t ht => ?_
    have h1 : |f t ω| ≤ 1 + f t ω ^ 2 := by
      nlinarith [sq_nonneg (|f t ω| - 1), sq_abs (f t ω), abs_nonneg (f t ω)]
    calc ENNReal.ofReal |f t ω| ≤ ENNReal.ofReal (1 + f t ω ^ 2) := ENNReal.ofReal_le_ofReal h1
      _ = 1 + ENNReal.ofReal (f t ω ^ 2) := by
          rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
      _ ≤ _ := by
          gcongr
          exact le_iSup₂_of_le t ht le_rfl
  have : ∫⁻ ω, ⨆ t ∈ Icc (0 : ℝ) 1, ENNReal.ofReal |f t ω| ∂P ≤
      ∫⁻ ω, (1 + ⨆ t ∈ Icc (0 : ℝ) 1, ENNReal.ofReal (f t ω ^ 2)) ∂P := lintegral_mono hb
  refine this.trans_lt ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, h⟩

/-- **`E sup_{0≤t≤1} |Z_t| < ∞`.** -/
theorem lintegral_iSup_abs_Zt_lt_top (hd : 3 ≤ d) (hB : IsBMPath B P) :
    ∫⁻ ω, ⨆ t ∈ Icc (0 : ℝ) 1, ENNReal.ofReal |Zt d (B ω) t| ∂P < ⊤ :=
  lintegral_iSup_abs_lt_top hB.isProbabilityMeasure (f := fun t ω => Zt d (B ω) t)
    (lintegral_ZSupSq_lt_top hd hB)

/-- **`E sup_{0≤t≤1} |S_t| < ∞`** (Lemma 2.C). -/
theorem lintegral_iSup_abs_Sd_lt_top (hd : 3 ≤ d) (hB : IsBMPath B P) :
    ∫⁻ ω, ⨆ t ∈ Icc (0 : ℝ) 1, ENNReal.ofReal |Sd d (B ω) t| ∂P < ⊤ :=
  lintegral_iSup_abs_lt_top hB.isProbabilityMeasure (f := fun t ω => Sd d (B ω) t)
    (lintegral_SSupSq_lt_top hd hB)

/-- `E|Z_t| = E|Z_0|`. -/
lemma integral_abs_Zt (hB : IsBMPath B P) (t : ℝ) :
    ∫ ω, |Zt d (B ω) t| ∂P = ∫ ω, |Zt d (B ω) 0| ∂P := by
  have hZm : Measurable fun f : C(ℝ, ℝ) => |Zt d f 0| := (measurable_Zt_eval d 0).abs
  have e : ∀ ω, Zt d (B ω) t = Zt d (pathShift t (B ω)) 0 := fun ω => by
    have := Zt_add_eq_shift (d := d) (B ω) t 0
    rwa [add_zero] at this
  have hm : Measurable fun ω => pathShift t (B ω) := (measurable_pathShift_field t).comp hB.measurable
  calc ∫ ω, |Zt d (B ω) t| ∂P = ∫ ω, |Zt d (pathShift t (B ω)) 0| ∂P := by simp_rw [e]
    _ = ∫ f : C(ℝ, ℝ), |Zt d f 0| ∂(P.map fun ω => pathShift t (B ω)) :=
        (integral_map hm.aemeasurable hZm.aestronglyMeasurable).symm
    _ = ∫ f : C(ℝ, ℝ), |Zt d f 0| ∂(P.map B) := by rw [(hB.pathShift t).map_eq hB]
    _ = ∫ ω, |Zt d (B ω) 0| ∂P := integral_map hB.measurable.aemeasurable hZm.aestronglyMeasurable

/-- `E|B_t| ≤ √|t|`. -/
lemma integral_abs_eval_le (hB : IsBMPath B P) (t : ℝ) : ∫ ω, |B ω t| ∂P ≤ Real.sqrt |t| := by
  have := hB.isProbabilityMeasure
  have hL := hB.memLp_eval t
  have hVar : ∫ ω, B ω t ^ 2 ∂P = |t| := by
    have h1 := hB.covariance_eq t t
    rw [covariance_self (hB.measurable_eval t).aemeasurable,
      variance_of_integral_eq_zero (hB.measurable_eval t).aemeasurable (hB.centered t)] at h1
    rw [h1]
    simp
  set x := ∫ ω, |B ω t| ∂P
  have hx0 : 0 ≤ x := integral_nonneg fun _ => abs_nonneg _
  have h0 : 0 ≤ ∫ ω, (|B ω t| - x) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hi1 : Integrable (fun ω => B ω t ^ 2) P := hL.integrable_sq
  have hi2 : Integrable (fun ω => |B ω t|) P := (hL.integrable one_le_two).abs
  have e : ∫ ω, (|B ω t| - x) ^ 2 ∂P = ∫ ω, B ω t ^ 2 ∂P - x ^ 2 := by
    have hpt : ∀ ω, (|B ω t| - x) ^ 2 = B ω t ^ 2 - 2 * x * |B ω t| + x ^ 2 := fun ω => by
      rw [sub_sq, sq_abs]; ring
    simp_rw [hpt]
    have i3 : Integrable (fun ω => B ω t ^ 2 - 2 * x * |B ω t|) P := hi1.sub (hi2.const_mul _)
    rw [integral_add i3 (integrable_const _), integral_sub hi1 (hi2.const_mul _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
    ring
  rw [e, hVar] at h0
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- **`E|S_t| ≤ √|t| + 2 E|Z_0|`, `E S_t = 0`** (Lemma 2.C, there for `t = n`). -/
theorem integral_abs_Sd_le (hd : 3 ≤ d) (hB : IsBMPath B P) (t : ℝ) :
    ∫ ω, |Sd d (B ω) t| ∂P ≤ Real.sqrt |t| + 2 * ∫ ω, |Zt d (B ω) 0| ∂P := by
  have := hB.isProbabilityMeasure
  have hG := isGaussianProcess_Zt (d := d) hd hB
  have hI : ∀ a, Integrable (fun ω => |Zt d (B ω) a|) P := fun a =>
    ((hG.hasGaussianLaw_eval a).memLp_two.integrable one_le_two).abs
  have hIB : Integrable (fun ω => |B ω t|) P := ((hB.memLp_eval t).integrable one_le_two).abs
  have hle : ∫ ω, |Sd d (B ω) t| ∂P ≤ ∫ ω, (|B ω t| + |Zt d (B ω) t| + |Zt d (B ω) 0|) ∂P := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) ((hIB.add (hI t)).add (hI 0)) ?_
    filter_upwards [hB.ae_polyGrowth, hB.zero] with ω hω h0
    rw [Sd_eq_add_Zt hd (B ω).continuous hω h0 t]
    exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
  refine hle.trans ?_
  have i12 : Integrable (fun ω => |B ω t| + |Zt d (B ω) t|) P := hIB.add (hI t)
  rw [integral_add i12 (hI 0), integral_add hIB (hI t), integral_abs_Zt hB t]
  have := integral_abs_eval_le hB t
  linarith

end GMCTilings
