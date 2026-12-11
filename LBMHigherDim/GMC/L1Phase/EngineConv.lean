import LBMHigherDim.GMC.L1Phase.EngineMain

/-!
# The good-points engine: convergence of `E[J^A J^B]` (packet LBM-GMC1; blueprint L1, Theorem L1.7 step 3)

* `tendsto_scaleIdx`: `⌊log(1/ε)⌋₊ → ∞` as `ε ↓ 0`;
* `tendsto_pairKer`: off the diagonal, the kernel converges along `l` to `limKer`;
* **`tendsto_lintegral_truncM_mul`**: `E[J^A_ε J^B_δ] → ∬ f f limKer` along `l` (the limit is independent of `(A, B)`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLFPP (Rd)

variable {d : ℕ}

theorem tendsto_scaleIdx : Tendsto scaleIdx (𝓝[>] (0 : ℝ)) atTop := by
  unfold scaleIdx
  refine tendsto_nat_floor_atTop.comp ?_
  have h : Tendsto (fun ε : ℝ => 1 / ε) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  exact Real.tendsto_log_atTop.comp h

variable {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : I → Ω → ℝ}

/-- **Pointwise limit of the kernel** off the diagonal. -/
theorem tendsto_pairKer (hZ : IsGaussianProcess Z P) (hZm : ∀ i, Measurable (Z i)) (hZc : ∀ i, P[Z i] = 0)
    {G : ℕ → Rd d → I} {A B : ℝ → Rd d → I} {κ : I → Rd d → ℝ} {nA nB : ℝ → Rd d → ℝ} {w : Rd d → ℝ}
    {K : Rd d → Rd d → ℝ} {R c Nb α gb : ℝ} (hGV : GoodVarHyp P Z G R c) (hA : GoodRegHyp P Z G A κ R c)
    (hB : GoodRegHyp P Z G B κ R c) (hnA : GoodWeightHyp nA w R Nb) (hnB : GoodWeightHyp nB w R Nb)
    (hα : 0 ≤ α) (hb : α < gb) {l : Filter (ℝ × ℝ)} [l.IsCountablyGenerated] (hl : l ≤ 𝓝[>] 0 ×ˢ 𝓝[>] 0)
    (hK : ∀ x y : Rd d, x ≠ y → Tendsto (fun p : ℝ × ℝ => cov[Z (A p.1 x), Z (B p.2 y); P]) l (𝓝 (K x y)))
    (n0 : ℕ) {q : Rd d × Rd d} (hne : q.1 ≠ q.2) :
    Tendsto (fun p => pairKer P Z α gb G n0 A B nA nB R p q) l (𝓝 (limKer P Z α gb G n0 κ K w R q)) := by
  unfold pairKer limKer
  by_cases hq : q ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R
  swap
  · simp only [Set.indicator_of_notMem hq]
    exact tendsto_const_nhds
  simp only [Set.indicator_of_mem hq]
  obtain ⟨hq1, hq2⟩ := hq
  rw [mem_closedBall, dist_zero_right] at hq1 hq2
  set x := q.1
  set y := q.2
  have hxy0 : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have h1 : Tendsto (fun p : ℝ × ℝ => p.1) l (𝓝[>] 0) := tendsto_fst.mono_left hl
  have h2 : Tendsto (fun p : ℝ × ℝ => p.2) l (𝓝[>] 0) := tendsto_snd.mono_left hl
  have hev1 : ∀ᶠ p : ℝ × ℝ in l, 0 < p.1 ∧ p.1 ≤ 1 := h1.eventually (Ioc_mem_nhdsGT one_pos)
  have hev2 : ∀ᶠ p : ℝ × ℝ in l, 0 < p.2 ∧ p.2 ≤ 1 := h2.eventually (Ioc_mem_nhdsGT one_pos)
  set D := α * (2 * c - Real.log ‖x - y‖) with hD
  -- the shifts
  set s : ℝ × ℝ → I → ℝ := fun p i => α * cov[Z i, Z (A p.1 x); P] + α * cov[Z i, Z (B p.2 y); P] with hs
  set sl : I → ℝ := fun i => α * κ i x + α * κ i y with hsl
  have hbx : ∀ ε, 0 < ε → ε ≤ 1 → ∀ δ, 0 < δ → δ ≤ 1 → ∀ k : ℕ,
      α * cov[Z (G k x), Z (A ε x); P] + α * cov[Z (G k x), Z (B δ y); P] ≤ α * k + D := by
    intro ε hε hε1 δ hδ hδ1 k
    have u1 := hA.up ε hε hε1 k x x hq1 hq1
    have u2 := hB.upFar δ hδ hδ1 k x y hq1 hq2 hne
    have := mul_le_mul_of_nonneg_left u1 hα
    have := mul_le_mul_of_nonneg_left u2 hα
    rw [hD]
    nlinarith
  have hby : ∀ ε, 0 < ε → ε ≤ 1 → ∀ δ, 0 < δ → δ ≤ 1 → ∀ k : ℕ,
      α * cov[Z (G k y), Z (A ε x); P] + α * cov[Z (G k y), Z (B δ y); P] ≤ α * k + D := by
    intro ε hε hε1 δ hδ hδ1 k
    have u1 := hA.upFar ε hε hε1 k y x hq2 hq1 (Ne.symm hne)
    have u2 := hB.up δ hδ hδ1 k y y hq2 hq2
    rw [norm_sub_rev] at u1
    have := mul_le_mul_of_nonneg_left u1 hα
    have := mul_le_mul_of_nonneg_left u2 hα
    rw [hD]
    nlinarith
  -- limits of the coordinates
  have hlx : ∀ k : ℕ, Tendsto (fun p => s p (G k x)) l (𝓝 (sl (G k x))) := fun k =>
    (((hA.lim k x x).comp h1).const_mul α).add (((hB.lim k x y).comp h2).const_mul α)
  have hly : ∀ k : ℕ, Tendsto (fun p => s p (G k y)) l (𝓝 (sl (G k y))) := fun k =>
    (((hA.lim k y x).comp h1).const_mul α).add (((hB.lim k y y).comp h2).const_mul α)
  -- the limit shifts satisfy the same bounds
  have hslx : ∀ k : ℕ, sl (G k x) ≤ α * k + D := fun k => by
    have ht := ((hA.lim k x x).const_mul α).add ((hB.lim k x y).const_mul α)
    refine le_of_tendsto ht ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε using hbx ε hε.1 hε.2 ε hε.1 hε.2 k
  have hsly : ∀ k : ℕ, sl (G k y) ≤ α * k + D := fun k => by
    have ht := ((hA.lim k y x).const_mul α).add ((hB.lim k y y).const_mul α)
    refine le_of_tendsto ht ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε using hby ε hε.1 hε.2 ε hε.1 hε.2 k
  have hsx : ∀ᶠ p in l, ∀ k : ℕ, s p (G k x) ≤ α * k + D := by
    filter_upwards [hev1, hev2] with p hp1 hp2 k using hbx p.1 hp1.1 hp1.2 p.2 hp2.1 hp2.2 k
  have hsy : ∀ᶠ p in l, ∀ k : ℕ, s p (G k y) ≤ α * k + D := by
    filter_upwards [hev1, hev2] with p hp1 hp2 k using hby p.1 hp1.1 hp1.2 p.2 hp2.1 hp2.2 k
  have hQ := tendsto_goodQ hZ hZm hZc G hb x y s sl (fun p => scaleIdx p.1) (fun p => scaleIdx p.2)
    (tendsto_scaleIdx.comp h1) (tendsto_scaleIdx.comp h2) hsx hsy hslx hsly (fun k => hGV.var k x hq1)
    (fun k => hGV.var k y hq2) hlx hly n0
  have hT : Tendsto (fun p : ℝ × ℝ => (pairT P Z α gb G (Finset.Icc n0 (scaleIdx p.1)) (Finset.Icc n0 (scaleIdx p.2))
      (A p.1 x) (B p.2 y) x y).toReal) l (𝓝 (Real.exp (α ^ 2 * K x y) * goodLim P Z gb G n0 x y sl)) := by
    simp_rw [toReal_pairT hZ hZm hZc]
    exact ((Real.continuous_exp.tendsto _).comp ((hK x y hne).const_mul _)).mul hQ
  exact (((hnA.lim x).comp h1).mul ((hnB.lim y).comp h2)).mul hT

theorem measurable_cov_diag {A : Rd d → I} (hA : Measurable fun q : Ω × Rd d => Z (A q.2) q.1)
    (hZc : ∀ i, P[Z i] = 0) : Measurable fun x => cov[Z (A x), Z (A x); P] :=
  (measurable_cov_of_joint (U := A) (V := A) hA hA hZc).comp (measurable_id.prodMk measurable_id)

/-- `q ↦ pairT(…)(A ε q.1)(B δ q.2) q.1 q.2` is measurable. -/
theorem measurable_pairT {α gb : ℝ} {G : ℕ → Rd d → I} (S T : Finset ℕ) {A B : Rd d → I}
    (hA : Measurable fun q : Ω × Rd d => Z (A q.2) q.1) (hB : Measurable fun q : Ω × Rd d => Z (B q.2) q.1)
    (hGm : ∀ k, Measurable fun q : Ω × Rd d => Z (G k q.2) q.1) (hZc : ∀ i, P[Z i] = 0) :
    Measurable fun q : Rd d × Rd d => pairT P Z α gb G S T (A q.1) (B q.2) q.1 q.2 := by
  unfold pairT
  have hwA := measurable_wickZ_joint (α := α) hA (measurable_cov_diag hA hZc)
  have hwB := measurable_wickZ_joint (α := α) hB (measurable_cov_diag hB hZc)
  have hgS := measurable_goodW_joint hGm gb S
  have hgT := measurable_goodW_joint hGm gb T
  have e1 : Measurable fun r : (Rd d × Rd d) × Ω => ((r.2, r.1.1) : Ω × Rd d) :=
    measurable_snd.prodMk (measurable_fst.comp measurable_fst)
  have e2 : Measurable fun r : (Rd d × Rd d) × Ω => ((r.2, r.1.2) : Ω × Rd d) :=
    measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  have hF : Measurable fun r : (Rd d × Rd d) × Ω =>
      ENNReal.ofReal (wickZ P Z α (A r.1.1) r.2 * goodW G gb S r.1.1 (fun k => Z k r.2)) *
        ENNReal.ofReal (wickZ P Z α (B r.1.2) r.2 * goodW G gb T r.1.2 (fun k => Z k r.2)) :=
    ((hwA.comp e1).mul (hgS.comp e1)).ennreal_ofReal.mul ((hwB.comp e2).mul (hgT.comp e2)).ennreal_ofReal
  exact hF.lintegral_prod_right'

/-- **The main engine theorem** (blueprint L1, Theorem L1.7 steps 2–3): along any countably generated filter `l`
converging to `(0⁺, 0⁺)`, `E[J^A_ε J^B_δ] → ∬ f(x) f(y) w(x) w(y) e^{α²K(x,y)} 𝗀(x,y)`. -/
theorem tendsto_lintegral_truncM_mul (hd : 1 ≤ d) (hZ : IsGaussianProcess Z P) (hZm : ∀ i, Measurable (Z i))
    (hZc : ∀ i, P[Z i] = 0) {G : ℕ → Rd d → I} {A B : ℝ → Rd d → I} {κ : I → Rd d → ℝ}
    {nA nB : ℝ → Rd d → ℝ} {w : Rd d → ℝ} {K : Rd d → Rd d → ℝ} {R c Nb α gb : ℝ}
    (hGV : GoodVarHyp P Z G R c) (hA : GoodRegHyp P Z G A κ R c) (hB : GoodRegHyp P Z G B κ R c)
    (hnA : GoodWeightHyp nA w R Nb) (hnB : GoodWeightHyp nB w R Nb) (hR : 1 ≤ R) (hα : 0 ≤ α) (hb : α < gb)
    (hgb : gb < 2 * α) (he0 : eZero α gb < d)
    (hAB : ∀ ε, 0 < ε → ε ≤ 1 → ∀ δ, 0 < δ → δ ≤ 1 → ∀ x y : Rd d, ‖x‖ ≤ R → ‖y‖ ≤ R →
      cov[Z (A ε x), Z (B δ y); P] ≤ -Real.log (max (max ε δ) ‖x - y‖) + c)
    {l : Filter (ℝ × ℝ)} [l.IsCountablyGenerated] (hl : l ≤ 𝓝[>] 0 ×ˢ 𝓝[>] 0)
    (hK : ∀ x y : Rd d, x ≠ y → Tendsto (fun p : ℝ × ℝ => cov[Z (A p.1 x), Z (B p.2 y); P]) l (𝓝 (K x y)))
    (n0 : ℕ) {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x)
    (hfR : ∀ x, R < ‖x‖ → f x = 0) :
    Tendsto (fun p : ℝ × ℝ => ∫⁻ ω, truncM P Z α gb G n0 A nA f p.1 ω * truncM P Z α gb G n0 B nB f p.2 ω ∂P) l
      (𝓝 (ENNReal.ofReal (∫ q : Rd d × Rd d, f q.1 * f q.2 * limKer P Z α gb G n0 κ K w R q))) := by
  have h1 : Tendsto (fun p : ℝ × ℝ => p.1) l (𝓝[>] 0) := tendsto_fst.mono_left hl
  have h2 : Tendsto (fun p : ℝ × ℝ => p.2) l (𝓝[>] 0) := tendsto_snd.mono_left hl
  have hev : ∀ᶠ p : ℝ × ℝ in l, (0 < p.1 ∧ p.1 ≤ 1) ∧ (0 < p.2 ∧ p.2 ≤ 1) :=
    (h1.eventually (Ioc_mem_nhdsGT one_pos)).and (h2.eventually (Ioc_mem_nhdsGT one_pos))
  have he0' := eZero_nonneg hα hb.le hgb
  have hball : MeasurableSet (closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R) :=
    measurableSet_closedBall.prod measurableSet_closedBall
  have hdomC : 0 ≤ domC α gb c R Nb n0 := by
    unfold domC
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ 2 * R by linarith) (eZero α gb)
    positivity
  obtain ⟨hint, htend⟩ := tendsto_integral_kernel_filter (l := l) hd he0' he0 hf hfc hf hfc
    (K := pairKer P Z α gb G n0 A B nA nB R) (K₀ := limKer P Z α gb G n0 κ K w R)
    (by
      filter_upwards [hev] with p hp
      unfold pairKer
      refine Measurable.indicator ?_ hball
      exact (((hnA.cont p.1 hp.1.1).measurable.comp measurable_fst).mul
        ((hnB.cont p.2 hp.2.1).measurable.comp measurable_snd)).mul
        (measurable_pairT _ _ (hA.meas p.1 hp.1.1) (hB.meas p.2 hp.2.1) hGV.meas hZc).ennreal_toReal)
    (Eventually.of_forall fun p q => by
      unfold pairKer
      exact Set.indicator_nonneg (fun q _ => mul_nonneg (mul_nonneg (hnA.nonneg _ _) (hnB.nonneg _ _))
        ENNReal.toReal_nonneg) q)
    (fun R' => ⟨domC α gb c R Nb n0, by
      filter_upwards [hev] with p hp q _ _ hne
      by_cases hq : q ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R
      · obtain ⟨hq1, hq2⟩ := hq
        rw [mem_closedBall, dist_zero_right] at hq1 hq2
        exact pairKer_le hZ hZm hZc hGV hA hB hnA hnB hα hb.le hgb hAB n0 hp.1.1 hp.1.2 hp.2.1 hp.2.2 hq1 hq2 hne
      · unfold pairKer
        rw [Set.indicator_of_notMem hq]
        exact mul_nonneg hdomC (GMCTilings.rz_nonneg _ _)⟩)
    (by
      filter_upwards [GMCTilings.ae_fst_ne_snd hd] with q hq
      exact tendsto_pairKer hZ hZm hZc hGV hA hB hnA hnB hα hb hl hK n0 hq)
  -- the identity `E[J^A J^B] = ofReal ∫ f f K`
  have hid : ∀ᶠ p : ℝ × ℝ in l, ∫⁻ ω, truncM P Z α gb G n0 A nA f p.1 ω * truncM P Z α gb G n0 B nB f p.2 ω ∂P =
      ENNReal.ofReal (∫ q : Rd d × Rd d, f q.1 * f q.2 * pairKer P Z α gb G n0 A B nA nB R p q) := by
    filter_upwards [hev, hint] with p hp hip
    rw [lintegral_truncM_mul_eq n0 hf.measurable (hA.meas p.1 hp.1.1) (measurable_cov_diag (hA.meas p.1 hp.1.1) hZc)
      (hB.meas p.2 hp.2.1) (measurable_cov_diag (hB.meas p.2 hp.2.1) hZc) hGV.meas
      (hnA.cont p.1 hp.1.1).measurable (hnB.cont p.2 hp.2.1).measurable,
      ofReal_integral_eq_lintegral_ofReal hip (ae_of_all _ fun q => mul_nonneg (mul_nonneg (hf0 _) (hf0 _))
        (by unfold pairKer; exact Set.indicator_nonneg (fun q _ => mul_nonneg (mul_nonneg (hnA.nonneg _ _)
          (hnB.nonneg _ _)) ENNReal.toReal_nonneg) q))]
    refine lintegral_congr fun q => ?_
    by_cases hq : q ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R
    · unfold pairKer
      rw [Set.indicator_of_mem hq, ← ENNReal.ofReal_toReal (pairT_ne_top hZ hZm hZc α gb G _ _ _ _ _ _),
        ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_mul (mul_nonneg (hf0 q.1) (hnA.nonneg p.1 q.1)),
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (hf0 q.1) (hnA.nonneg p.1 q.1))
          (mul_nonneg (hf0 q.2) (hnB.nonneg p.2 q.2)))]
      congr 1
      ring
    · have h0 : f q.1 = 0 ∨ f q.2 = 0 := by
        simp only [Set.mem_prod, mem_closedBall, dist_zero_right, not_and_or, not_le] at hq
        rcases hq with h | h
        · exact Or.inl (hfR _ h)
        · exact Or.inr (hfR _ h)
      rcases h0 with h0 | h0 <;> simp [h0]
  exact ((ENNReal.continuous_ofReal.tendsto _).comp htend).congr' (hid.mono fun p hp => hp.symm)

end LBMHigherDim
