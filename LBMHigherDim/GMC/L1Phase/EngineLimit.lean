import LBMHigherDim.GMC.L1Phase.EngineTail

/-!
# The good-points engine, step 3 (b): the pointwise pair limit (packet LBM-GMC1; blueprint L1, Thm L1.7 step 3)

* `goodQ_anti`: more good factors give a smaller tilted probability;
* `goodLim P Z γ̄ G n₀ x y s∞ = inf_n goodQ(Icc n₀ n, Icc n₀ n)(s∞)`, the limit good probability `𝗀(x,y)` of the blueprint,
  for the limit shift `s∞` (only its values at the good variables matter);
* `tendsto_goodQ`: along any countably generated filter, if the shifts converge coordinatewise and satisfy uniform
  upper bounds `s(G k z) ≤ αk + D`, and the numbers of good factors tend to `∞`, then the tilted good probabilities converge
  to `goodLim` (finite-dimensional dominated convergence + uniform Gaussian tails `abs_goodQ_sub_le`);
* `tendsto_pairT`: the two-point quantity of step 2 converges to `e^{α²K(x,y)} 𝗀(x,y)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLFPP (Rd)

variable {d : ℕ}

variable {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : I → Ω → ℝ}

theorem goodW_anti (G : ℕ → Rd d → I) (gb : ℝ) {U V : Finset ℕ} (hUV : U ⊆ V) (x : Rd d) (z : I → ℝ) :
    goodW G gb V x z ≤ goodW G gb U x z := by
  classical
  have h := prod_sub_prod_le_sum hUV (a := fun k => cutχ (z (G k x) - gb * k)) (fun _ => cutχ_nonneg _)
    fun _ => cutχ_le_one _
  unfold goodW
  linarith [h.1]

theorem goodQ_anti (hZm : ∀ i, Measurable (Z i)) (G : ℕ → Rd d → I) (gb : ℝ) {U V : Finset ℕ} (hUV : U ⊆ V)
    (x y : Rd d) (s : I → ℝ) : goodQ P Z gb G V V x y s ≤ goodQ P Z gb G U U x y s := by
  unfold goodQ
  refine integral_mono (integrable_goodW_mul hZm G gb V V x y s) (integrable_goodW_mul hZm G gb U U x y s)
    fun ω => ?_
  exact mul_le_mul (goodW_anti G gb hUV x _) (goodW_anti G gb hUV y _) (goodW_nonneg G gb V y _)
    (goodW_nonneg G gb U x _)

/-- The limit good probability `𝗀(x,y) = inf_n E[goodW_{[n₀,n]}(x) goodW_{[n₀,n]}(y)](Z + s∞)`. -/
noncomputable def goodLim (P : Measure Ω) (Z : I → Ω → ℝ) (gb : ℝ) (G : ℕ → Rd d → I) (n0 : ℕ) (x y : Rd d)
    (s : I → ℝ) : ℝ :=
  ⨅ n : ℕ, goodQ P Z gb G (Finset.Icc n0 n) (Finset.Icc n0 n) x y s

theorem goodLim_nonneg (gb : ℝ) (G : ℕ → Rd d → I) (n0 : ℕ) (x y : Rd d) (s : I → ℝ) :
    0 ≤ goodLim P Z gb G n0 x y s :=
  le_ciInf fun n => goodQ_nonneg gb G _ _ x y s

/-- The geometric tail bound of `abs_goodQ_sub_le`. -/
noncomputable def tailT (α gb c D : ℝ) (n1 : ℕ) : ℝ :=
  2 * (Real.exp ((gb - α) * D + (gb - α) ^ 2 * c / 2) * (tailR α gb ^ (n1 + 1) / (1 - tailR α gb)))

theorem tendsto_tailT {α gb : ℝ} (hb : α < gb) (c D : ℝ) : Tendsto (tailT α gb c D) atTop (𝓝 0) := by
  unfold tailT
  have h1 : Tendsto (fun n : ℕ => tailR α gb ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (tailR_nonneg α gb) (tailR_lt_one hb)).comp (tendsto_add_atTop_nat 1)
  have h2 := ((h1.div_const (1 - tailR α gb)).const_mul (Real.exp ((gb - α) * D + (gb - α) ^ 2 * c / 2))).const_mul 2
  simpa using h2

/-- `|goodQ_{[n₀,n₁]}(s∞) − 𝗀| ≤ tailT n₁`. -/
theorem abs_goodQ_sub_goodLim_le (hZ : IsGaussianProcess Z P) (hZm : ∀ i, Measurable (Z i))
    (hZc : ∀ i, P[Z i] = 0) (G : ℕ → Rd d → I) {α gb c D : ℝ} (hb : α < gb) (x y : Rd d) (s : I → ℝ)
    (hsx : ∀ k : ℕ, s (G k x) ≤ α * k + D) (hsy : ∀ k : ℕ, s (G k y) ≤ α * k + D)
    (hvx : ∀ k : ℕ, cov[Z (G k x), Z (G k x); P] ≤ k + c) (hvy : ∀ k : ℕ, cov[Z (G k y), Z (G k y); P] ≤ k + c)
    (n0 n1 : ℕ) :
    |goodQ P Z gb G (Finset.Icc n0 n1) (Finset.Icc n0 n1) x y s - goodLim P Z gb G n0 x y s| ≤
      tailT α gb c D n1 := by
  set q : ℕ → ℝ := fun n => goodQ P Z gb G (Finset.Icc n0 n) (Finset.Icc n0 n) x y s with hq
  have hbdd : BddBelow (Set.range q) := ⟨0, fun _ ⟨n, hn⟩ => hn ▸ goodQ_nonneg gb G _ _ x y s⟩
  have hle : goodLim P Z gb G n0 x y s ≤ q n1 := ciInf_le hbdd n1
  have hge : q n1 - tailT α gb c D n1 ≤ goodLim P Z gb G n0 x y s := by
    refine le_ciInf fun n => ?_
    rcases le_total n1 n with h | h
    · have := abs_goodQ_sub_le hZ hZm hZc G hb x y s hsx hsy hvx hvy n0 n1 n n h h
      rw [abs_le] at this
      unfold tailT
      simp only [hq]
      linarith [this.1, this.2]
    · have := goodQ_anti (P := P) hZm G gb
        (show Finset.Icc n0 n ⊆ Finset.Icc n0 n1 from Finset.Icc_subset_Icc (le_refl n0) h) x y s
      have h0 : 0 ≤ tailT α gb c D n1 := by
        unfold tailT
        have := tailR_lt_one hb
        have := tailR_nonneg α gb
        have : 0 < 1 - tailR α gb := by linarith
        positivity
      simp only [hq]
      linarith
  rw [abs_le]
  constructor <;> linarith

/-- **Step 3, the tilted good probabilities converge** along any countably generated filter. -/
theorem tendsto_goodQ (hZ : IsGaussianProcess Z P) (hZm : ∀ i, Measurable (Z i)) (hZc : ∀ i, P[Z i] = 0)
    (G : ℕ → Rd d → I) {α gb c D : ℝ} (hb : α < gb) (x y : Rd d) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (s : ι → I → ℝ) (sl : I → ℝ) (N1 N2 : ι → ℕ) (hN1 : Tendsto N1 l atTop)
    (hN2 : Tendsto N2 l atTop) (hsx : ∀ᶠ p in l, ∀ k : ℕ, s p (G k x) ≤ α * k + D)
    (hsy : ∀ᶠ p in l, ∀ k : ℕ, s p (G k y) ≤ α * k + D) (hslx : ∀ k : ℕ, sl (G k x) ≤ α * k + D)
    (hsly : ∀ k : ℕ, sl (G k y) ≤ α * k + D)
    (hvx : ∀ k : ℕ, cov[Z (G k x), Z (G k x); P] ≤ k + c) (hvy : ∀ k : ℕ, cov[Z (G k y), Z (G k y); P] ≤ k + c)
    (hlimx : ∀ k : ℕ, Tendsto (fun p => s p (G k x)) l (𝓝 (sl (G k x))))
    (hlimy : ∀ k : ℕ, Tendsto (fun p => s p (G k y)) l (𝓝 (sl (G k y)))) (n0 : ℕ) :
    Tendsto (fun p => goodQ P Z gb G (Finset.Icc n0 (N1 p)) (Finset.Icc n0 (N2 p)) x y (s p)) l
      (𝓝 (goodLim P Z gb G n0 x y sl)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨n1, hn1⟩ := ((tendsto_tailT hb c D).eventually (gt_mem_nhds (show (0 : ℝ) < η / 3 by positivity))).exists
  -- finite-dimensional dominated convergence at level `n1`
  have hfin : Tendsto (fun p => goodQ P Z gb G (Finset.Icc n0 n1) (Finset.Icc n0 n1) x y (s p)) l
      (𝓝 (goodQ P Z gb G (Finset.Icc n0 n1) (Finset.Icc n0 n1) x y sl)) := by
    unfold goodQ
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      (Eventually.of_forall fun p => ((measurable_goodW_shift hZm G gb _ x (s p)).mul
        (measurable_goodW_shift hZm G gb _ y (s p))).aestronglyMeasurable)
      (Eventually.of_forall fun p => ae_of_all _ fun ω => ?_) (integrable_const _) (ae_of_all _ fun ω => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (goodW_nonneg G gb _ x _) (goodW_nonneg G gb _ y _))]
      exact mul_le_one₀ (goodW_le_one G gb _ x _) (goodW_nonneg G gb _ y _) (goodW_le_one G gb _ y _)
    · have hw : ∀ z : Rd d, (∀ k : ℕ, Tendsto (fun p => s p (G k z)) l (𝓝 (sl (G k z)))) →
          Tendsto (fun p => goodW G gb (Finset.Icc n0 n1) z (fun k => Z k ω + s p k)) l
            (𝓝 (goodW G gb (Finset.Icc n0 n1) z (fun k => Z k ω + sl k))) := fun z hz => by
        unfold goodW
        exact tendsto_finset_prod _ fun k _ =>
          (continuous_cutχ.tendsto _).comp ((tendsto_const_nhds.add (hz k)).sub_const _)
      exact (hw x hlimx).mul (hw y hlimy)
  have hev : ∀ᶠ p in l, n1 ≤ N1 p ∧ n1 ≤ N2 p ∧ (∀ k : ℕ, s p (G k x) ≤ α * k + D) ∧
      (∀ k : ℕ, s p (G k y) ≤ α * k + D) ∧
      dist (goodQ P Z gb G (Finset.Icc n0 n1) (Finset.Icc n0 n1) x y (s p))
        (goodQ P Z gb G (Finset.Icc n0 n1) (Finset.Icc n0 n1) x y sl) < η / 3 :=
    (hN1.eventually_ge_atTop n1).and ((hN2.eventually_ge_atTop n1).and (hsx.and (hsy.and
      (Metric.tendsto_nhds.1 hfin (η / 3) (by positivity)))))
  filter_upwards [hev] with p ⟨h1, h2, hx, hy, hd⟩
  have e1 := abs_goodQ_sub_le hZ hZm hZc G hb x y (s p) hx hy hvx hvy n0 n1 (N1 p) (N2 p) h1 h2
  have e3 := abs_goodQ_sub_goodLim_le hZ hZm hZc G hb x y sl hslx hsly hvx hvy n0 n1
  rw [Real.dist_eq] at hd ⊢
  have e1' : |goodQ P Z gb G (Finset.Icc n0 (N1 p)) (Finset.Icc n0 (N2 p)) x y (s p) -
      goodQ P Z gb G (Finset.Icc n0 n1) (Finset.Icc n0 n1) x y (s p)| < η / 3 :=
    lt_of_le_of_lt e1 (by unfold tailT at hn1; exact hn1)
  have e3' := lt_of_le_of_lt e3 hn1
  have tri : ∀ a b c e : ℝ, |a - e| ≤ |a - b| + |b - c| + |c - e| := fun a b c e => by
    have h1 := abs_sub_le a b e
    have h2 := abs_sub_le b c e
    linarith
  calc |goodQ P Z gb G (Finset.Icc n0 (N1 p)) (Finset.Icc n0 (N2 p)) x y (s p) - goodLim P Z gb G n0 x y sl|
      ≤ |goodQ P Z gb G (Finset.Icc n0 (N1 p)) (Finset.Icc n0 (N2 p)) x y (s p) -
          goodQ P Z gb G (Finset.Icc n0 n1) (Finset.Icc n0 n1) x y (s p)| +
        |goodQ P Z gb G (Finset.Icc n0 n1) (Finset.Icc n0 n1) x y (s p) -
          goodQ P Z gb G (Finset.Icc n0 n1) (Finset.Icc n0 n1) x y sl| +
        |goodQ P Z gb G (Finset.Icc n0 n1) (Finset.Icc n0 n1) x y sl - goodLim P Z gb G n0 x y sl| :=
        tri _ _ _ _
    _ < η / 3 + η / 3 + η / 3 := by gcongr
    _ = η := by ring

end LBMHigherDim
