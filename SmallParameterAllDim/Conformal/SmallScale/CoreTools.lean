import SmallParameterAllDim.Conformal.SmallScale.SimField
import SmallParameterAllDim.Conformal.SmallScale.Theta
import SmallParameterAllDim.Conformal.SmallScale.Prob
import SmallGammaGeodesics.CC.LusinRestrict
import HigherDimLQGMetric.Sec4.Lemma41Uniform

/-!
# Tools for the comparison core (packet C9)

Helper statements for the sequential comparison `SmallScale/Core.lean` ([C] Prop 3.4, p. 9, one-sided):

* `mobPull_sub_simPull`: for maps `ϕ_n → S = λ•O` and scales `σ_n → λ` uniformly on `A`, the pullbacks `τ_n g` of a test
  function supported in `S(B)`, `B ⊆ A`, converge uniformly to `τ_S g = λ^d g∘S`, and vanish off `A`;
* `eventually_abs_log_sub_le`: `log σ_n → log λ` uniformly on `A`;
* `exists_drift`: a continuous function on `ℝ^d` equal to `Q log σ(ψ ·)` on a closed subset of `ϕ(A)` (Tietze);
* `IsMobCoupling.addFun_drift_apply`: on the coupling event, `⟨h̄ + f + q, g⟩ = ⟨h, τg⟩` for `g` supported where
  `q = Q log σ∘ψ` (the drift `Q log σ_ψ` of the coupling is removed);
* `thetaD`, `restrictPair_thetaD_apply`, `core_pointwise`: the deterministic comparison of two internal metrics through
  the bounded transform `thetaE` and SGG's restriction functional `restrictPair`;
* `core_real`: the final real inequality;
* `exists_prob_lt_normalized`: one bound for the pairing of all normalized LGFs (law `normLGFLaw d`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace SmallParameterAllDim.Mob

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open SmallGammaGeodesics.CC (restrictPair restrictPair_apply abs_sub_le_dist_restrictPair measurable_restrictPair)

variable {d : ℕ}

/-! ## 1. Convergence of pullbacks -/

/-- **Pullbacks converge to the similarity pullback** ([C] Lemma 3.1, convergence part): uniformly, and both vanish
off `A`. -/
theorem mobPull_sub_simPull {lam : ℝ} (hlam : 0 < lam) (O : Rd d ≃ₗᵢ[ℝ] Rd d) {A B : Set (Rd d)} (hBA : B ⊆ A)
    {ϕ : ℕ → Rd d → Rd d} {σ : ℕ → Rd d → ℝ} {W : ℕ → Set (Rd d)} (hϕ : ∀ n, IsMobNbhd (ϕ n) (σ n) (W n) A)
    (hconv : TendstoUniformlyOn ϕ (simS lam O) atTop A) (hσ : TendstoUniformlyOn σ (fun _ => lam) atTop A)
    (g : TestRd d) (hgB : tsupport (g : Rd d → ℝ) ⊆ simS lam O '' B)
    (hgA : ∀ n, tsupport (g : Rd d → ℝ) ⊆ ϕ n '' A) {τ : ℕ → TestRd d}
    (hτ : ∀ n, IsMobPull (ϕ n) (σ n) (W n) g (τ n)) :
    (∀ n x, x ∉ A → τ n x - simPull lam O g x = 0) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, |τ n x - simPull lam O g x| ≤ ε := by
  have hlam0 : lam ≠ 0 := hlam.ne'
  have hoff : ∀ n x, x ∉ A → τ n x - simPull lam O g x = 0 := by
    intro n x hx
    have h1 : τ n x = 0 := image_eq_zero_of_notMem_tsupport fun hxt =>
      hx ((hτ n).tsupport_subset_V (hϕ n) (hgA n) hxt)
    have h2 : g (simS lam O x) = 0 := image_eq_zero_of_notMem_tsupport fun hxt => by
      obtain ⟨b, hb, hbx⟩ := hgB hxt
      have : b = x := by
        rw [← simSInv_simS hlam0 O b, hbx, simSInv_simS hlam0 O x]
      exact hx (hBA (this ▸ hb))
    rw [h1, simPull_apply hlam0, h2, mul_zero, sub_zero]
  refine ⟨hoff, fun ε hε => ?_⟩
  obtain ⟨M, hM⟩ := g.continuous.bounded_above_of_compact_support g.hasCompactSupport
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hgu := g.hasCompactSupport.uniformContinuous_of_continuous g.continuous
  obtain ⟨η₁, hη₁, hg1⟩ := Metric.uniformContinuous_iff.1 hgu (ε / (2 * (lam ^ d + 1))) (by positivity)
  obtain ⟨η₂, hη₂, hp⟩ := Metric.continuousAt_iff.1 ((continuous_pow d).continuousAt (x := lam))
    (ε / (2 * (M + 1))) (by positivity)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hconv η₁ hη₁, Metric.tendstoUniformlyOn_iff.1 hσ η₂ hη₂]
    with n hn1 hn2 x
  by_cases hx : x ∈ A
  · have hτx : τ n x = σ n x ^ d * g (ϕ n x) := by
      rw [hτ n x, indicator_of_mem ((hϕ n).subset hx)]
    rw [hτx, simPull_apply hlam0]
    have e1 : |σ n x ^ d - lam ^ d| ≤ ε / (2 * (M + 1)) := by
      have := hp (show dist (σ n x) lam < η₂ by rw [dist_comm]; exact hn2 x hx)
      rw [Real.dist_eq] at this
      exact this.le
    have e2 : |g (ϕ n x) - g (simS lam O x)| ≤ ε / (2 * (lam ^ d + 1)) := by
      have := hg1 (show dist (ϕ n x) (simS lam O x) < η₁ by rw [dist_comm]; exact hn1 x hx)
      rw [Real.dist_eq] at this
      exact this.le
    have e3 : |g (ϕ n x)| ≤ M := by simpa [Real.norm_eq_abs] using hM (ϕ n x)
    have hld : 0 ≤ lam ^ d := by positivity
    calc |σ n x ^ d * g (ϕ n x) - lam ^ d * g (simS lam O x)|
        = |(σ n x ^ d - lam ^ d) * g (ϕ n x) + lam ^ d * (g (ϕ n x) - g (simS lam O x))| := by
          congr 1; ring
      _ ≤ |σ n x ^ d - lam ^ d| * |g (ϕ n x)| + lam ^ d * |g (ϕ n x) - g (simS lam O x)| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hld]
      _ ≤ ε / (2 * (M + 1)) * M + lam ^ d * (ε / (2 * (lam ^ d + 1))) := by
          gcongr
      _ ≤ ε / 2 + ε / 2 := by
          gcongr
          · rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          · rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
      _ = ε := by ring
  · rw [hoff n x hx, abs_zero]
    exact hε.le

/-- `log σ_n → log λ` uniformly on `A`. -/
theorem eventually_abs_log_sub_le {lam : ℝ} (hlam : 0 < lam) {A : Set (Rd d)} {σ : ℕ → Rd d → ℝ}
    (hσ : TendstoUniformlyOn σ (fun _ => lam) atTop A) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ A, |Real.log (σ n x) - Real.log lam| ≤ ε := by
  intro ε hε
  obtain ⟨η, hη, hl⟩ := Metric.continuousAt_iff.1 (Real.continuousAt_log hlam.ne') ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hσ η hη] with n hn x hx
  have := hl (show dist (σ n x) lam < η by rw [dist_comm]; exact hn x hx)
  rw [Real.dist_eq] at this
  exact this.le

/-! ## 2. The drift -/

/-- **The drift as a continuous function** (Tietze): a continuous function on `ℝ^d` equal to `Q log σ(ψ ·)` on a closed
subset of `ϕ(A)`. -/
theorem exists_drift {ϕ : Rd d → Rd d} {σ : Rd d → ℝ} {W A : Set (Rd d)} (hϕ : IsMobNbhd ϕ σ W A)
    {ψ : Rd d → Rd d} (hψ : ∀ x ∈ W, ψ (ϕ x) = x) {Cs : Set (Rd d)} (hC : IsClosed Cs) (hCA : Cs ⊆ ϕ '' A) (Q : ℝ) :
    ∃ q : C(Rd d, ℝ), ∀ y ∈ Cs, q y = Q * Real.log (σ (ψ y)) := by
  have hCW : Cs ⊆ ϕ '' W := hCA.trans hϕ.image_subset
  have hψc : ContinuousOn ψ Cs := (hϕ.continuousOn_leftInverse hψ).mono hCW
  have hmaps : MapsTo ψ Cs W := fun y hy => leftInv_mem hψ (hCW hy)
  have hσc : ContinuousOn (fun y => σ (ψ y)) Cs := hϕ.contDiffOn_scale.continuousOn.comp hψc hmaps
  have hf : ContinuousOn (fun y => Q * Real.log (σ (ψ y))) Cs :=
    continuousOn_const.mul (hσc.log fun y hy => (hϕ.scale_pos _ (hmaps hy)).ne')
  obtain ⟨q, hq⟩ := ContinuousMap.exists_restrict_eq hC ⟨Cs.domRestrict (fun y => Q * Real.log (σ (ψ y))), hf.domRestrict⟩
  refine ⟨q, fun y hy => ?_⟩
  have := congrArg (fun F : C(Cs, ℝ) => F ⟨y, hy⟩) hq
  simpa using this

/-- **Removing the drift** (on the coupling event): `⟨h̄ + f + q, g⟩ = ⟨h, τg⟩` for `g` supported in `ϕ(V)` and in the
set where `q = Q log σ∘ψ`. -/
theorem IsMobCoupling.addFun_drift_apply {Q : ℝ} {ϕ : Rd d → Rd d} {σ : Rd d → ℝ} {W V : Set (Rd d)}
    (hϕ : IsMobNbhd ϕ σ W V) {ψ : Rd d → Rd d} (hψ : ∀ x ∈ W, ψ (ϕ x) = x) {h hbar : DistRd d}
    {f : C(Rd d, ℝ)} (hc : IsMobCoupling Q ϕ σ W V h hbar f) {q : C(Rd d, ℝ)} {C : Set (Rd d)}
    (hq : ∀ y ∈ C, q y = Q * Real.log (σ (ψ y))) {g τg : TestRd d} (hgC : tsupport (g : Rd d → ℝ) ⊆ C)
    (hgV : tsupport (g : Rd d → ℝ) ⊆ ϕ '' V) (hτ : IsMobPull ϕ σ W g τg) :
    addFun (addFun hbar f) q g = h τg := by
  have key := hc g τg hgV hτ
  have hlog := hτ.integral_log_mul hϕ hψ (hgV.trans hϕ.image_subset)
  have hfg : ∫ x, g x * f x = ∫ y, f y * g y := integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  have hqg : ∫ x, g x * q x = Q * ∫ y, Real.log (σ (ψ y)) * g y := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ tsupport (g : Rd d → ℝ)
    · simp only
      rw [hq x (hgC hx)]
      ring
    · simp only
      rw [image_eq_zero_of_notMem_tsupport hx]
      ring
  rw [addFun_apply, addFun_apply, hfg, hqg, ← hlog]
  linarith

/-! ## 3. The deterministic comparison -/

/-- the bounded transform of a two-point functional, as an `[0, ∞)`-valued functional -/
def thetaD (dd : (ℕ → ℝ) → Rd d → Rd d → ℝ≥0∞) (y : ℕ → ℝ) (u v : Rd d) : ℝ≥0∞ :=
  ENNReal.ofReal (thetaE (dd y u v))

theorem measurable_thetaD {dd : (ℕ → ℝ) → Rd d → Rd d → ℝ≥0∞} (hdd : ∀ u v, Measurable fun y => dd y u v) :
    ∀ u v, Measurable fun y => thetaD dd y u v := fun u v =>
  ENNReal.measurable_ofReal.comp (measurable_thetaE.comp (hdd u v))

section Pointwise

variable {T K₁ : Set (Rd d)} [CompactSpace K₁] {dd : (ℕ → ℝ) → Rd d → Rd d → ℝ≥0∞}

omit [CompactSpace K₁] in
/-- finiteness and continuity of `thetaD dd y` on `K₁ × K₁` when `dd y` is an internal metric of a length metric -/
theorem thetaD_fin_cont {X : ContMetric d} (hX : X.IsLength) (hT : IsOpen T) (hK₁T : K₁ ⊆ T) {y : ℕ → ℝ}
    (hdy : ∀ z ∈ T, ∀ w ∈ T, dd y z w = X.internal T z w) :
    (∀ u ∈ K₁, ∀ v ∈ K₁, thetaD dd y u v ≠ ⊤) ∧
      ContinuousOn (fun p : Rd d × Rd d => thetaD dd y p.1 p.2) (K₁ ×ˢ K₁) := by
  refine ⟨fun _ _ _ _ => ENNReal.ofReal_ne_top, ?_⟩
  have hc : ContinuousOn (fun p : Rd d × Rd d => ENNReal.ofReal (thetaE (X.internal T p.1 p.2))) (K₁ ×ˢ K₁) :=
    (ENNReal.continuous_ofReal.comp continuous_thetaE).comp_continuousOn
      ((X.continuousOn_internal hX hT).mono (prod_mono hK₁T hK₁T))
  refine hc.congr fun p hp => ?_
  simp only [thetaD]
  rw [hdy p.1 (hK₁T hp.1) p.2 (hK₁T hp.2)]

/-- the values of the restriction functional of `thetaD dd` -/
theorem restrictPair_thetaD_apply {X : ContMetric d} (hX : X.IsLength) (hT : IsOpen T) (hK₁T : K₁ ⊆ T)
    {y : ℕ → ℝ} (hdy : ∀ z ∈ T, ∀ w ∈ T, dd y z w = X.internal T z w) {u v : Rd d} (hu : u ∈ K₁)
    (hv : v ∈ K₁) :
    restrictPair (thetaD dd) K₁ y (⟨u, hu⟩, ⟨v, hv⟩) = thetaE (X.internal T u v) := by
  obtain ⟨hf, hc⟩ := thetaD_fin_cont hX hT hK₁T hdy
  rw [restrictPair_apply hf hc]
  simp only [thetaD]
  rw [ENNReal.toReal_ofReal (thetaE_nonneg _), hdy u (hK₁T hu) v (hK₁T hv)]

/-- the restriction functional of `thetaD dd` passes the "finite values are bounded" test -/
theorem restrictPair_thetaD_good {X : ContMetric d} (hX : X.IsLength) (hT : IsOpen T) (hK₁T : K₁ ⊆ T)
    {y : ℕ → ℝ} (hdy : ∀ z ∈ T, ∀ w ∈ T, dd y z w = X.internal T z w) :
    ∃ c < 1, ∀ p, restrictPair (thetaD dd) K₁ y p < 1 → restrictPair (thetaD dd) K₁ y p ≤ c := by
  obtain ⟨c, hc, hcb⟩ := exists_thetaE_internal_le hX hT (isCompact_iff_compactSpace.2 ‹_›) hK₁T
  refine ⟨c, hc, fun p hp => ?_⟩
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := p
  rw [restrictPair_thetaD_apply hX hT hK₁T hdy hu hv] at hp ⊢
  exact hcb u hu v hv hp

/-- **The deterministic comparison** (one sample): `Xa`, `Xb` length metrics with `dd y`, `dd y'` their internal metrics
on `T`; if the restriction functionals of `θ ∘ dd` at `y`, `y'` are `Δ`-close, the one at `y'` has oscillation `≤ ωm` at
distance `≤ ρ₀` and no value in `(1 − κ, 1)`, and `Δ + ωm ≤ κ/2`, then for `ρ₀`-close pairs of points of `K₁`, with a
finite right side: `Xb(b₁, b₂; T) ≤ 1/κ` and `Xa(a₁, a₂; T) ≤ Xb(b₁, b₂; T) + 2(Δ + ωm)/κ²`. -/
theorem core_pointwise {Xa Xb : ContMetric d} (hXa : Xa.IsLength) (hXb : Xb.IsLength) (hT : IsOpen T)
    (hK₁T : K₁ ⊆ T) {y y' : ℕ → ℝ} (hdy : ∀ z ∈ T, ∀ w ∈ T, dd y z w = Xa.internal T z w)
    (hdy' : ∀ z ∈ T, ∀ w ∈ T, dd y' z w = Xb.internal T z w) {Δ ωm ρ₀ κ : ℝ} (hκ : 0 < κ) (hΔ0 : 0 ≤ Δ)
    (hωm : 0 ≤ ωm) (hsmall : Δ + ωm ≤ κ / 2)
    (hdist : dist (restrictPair (thetaD dd) K₁ y) (restrictPair (thetaD dd) K₁ y') ≤ Δ)
    (hmod : restrictPair (thetaD dd) K₁ y' ∉ modSet ρ₀ ωm)
    (hnear : restrictPair (thetaD dd) K₁ y' ∉ nearOneSet κ) {a1 a2 b1 b2 : Rd d} (ha1 : a1 ∈ K₁)
    (ha2 : a2 ∈ K₁) (hb1 : b1 ∈ K₁) (hb2 : b2 ∈ K₁) (h1 : dist a1 b1 ≤ ρ₀) (h2 : dist a2 b2 ≤ ρ₀)
    (hfin : Xb.internal T b1 b2 ≠ ⊤) :
    (Xb.internal T b1 b2).toReal ≤ 1 / κ ∧
      Xa.internal T a1 a2 ≤ Xb.internal T b1 b2 + ENNReal.ofReal (2 * (Δ + ωm) / κ ^ 2) := by
  obtain ⟨hfa, hca⟩ := thetaD_fin_cont hXa hT hK₁T hdy
  obtain ⟨hfb, hcb⟩ := thetaD_fin_cont hXb hT hK₁T hdy'
  -- the `Δ` step
  have hA := abs_sub_le_dist_restrictPair hfa hca hfb hcb ha1 ha2
  simp only [thetaD, ENNReal.toReal_ofReal (thetaE_nonneg _)] at hA
  rw [hdy a1 (hK₁T ha1) a2 (hK₁T ha2), hdy' a1 (hK₁T ha1) a2 (hK₁T ha2)] at hA
  -- the modulus step
  have hm : |restrictPair (thetaD dd) K₁ y' (⟨a1, ha1⟩, ⟨a2, ha2⟩) -
      restrictPair (thetaD dd) K₁ y' (⟨b1, hb1⟩, ⟨b2, hb2⟩)| ≤ ωm := by
    by_contra hcon
    rw [not_le] at hcon
    refine hmod ⟨(⟨a1, ha1⟩, ⟨a2, ha2⟩), (⟨b1, hb1⟩, ⟨b2, hb2⟩), ?_, hcon⟩
    rw [Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq]
    exact max_le h1 h2
  rw [restrictPair_thetaD_apply hXb hT hK₁T hdy', restrictPair_thetaD_apply hXb hT hK₁T hdy'] at hm
  -- the near-one step
  have hnb : thetaE (Xb.internal T b1 b2) ≤ 1 - κ := by
    by_contra hcon
    rw [not_le] at hcon
    refine hnear ⟨(⟨b1, hb1⟩, ⟨b2, hb2⟩), ?_, ?_⟩
    · rw [restrictPair_thetaD_apply hXb hT hK₁T hdy']
      exact hcon
    · rw [restrictPair_thetaD_apply hXb hT hK₁T hdy']
      exact thetaE_lt_one_iff.2 hfin
  have hab : thetaE (Xa.internal T a1 a2) ≤ thetaE (Xb.internal T b1 b2) + (Δ + ωm) := by
    have e1 := (abs_le.1 hA).2
    have e2 := (abs_le.1 hm).2
    linarith
  obtain ⟨-, hb', hle⟩ := le_add_of_thetaE_le hκ (by linarith) hsmall hnb hab
  exact ⟨hb', hle⟩

end Pointwise

/-- **The final real inequality**: `e^{β + t}(b + ε₁) ≤ e^β b + δ` when `b ≤ 1/κ`, `t ≤ τ₀`, `e^β ≤ Λ` and
`Λ((e^{τ₀} − 1)/κ + e^{τ₀} ε₁) ≤ δ`. -/
theorem core_real {bR ε₁ Λ κ t τ₀ β δ : ℝ} (hb0 : 0 ≤ bR) (hb : bR ≤ 1 / κ) (hκ : 0 < κ) (hε₁ : 0 ≤ ε₁)
    (ht : t ≤ τ₀) (hτ0 : 0 ≤ τ₀) (hβ : Real.exp β ≤ Λ)
    (hδ : Λ * ((Real.exp τ₀ - 1) / κ + Real.exp τ₀ * ε₁) ≤ δ) :
    Real.exp (β + t) * (bR + ε₁) ≤ Real.exp β * bR + δ := by
  have het : Real.exp t ≤ Real.exp τ₀ := Real.exp_le_exp.2 ht
  have hτ1 : 0 ≤ Real.exp τ₀ - 1 := by linarith [Real.one_le_exp hτ0]
  have hb' : (Real.exp τ₀ - 1) * bR ≤ (Real.exp τ₀ - 1) / κ := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hb hτ1
  have hin : (Real.exp t - 1) * bR + Real.exp t * ε₁ ≤ (Real.exp τ₀ - 1) / κ + Real.exp τ₀ * ε₁ := by
    have : (Real.exp t - 1) * bR ≤ (Real.exp τ₀ - 1) * bR := mul_le_mul_of_nonneg_right (by linarith) hb0
    have : Real.exp t * ε₁ ≤ Real.exp τ₀ * ε₁ := mul_le_mul_of_nonneg_right het hε₁
    linarith
  have hbr : 0 ≤ (Real.exp τ₀ - 1) / κ + Real.exp τ₀ * ε₁ := by positivity
  have e : Real.exp (β + t) * (bR + ε₁) = Real.exp β * bR + Real.exp β * ((Real.exp t - 1) * bR + Real.exp t * ε₁) := by
    rw [Real.exp_add]
    ring
  rw [e]
  have h1 : Real.exp β * ((Real.exp t - 1) * bR + Real.exp t * ε₁) ≤
      Real.exp β * ((Real.exp τ₀ - 1) / κ + Real.exp τ₀ * ε₁) :=
    mul_le_mul_of_nonneg_left hin (Real.exp_pos _).le
  have h2 : Real.exp β * ((Real.exp τ₀ - 1) / κ + Real.exp τ₀ * ε₁) ≤
      Λ * ((Real.exp τ₀ - 1) / κ + Real.exp τ₀ * ε₁) := mul_le_mul_of_nonneg_right hβ hbr
  linarith

/-! ## 4. One bound for all normalized LGFs -/

/-- **Pairings of normalized LGFs are tight** (one law `normLGFLaw d`): for a test function `φ` and `c ∈ ℝ`, there is `L`
with `P(L < c ⟨h, φ⟩) < η` for every normalized LGF `h` on any probability space. -/
theorem exists_prob_lt_normalized (hd : 2 ≤ d) (φ : TestRd d) (c : ℝ) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ L : ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d},
      IsNormalizedLGF h P → P {ω | L < c * h ω φ} < η := by
  have := l9b_normLGFLaw_prob (d := d) hd
  set E : ℕ → Set (DistRd d) := fun m => {x | (m : ℝ) < c * x φ} with hEdef
  have hEm : ∀ m, MeasurableSet (E m) := fun m =>
    measurableSet_lt measurable_const (measurable_const.mul (measurable_distOn_apply φ))
  have hanti : Antitone E := fun m m' hmm' x hx =>
    show (m : ℝ) < c * x φ from lt_of_le_of_lt (Nat.cast_le.2 hmm') hx
  have h0 : (⋂ m, E m) = ∅ := by
    ext x
    simp only [hEdef, mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
    exact exists_nat_ge _
  obtain ⟨m, hm⟩ := exists_measure_lt_of_antitone (normLGFLaw d) hEm hanti (by rw [h0, measure_empty]) hη
  refine ⟨m, fun {Ω} _ {P} _ {h} hh => ?_⟩
  exact lt_of_le_of_lt (l9b_preimage_le_normLGFLaw hd hh (E m)) hm

end SmallParameterAllDim.Mob
