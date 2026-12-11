import PositiveQMetric.S05.FineShellLaw
import PositiveQMetric.S05.DetectionScales

/-!
# Deterministic fine-shell detection and the bad-path probability

SV-05.4, the geometric/percolative step underlying (5.5), paper text lines
1236–1248 (PDF p. 23). This is the source-facing assembly of the checked
pieces in `BadChains`, `FineIndependence`, `FineShellLaw`, `PathCosts` and
`DetectionScales`:

* `s = 2^-ℓ`, mesh `s ℤ^d`, a site is bad when the fine crossing of the
  wide shell `B_(2Rs)(v) \ B_(Rs)(v)` is `< s c_(n-ℓ)` (strict quantile event);
* marginal bad probability `≤ p₀` by exact scaling (`FineSplitInput`);
* the full finite-family product bound by white-noise locality (no pairwise
  independence substitute), with range `⌈2(2R+B)⌉`;
* Peierls on the `(2M 2^ℓ+1)^d` initial sites gives
  `P(Eᶜ) ≤ (2M+1)^d exp(dℓ log 2 - c_A 2^ℓ)`;
* on `E` every path of macroscopic coordinate displacement `≥ w` in the
  working box `obox 0 M` has `D_n` length `≥ 2^-ℓ c_(n-ℓ) exp(ξ inf G_(ℓ,n))`.

The constants depend on `M, w, d, R, B, p₀`, not on `n, ℓ`. The second
theorem converts the path form into a lower bound for the annular crossing
distance `acrossDist`, the quantity whose tail is (5.5).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory
open HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal

namespace PositiveQMetric

/-- A path from the closed inner cube to the outside of the open outer cube
has coordinate displacement at least the width of the annulus. -/
theorem annulus_crossing_displacement {d : ℕ} {P : ℝ → Space d} {a b : ℝ}
    {z : Space d} {ρi ρo : ℝ} (hstart : P a ∈ cbox z ρi) (hstop : P b ∉ obox z ρo) :
    ∃ i, ρo - ρi ≤ |P b i - P a i| := by
  have : ∃ i, ρo ≤ |P b i - z i| := by
    by_contra h
    push Not at h
    exact hstop h
  obtain ⟨i, hi⟩ := this
  refine ⟨i, ?_⟩
  have h1 := hstart i
  have h2 := abs_sub_le (P b i) (P a i) (z i)
  linarith

/-- The lattice center `latPt s 0` is the origin. -/
theorem latPt_zero_eq {d : ℕ} (s : ℝ) : latPt s (0 : Zd d) = 0 := by
  ext i
  simp [HigherDimLFPP.DGZ.latPt_apply]

/-- **SV-05.4 (path form).** Fine-shell detection with the source's error
`C_A 2^{dℓ} exp(-c_A 2^ℓ)`, for every `ℓ_A ≤ ℓ ≤ n`. -/
theorem fine_shell_detection {d : ℕ} (hd : 0 < d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : HigherDimLFPP.WN d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (X : ℕ → Ω → C(Space d, ℝ)) (hX : ∀ n, Measurable (X n))
    (G F : ℕ → ℕ → Ω → C(Space d, ℝ)) {B : ℝ}
    (hsplit : FineSplitInput P W X G F B) (hbridge : FiniteCutoffDistanceInput d)
    {xi : ℝ} (hxi : 0 ≤ xi) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {theta : ℝ≥0∞} (htheta : theta ≤ 1) (hcount : (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹)
    (hsmall : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + B)⌉₊ + 1) ^ d))
    {M : ℕ} (hM : 1 ≤ M) {w : ℝ} (hw : 0 < w) :
    ∃ CA : ℝ, 0 < CA ∧ ∃ cA : ℝ, 0 < cA ∧ ∃ ellA : ℕ, ∀ ell n : ℕ, ellA ≤ ell → ell ≤ n →
      ∃ E : Set Ω, MeasurableSet E ∧
        P.real Eᶜ ≤ CA * Real.exp ((d : ℝ) * ell * Real.log 2 - cA * (2 : ℝ) ^ ell) ∧
        ∀ ω ∈ E, ∀ m : ℝ, (∀ x ∈ obox (0 : Space d) M, m ≤ G ell n ω x) →
          ∀ (path : ℝ → Space d) (a b : ℝ), a ≤ b → ContinuousOn path (Icc a b) →
            MapsTo path (Icc a b) (obox (0 : Space d) M) →
            (∃ i, w ≤ |path b i - path a i|) →
            ENNReal.ofReal (rscale ell * lowCrossingQuantile P X xi p₀ R (n - ell) *
                Real.exp (xi * m)) ≤
              HigherDimLQGMetric.curveLengthWith (weightedDistanceIn xi (X n ω) univ)
                path a b := by
  have hR' : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  obtain ⟨h, hh⟩ := exists_detection_scale hR' hw
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨(2 * (M : ℝ) + 1) ^ d, by positivity, Real.log 2 * rscale h,
    mul_pos hlog2 (rscale_pos h), h, fun ell n hell hln => ?_⟩
  obtain ⟨hae, hFm, hlaw, hloc⟩ := hsplit ell n hln
  set s := rscale ell with hsdef
  have hs : 0 < s := rscale_pos ell
  set c := lowCrossingQuantile P X xi p₀ R (n - ell) with hcdef
  have hc : 0 < c := lowCrossingQuantile_pos hd P X hX xi hp₀ hp₁ hR (n - ell)
  set N : ℕ := M * 2 ^ ell with hNdef
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hbox : obox (latPt s (0 : Zd d)) (s * N) = obox (0 : Space d) M := by
    rw [latPt_zero_eq, hNdef]
    congr 1
    push_cast
    rw [hsdef]
    calc rscale ell * ((M : ℝ) * 2 ^ ell) = (M : ℝ) * (rscale ell * 2 ^ ell) := by ring
      _ = M := by rw [rscale_mul_two_pow, mul_one]
  have hmarginal : ∀ v, P (fineShellBad xi (F ell n) s c R v) ≤ ENNReal.ofReal p₀ :=
    fun v => fineShellBad_probability P X hX (F ell n) xi hp₀ hp₁ hs R (n - ell) v
      (hlaw (latPt s v))
  have hloc' : ∀ v : Zd d, ∀ x ∈ cbox (latPt s v) (2 * R * s),
      Measurable[HigherDimLQGMetric.wnsSigma P W
        (cbox (latPt s v) ((2 * (R : ℝ) + B) * s)) s] (fun ω => F ell n ω x) := by
    intro v x hx
    have := hloc (latPt s v) (2 * R * s) (by positivity) x hx
    rwa [show (2 * (R : ℝ) + B) * s = 2 * R * s + B * rscale ell by rw [hsdef]; ring]
  have hproduct := fineShellBad_productBound hW (F ell n) xi hs c hR hloc'
  obtain ⟨hsm₁, hsm₂⟩ := hh ell hell
  obtain ⟨E, hEm, hEP, hEgood⟩ := fine_shell_detection_of_mesh_bounds P hbridge
    (X n) (G ell n) (F ell n) hFm hae hxi hs hc hw R N (2 ^ (ell - h))
    _ hR hN hsm₁ hsm₂ (ENNReal.ofReal p₀) theta hmarginal hproduct htheta hsmall hcount
  refine ⟨E, hEm, ?_, ?_⟩
  · -- the real-valued Peierls bound
    have hne : (2 * (N : ℝ≥0∞) + 1) ^ d * (2⁻¹ : ℝ≥0∞) ^ (2 ^ (ell - h)) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top (by simp) (by simp), by simp⟩)) (ENNReal.pow_ne_top (by simp))
    have hreal := ENNReal.toReal_mono hne hEP
    have heq : ((2 * (N : ℝ≥0∞) + 1) ^ d * (2⁻¹ : ℝ≥0∞) ^ (2 ^ (ell - h))).toReal =
        (2 * ((M * 2 ^ ell : ℕ) : ℝ) + 1) ^ d * ((2 : ℝ)⁻¹) ^ (2 ^ (ell - h) : ℕ) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_inv,
        ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (by simp)) (by simp),
        ENNReal.toReal_mul]
      simp [hNdef]
    rw [heq] at hreal
    exact hreal.trans (detection_peierls_bound d M hell)
  · intro ω hω m hm path a b hab hpath hmaps hmacro
    rw [← hbox] at hm hmaps
    exact hEgood ω hω m hm path a b hab hpath hmaps hmacro

/-- Lower bound for the annular crossing distance from a bound on every
continuous crossing path (stopped at its first exit). This consumes the
SV-04.1 identification `FiniteCutoffDistanceInput` only. -/
theorem le_acrossDist_of_paths {d : ℕ} (hd : 0 < d) (hbridge : FiniteCutoffDistanceInput d)
    (xi : ℝ) (φ : C(Space d, ℝ)) (z : Space d) {ρi ρo : ℝ} (hρi : 0 ≤ ρi) (hρ : ρi < ρo)
    {e : ℝ}
    (h : ∀ (path : ℝ → Space d) (a b : ℝ), a ≤ b → ContinuousOn path (Icc a b) →
      MapsTo path (Icc a b) (cbox z ρo) → path a ∈ cbox z ρi → path b ∉ obox z ρo →
      ENNReal.ofReal e ≤
        HigherDimLQGMetric.curveLengthWith (weightedDistanceIn xi φ univ) path a b) :
    e ≤ acrossDist xi φ z ρo ρi := by
  refine le_lfppSetDist (lsph_nonempty hd z hρi) (lsph_nonempty hd z (hρi.trans hρ.le))
    fun x hx y hy => ?_
  have hdist : ENNReal.ofReal e ≤ weightedDistanceIn xi φ univ x y := by
    rw [hbridge xi φ univ isOpen_univ convex_univ.isPreconnected x (mem_univ _) y (mem_univ _)]
    refine HigherDimLQGMetric.le_weylDistOn fun Q hQ hQ0 hQ1 _ => ?_
    have hx0 : Q 0 ∈ obox z ρo := by
      rw [hQ0]
      intro i
      exact lt_of_le_of_lt (hx.1 i) hρ
    have hy1 : Q 1 ∉ obox z ρo := by rw [hQ1]; exact hy.2
    obtain ⟨τ, hτ, hfront, hbefore⟩ := HigherDimLQGMetric.S6a.exists_first_exit
      (HigherDimLFPP.DGZ.isOpen_obox z ρo) hQ hx0 ⟨zero_le_one, le_rfl⟩ hy1
    have hτ1 : τ ≤ 1 := hτ.2
    have hclosure : closure (obox z ρo) ⊆ cbox z ρo :=
      closure_minimal (HigherDimLFPP.DGZ.obox_subset_cbox z ρo) (by
        simp only [cbox, ofPred_forall]
        exact isClosed_iInter fun i =>
          isClosed_le ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _) |>.sub
            continuous_const |>.abs) continuous_const)
    have hmaps : MapsTo Q (Icc 0 τ) (cbox z ρo) := by
      intro t ht
      rcases ht.2.eq_or_lt with h' | h'
      · rw [h']
        exact hclosure hfront.1
      · exact HigherDimLFPP.DGZ.obox_subset_cbox z ρo (hbefore t ⟨ht.1, h'⟩)
    have hstopτ : Q τ ∉ obox z ρo := by
      have := hfront.2
      rwa [(HigherDimLFPP.DGZ.isOpen_obox z ρo).interior_eq] at this
    have hstart : Q 0 ∈ cbox z ρi := by rw [hQ0]; exact hx.1
    have hQτ : ContinuousOn Q (Icc 0 τ) := hQ.mono (Icc_subset_Icc le_rfl hτ1)
    have hle := h Q 0 τ hτ.1 hQτ hmaps hstart hstopτ
    rw [finiteCutoff_curveLength_eq hbridge xi φ hQτ] at hle
    exact hle.trans (HigherDimLQGMetric.weightedLength_mono_interval le_rfl hτ.1 hτ1)
  rw [weightedDistanceIn_eq_ofReal xi φ.continuous (pcwJoined_univ x y)] at hdist
  exact (ENNReal.ofReal_le_ofReal_iff (lfppDistOn_nonneg _ _ _ _ _)).mp hdist

/-- **SV-05.4 (annular form).** On the detection event, the crossing distance
of a fixed coordinate-cube annulus `cbox z ρo \ obox z ρi` contained in the
working box, of width `ρo - ρi ≥ w`, is at least
`2^-ℓ c_(n-ℓ) exp(ξ inf_V G_(ℓ,n))`. -/
theorem fine_shell_detection_across {d : ℕ} (hd : 0 < d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : HigherDimLFPP.WN d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (X : ℕ → Ω → C(Space d, ℝ)) (hX : ∀ n, Measurable (X n))
    (G F : ℕ → ℕ → Ω → C(Space d, ℝ)) {B : ℝ}
    (hsplit : FineSplitInput P W X G F B) (hbridge : FiniteCutoffDistanceInput d)
    {xi : ℝ} (hxi : 0 ≤ xi) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {theta : ℝ≥0∞} (htheta : theta ≤ 1) (hcount : (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹)
    (hsmall : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + B)⌉₊ + 1) ^ d))
    {M : ℕ} (hM : 1 ≤ M) (z : Space d) {ρi ρo : ℝ} (hρi : 0 ≤ ρi) (hρ : ρi < ρo)
    (hA : cbox z ρo ⊆ obox (0 : Space d) M) :
    ∃ CA : ℝ, 0 < CA ∧ ∃ cA : ℝ, 0 < cA ∧ ∃ ellA : ℕ, ∀ ell n : ℕ, ellA ≤ ell → ell ≤ n →
      ∃ E : Set Ω, MeasurableSet E ∧
        P.real Eᶜ ≤ CA * Real.exp ((d : ℝ) * ell * Real.log 2 - cA * (2 : ℝ) ^ ell) ∧
        ∀ ω ∈ E, ∀ m : ℝ, (∀ x ∈ obox (0 : Space d) M, m ≤ G ell n ω x) →
          rscale ell * lowCrossingQuantile P X xi p₀ R (n - ell) * Real.exp (xi * m) ≤
            acrossDist xi (X n ω) z ρo ρi := by
  obtain ⟨CA, hCA, cA, hcA, ellA, hdet⟩ := fine_shell_detection hd P hW X hX G F hsplit
    hbridge hxi hR hp₀ hp₁ htheta hcount hsmall hM (sub_pos.mpr hρ)
  refine ⟨CA, hCA, cA, hcA, ellA, fun ell n hell hln => ?_⟩
  obtain ⟨E, hEm, hEP, hEgood⟩ := hdet ell n hell hln
  refine ⟨E, hEm, hEP, fun ω hω m hm => ?_⟩
  have hc := lowCrossingQuantile_pos hd P X hX xi hp₀ hp₁ hR (n - ell)
  apply le_acrossDist_of_paths hd hbridge xi (X n ω) z hρi hρ
  intro path a b hab hpath hmaps hstart hstop
  exact hEgood ω hω m hm path a b hab hpath (hmaps.mono_right hA)
    (annulus_crossing_displacement hstart hstop)

end PositiveQMetric

#print axioms PositiveQMetric.fine_shell_detection
#print axioms PositiveQMetric.le_acrossDist_of_paths
#print axioms PositiveQMetric.fine_shell_detection_across
