import PositiveQMetric.S18.SiteCover
import PositiveQMetric.S18.Inputs
import PositiveQMetric.S18.B_Inputs

/-!
# SV-18.5: uniform density of capped witnesses (Lemma 13.29, main assertion)

Paper text lines 4183–4222 (PDF pp. 79–80). For a buffered witness of
probability `≥ p_buf` at threshold `u = C₀ - γ(c)/8`, `γ(c) = (C₀-c)aH/AH`,
at least three quarters of the levels of every sufficiently small window
`Win(ε,R)` have capped-witness probability `≥ p*` at threshold `c`; the
cutoff `ε₀` depends only on `c`, `p_buf`, the buffer margins and the fixed
estimates, not on the radius `R` or the law.

Proof (blueprint SV-18.5). If a quarter of the levels `J` were bad, Lemma 2.9
(`S18LocalLabelConcentrationInput`) gives, outside probability
`Cc e^{-ac|J|}`, local labels at half the levels of `J` at every point; the
span envelope (`S18SpanEnvelopeInput`) fails at a sixteenth of the levels
at most, outside `Cs e^{-as|Win|}`. At every central time of the buffered
geodesic one level carries both, and the deterministic geometry
(`siteSuccess_of_label`: the closed capped constraint lies in `K`, the path
reaches radius `3r` after the visit, the outer visit interval has length
`≤ AH s`) turns it into a `SiteSuccess`. SV-18.4
(`not_buffered_of_site_cover`) then excludes the buffered witness, so its
probability is `≤ (Cc⁺+Cs⁺) e^{-a|Win|/4} → 0`, contradiction.

The conclusion is literally `S18UniformCappedDensityInput` of the backward
SV-18 prover (`B_Inputs.lean`), with the unit `s_R(0)`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

/-- Euclidean norm versus the cubical radius. -/
theorem norm_le_sqrt_mul_cubicalRadius {d : ℕ} (v : Space d) :
    ‖v‖ ≤ Real.sqrt d * cubicalRadius v := by
  rw [EuclideanSpace.norm_eq]
  have h : ∀ i, ‖v i‖ ≤ cubicalRadius v := fun i => norm_le_pi_norm (fun i => v i) i
  calc Real.sqrt (∑ i, ‖v i‖ ^ 2) ≤ Real.sqrt (∑ _i : Fin d, cubicalRadius v ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
          pow_le_pow_left₀ (norm_nonneg _) (h i) 2)
    _ = Real.sqrt d * cubicalRadius v := by
        have hρ0 : 0 ≤ cubicalRadius v := norm_nonneg _
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hρ0]

/-- The cubical radius is a norm: triangle inequality. -/
theorem cubicalRadius_sub_le {d : ℕ} (a b c : Space d) :
    cubicalRadius (a - c) ≤ cubicalRadius (a - b) + cubicalRadius (b - c) := by
  unfold cubicalRadius
  have : (fun i : Fin d => (a - c) i) =
      (fun i : Fin d => (a - b) i) + (fun i : Fin d => (b - c) i) := by
    funext i
    simp only [PiLp.sub_apply, Pi.add_apply]
    ring
  rw [this]
  exact norm_add_le _ _

theorem cubicalRadius_sub_comm {d : ℕ} (a b : Space d) :
    cubicalRadius (a - b) = cubicalRadius (b - a) := by
  unfold cubicalRadius
  have : (fun i : Fin d => (a - b) i) = -(fun i : Fin d => (b - a) i) := by
    funext i
    simp only [PiLp.sub_apply, Pi.neg_apply]
    ring
  rw [this, norm_neg]

/-- SV-18.5, deterministic geometry at one central time: a local label and a
span bound at a small enough radius give a `SiteSuccess`. -/
theorem siteSuccess_of_label {d : ℕ} (A B : ExtMetric (Space d)) (K : Set (Space d))
    (P : ℝ → K) {L c aH AH t r ρB ρE s : ℝ} {z : Space d}
    (hcont : ContinuousOn (fun τ => (P τ : Space d)) (Icc 0 L))
    (ht0 : 0 < t) (htL : t < L) (hr : 0 < r) (hs : 0 ≤ s)
    (hclear : ∀ y ∉ K, ρB ≤ dist (P t : Space d) y)
    (hend : ρE ≤ dist (P t : Space d) (P L : Space d))
    (hρB : Real.sqrt d * (9 / 2 * r) < ρB) (hρE : Real.sqrt d * (7 / 2 * r) < ρE)
    (hz : cubicalRadius ((P t : Space d) - z) < r / 2)
    (hno : ¬ CappedWitness A B z r c s AH)
    (hcross : MiddleShellLowerCrossing A z r (aH * s))
    (hspan : ∀ t₁ ∈ Icc 0 L, ∀ t₂ ∈ Icc 0 L, cubicalRadius ((P t₁ : Space d) - z) ≤ 3 * r →
      cubicalRadius ((P t₂ : Space d) - z) ≤ 3 * r → t₂ - t₁ ≤ AH * s) :
    SiteSuccess A B K P L c aH AH t := by
  have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  -- the capped constraint lies in K
  have hKzr : cappedConstraint z r ⊆ K := by
    intro x hx
    by_contra hxK
    have h1 := hclear x hxK
    have h2 : cubicalRadius ((P t : Space d) - x) ≤ 9 / 2 * r := by
      have := cubicalRadius_sub_le (P t : Space d) z x
      have h3 : cubicalRadius (z - x) ≤ 4 * r := by
        rw [cubicalRadius_sub_comm]; exact hx.2
      linarith
    have h4 : dist (P t : Space d) x ≤ Real.sqrt d * (9 / 2 * r) := by
      rw [dist_eq_norm]
      exact (norm_le_sqrt_mul_cubicalRadius _).trans (mul_le_mul_of_nonneg_left h2 hsd)
    linarith
  -- the far endpoint is outside radius 3r
  have hfarL : 3 * r ≤ cubicalRadius ((P L : Space d) - z) := by
    by_contra hlt
    push Not at hlt
    have h2 : cubicalRadius ((P t : Space d) - (P L : Space d)) ≤ 7 / 2 * r := by
      have := cubicalRadius_sub_le (P t : Space d) z (P L : Space d)
      have h3 : cubicalRadius (z - (P L : Space d)) < 3 * r := by
        rw [cubicalRadius_sub_comm]; exact hlt
      linarith
    have h4 : dist (P t : Space d) (P L : Space d) ≤ Real.sqrt d * (7 / 2 * r) := by
      rw [dist_eq_norm]
      exact (norm_le_sqrt_mul_cubicalRadius _).trans (mul_le_mul_of_nonneg_left h2 hsd)
    linarith
  set f : ℝ → ℝ := fun τ => cubicalRadius ((P τ : Space d) - z) with hf
  have hfc : ContinuousOn f (Icc 0 L) :=
    continuous_cubicalRadius.comp_continuousOn (hcont.sub continuousOn_const)
  -- β: first exit to radius 3r after t
  obtain ⟨β, hβ, htβ, hfβ, -⟩ := exists_first_ge (c := 3 * r)
    (hfc.mono (Icc_subset_Icc ht0.le le_rfl)) (by change f t < 3 * r; linarith)
    ⟨L, ⟨htL.le, le_rfl⟩, hfarL⟩
  -- α: slightly before t, still inside radius 3r
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuousOn_iff.mp hfc t ⟨ht0.le, htL.le⟩ (3 * r - f t)
    (by change 0 < 3 * r - f t; linarith)
  set α := t - min t δ / 2 with hα
  have hmin : 0 < min t δ := lt_min ht0 hδ
  have hα0 : 0 ≤ α := by
    have := min_le_left t δ; rw [hα]; linarith
  have hαt : α < t := by rw [hα]; linarith
  have hαI : α ∈ Icc 0 L := ⟨hα0, (hαt.trans htL).le⟩
  have hfα : f α ≤ 3 * r := by
    have hd : dist α t < δ := by
      rw [Real.dist_eq, hα]
      have := min_le_right t δ
      rw [abs_of_neg (by linarith)]
      linarith
    have := hδf α hαI hd
    rw [Real.dist_eq] at this
    have := (abs_lt.mp this).2
    linarith
  have hβI : β ∈ Icc 0 L := ⟨ht0.le.trans hβ.1, hβ.2⟩
  have hspanαβ : β - α ≤ AH * s := hspan α hαI β hβI hfα (le_of_eq hfβ)
  exact ⟨z, r, s, α, β, hr, hs, hKzr, hno, hcross, hα0, hαt, htβ, hβ.2, hspanαβ, hz,
    β, ⟨htβ.le, le_rfl⟩, le_of_eq hfβ.symm⟩

/-- SV-18.5, deterministic core: on the label and span-envelope events, with
levels small against the buffer margins and more than a quarter of the window
in `J`, there is no buffered witness at threshold `C₀ - γ(c)/8`. -/
theorem buffered_excluded_of_labels {d : ℕ} (A B : ExtMetric (Space d))
    (s : ℝ → Space d → ℝ) {C₀ c aH AH ε R sR aBuf ABuf ρBuf ρEnd : ℝ} (J : Set ℤ)
    (hC₀ : 0 < C₀) (hc0 : 0 ≤ c) (hcC : c < C₀) (haH : 0 < aH) (hAH : 0 < AH)
    (haA : aH ≤ AH) (hs : ∀ r z, 0 ≤ s r z)
    (hWfin : (HigherDimLQGMetric.scaleWin ε R).Finite)
    (hJW : J ⊆ HigherDimLQGMetric.scaleWin ε R)
    (hJcard : (1 / 4 : ℝ) * ((HigherDimLQGMetric.scaleWin ε R).ncard : ℝ) < (J.ncard : ℝ))
    (hsmallB : ∀ j ∈ HigherDimLQGMetric.scaleWin ε R,
      Real.sqrt d * (9 / 2 * (64 : ℝ) ^ j) < ρBuf * R)
    (hsmallE : ∀ j ∈ HigherDimLQGMetric.scaleWin ε R,
      Real.sqrt d * (7 / 2 * (64 : ℝ) ^ j) < ρEnd * R)
    (hloc : ∀ x ∈ cappedConstraint (0 : Space d) R,
      J.ncard ≤ 2 * {j ∈ J | LocalLabel A B s c aH AH x j}.ncard)
    (hspan : ∀ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R),
      ConstrainedGeodesic A (cappedConstraint (0 : Space d) R) Q 0 L →
      HasUnitSpeedOn (A.pt ∘ fun t => (Q t : Space d)) (Icc 0 L) →
      ∀ t ∈ Icc 0 L, 16 * {j ∈ HigherDimLQGMetric.scaleWin ε R |
        ¬ SpanGood s AH (fun τ => (Q τ : Space d)) L (Q t) ((64 : ℝ) ^ j)}.ncard ≤
          (HigherDimLQGMetric.scaleWin ε R).ncard)
    (hcomp : ∀ x y, B (x, y) ≤ ENNReal.ofReal C₀ * A (x, y)) :
    ¬ BufferedWitness A B (cappedConstraint (0 : Space d) R)
        (C₀ - (C₀ - c) * aH / AH / 8) sR aBuf ABuf (ρBuf * R) (ρEnd * R) := by
  rintro ⟨-, -, L, Q, hpos, hlo, -, hgeo, hunit, hcont, hratio, hclear, hend⟩
  have hLpos : 0 < L := lt_of_lt_of_le hpos hlo
  refine not_buffered_of_site_cover A B _ Q hLpos.le hC₀ hc0 hcC haH hAH haA hcomp
    hgeo hunit hcont ?_ hratio
  intro t ht
  have htI : t ∈ Icc 0 L := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hloct := hloc (Q t : Space d) (Q t).2
  have hspant := hspan L Q hgeo hunit t htI
  have hG2fin : {j ∈ HigherDimLQGMetric.scaleWin ε R |
      ¬ SpanGood s AH (fun τ => (Q τ : Space d)) L (Q t) ((64 : ℝ) ^ j)}.Finite :=
    hWfin.subset (fun j hj => hj.1)
  have hlt : {j ∈ HigherDimLQGMetric.scaleWin ε R |
      ¬ SpanGood s AH (fun τ => (Q τ : Space d)) L (Q t) ((64 : ℝ) ^ j)}.ncard <
      {j ∈ J | LocalLabel A B s c aH AH (Q t : Space d) j}.ncard := by
    have hlocR : (J.ncard : ℝ) ≤
        2 * ({j ∈ J | LocalLabel A B s c aH AH (Q t : Space d) j}.ncard : ℝ) := by
      exact_mod_cast hloct
    have hspanR : 16 * ({j ∈ HigherDimLQGMetric.scaleWin ε R |
        ¬ SpanGood s AH (fun τ => (Q τ : Space d)) L (Q t) ((64 : ℝ) ^ j)}.ncard : ℝ) ≤
        ((HigherDimLQGMetric.scaleWin ε R).ncard : ℝ) := by
      exact_mod_cast hspant
    have hW0 : (0 : ℝ) ≤ (HigherDimLQGMetric.scaleWin ε R).ncard := Nat.cast_nonneg _
    have : ({j ∈ HigherDimLQGMetric.scaleWin ε R |
        ¬ SpanGood s AH (fun τ => (Q τ : Space d)) L (Q t) ((64 : ℝ) ^ j)}.ncard : ℝ) <
        ({j ∈ J | LocalLabel A B s c aH AH (Q t : Space d) j}.ncard : ℝ) := by
      linarith
    exact_mod_cast this
  obtain ⟨j, hjG1, hjG2⟩ := Set.not_subset.mp fun hsub =>
    absurd (Set.ncard_le_ncard hsub hG2fin) (not_le.mpr hlt)
  have hjW : j ∈ HigherDimLQGMetric.scaleWin ε R := hJW hjG1.1
  have hspanj : SpanGood s AH (fun τ => (Q τ : Space d)) L (Q t) ((64 : ℝ) ^ j) := by
    by_contra hbad
    exact hjG2 ⟨hjW, hbad⟩
  obtain ⟨z, hz, hno, hcross⟩ := hjG1.2
  have hr : (0 : ℝ) < (64 : ℝ) ^ j := zpow_pos (by norm_num) _
  exact siteSuccess_of_label A B _ Q hcont (by linarith [ht.1]) (by linarith [ht.2])
    hr (hs _ _) (hclear t htI) (hend t ht).2 (hsmallB j hjW) (hsmallE j hjW)
    hz hno hcross (hspanj z hz)

/-- A short window is impossible below the cutoff `64^{-(N+1)}`. -/
theorem scaleWin_long {ε R N : ℝ} (hε : 0 < ε) (hε64 : ε < 1 / 64) (hR : 0 < R)
    (hεN : ε < (64 : ℝ) ^ (-(N + 1))) :
    N < ((HigherDimLQGMetric.scaleWin ε R).ncard : ℝ) := by
  have hcount := HigherDimLQGMetric.s4c_scaleWin_count hε hε64 hR
  have hpos : (0 : ℝ) < (64 : ℝ) ^ (N + 1) := Real.rpow_pos_of_pos (by norm_num) _
  have hεinv : ε < ((64 : ℝ) ^ (N + 1))⁻¹ := by
    rwa [← Real.rpow_neg (by norm_num)]
  have hinv : (64 : ℝ) ^ (N + 1) < ε⁻¹ := (lt_inv_comm₀ hε hpos).mp hεinv
  have hlog : N + 1 < Real.logb 64 ε⁻¹ :=
    (Real.lt_logb_iff_rpow_lt (by norm_num) (inv_pos.mpr hε)).mpr hinv
  linarith

/-- The exponential tail beats any fixed positive probability. -/
theorem exp_tail_lt {M a p W : ℝ} (hM : 0 ≤ M) (ha : 0 < a) (hp : 0 < p)
    (hW : max 0 (4 * Real.log ((M + 1) / p) / a) < W) :
    M * Real.exp (-a * (W / 4)) < p := by
  have h2 : 4 * Real.log ((M + 1) / p) / a < W := lt_of_le_of_lt (le_max_right _ _) hW
  have h3 : Real.log ((M + 1) / p) < a * (W / 4) := by
    have := (div_lt_iff₀ ha).mp h2
    linarith
  have h1 : Real.exp (-a * (W / 4)) ≤ p / (M + 1) := by
    have h4 : Real.exp (-Real.log ((M + 1) / p)) = p / (M + 1) := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    rw [← h4]
    exact Real.exp_le_exp.mpr (by linarith)
  calc M * Real.exp (-a * (W / 4)) ≤ M * (p / (M + 1)) := mul_le_mul_of_nonneg_left h1 hM
    _ < p := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

/-- Smallness of every level of the window against a positive margin. -/
theorem level_small {d : ℕ} {ε R ρ k : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hk : 0 ≤ k)
    (hk5 : k ≤ 9 / 2) (hε0 : 0 ≤ ε) (hε : ε < ρ / (5 * (Real.sqrt d + 1))) {j : ℤ}
    (hj : j ∈ HigherDimLQGMetric.scaleWin ε R) :
    Real.sqrt d * (k * (64 : ℝ) ^ j) < ρ * R := by
  have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hrle : (64 : ℝ) ^ j ≤ ε * R := hj.2
  have hden : 0 < 5 * (Real.sqrt d + 1) := by positivity
  have h2 : ε * (5 * (Real.sqrt d + 1)) < ρ := by rwa [lt_div_iff₀ hden] at hε
  have h3 : Real.sqrt d * k ≤ 5 * (Real.sqrt d + 1) := by nlinarith
  have h4 : Real.sqrt d * (k * (64 : ℝ) ^ j) ≤ (Real.sqrt d * k) * (ε * R) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hrle (mul_nonneg hsd hk)
  have h5 : (Real.sqrt d * k) * (ε * R) ≤ (5 * (Real.sqrt d + 1)) * (ε * R) :=
    mul_le_mul_of_nonneg_right h3 (mul_nonneg hε0 hR.le)
  have h6 : (5 * (Real.sqrt d + 1)) * (ε * R) < ρ * R := by
    have := mul_lt_mul_of_pos_right h2 hR
    linarith
  linarith

/-- SV-18.5 (Lemma 13.29, main assertion), conditional on Lemma 2.9's label
concentration and Lemma 13.14's span envelope: the backward prover's
`S18UniformCappedDensityInput`, with the cutoff uniform in the radius. -/
theorem capped_density_of_buffered {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A B : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
    {C₀ aH AH pStar : ℝ} (hC₀ : 0 < C₀) (haH : 0 < aH) (hAH : 0 < AH) (haA : aH ≤ AH)
    (hs : ∀ r z ω, 0 ≤ s r z ω)
    (hcomp : ∀ᵐ ω ∂P, ∀ x y, B ω (x, y) ≤ ENNReal.ofReal C₀ * A ω (x, y))
    (hlabel : S18LocalLabelConcentrationInput P A B s C₀ aH AH pStar)
    (hspanI : S18SpanEnvelopeInput P A s AH) :
    S18UniformCappedDensityInput P A B (fun R ω => s R 0 ω) C₀ aH AH pStar := by
  intro c hc1 hc2 p aBuf ABuf ρBuf ρEnd hp haBuf hABuf hρBuf hρEnd
  obtain ⟨Cc, ac, hac, hL⟩ := hlabel c hc1 hc2
  obtain ⟨Cs, as, has, hS⟩ := hspanI
  have hc0 : 0 ≤ c := by linarith
  have ha0 : 0 < min ac as := lt_min hac has
  have hM0 : 0 ≤ max Cc 0 + max Cs 0 := add_nonneg (le_max_right _ _) (le_max_right _ _)
  have hε₂pos : 0 < min ρBuf ρEnd / (5 * (Real.sqrt d + 1)) :=
    div_pos (lt_min hρBuf hρEnd) (by positivity)
  have hε₁pos : 0 < (64 : ℝ) ^ (-(max 0 (4 * Real.log
      ((max Cc 0 + max Cs 0 + 1) / p) / min ac as) + 1)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨min (1 / 64) (min ((64 : ℝ) ^ (-(max 0 (4 * Real.log
      ((max Cc 0 + max Cs 0 + 1) / p) / min ac as) + 1)))
      (min ρBuf ρEnd / (5 * (Real.sqrt d + 1)))),
    lt_min (by norm_num) (lt_min hε₁pos hε₂pos), ?_⟩
  intro R hR hbuf ε hε
  have hε0 : 0 < ε := hε.1
  have hε64 : ε < 1 / 64 := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have hεε₁ := lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_left _ _))
  have hεε₂ := lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_right _ _))
  have hWfin := HigherDimLQGMetric.s4c_scaleWin_finite hε0 hR
  by_contra hdens
  have hdens' : (({j ∈ HigherDimLQGMetric.scaleWin ε R |
      j ∈ S18CappedGoodLevels P A B (fun R ω => s R 0 ω) AH pStar c} : Set ℤ).ncard : ℝ) <
      (3 / 4 : ℝ) * ((HigherDimLQGMetric.scaleWin ε R).ncard : ℝ) := by
    unfold S18ScaleDensity at hdens
    exact not_le.mp hdens
  have hJcard := HigherDimLQGMetric.s4c_bad_scale_count hWfin
    (· ∈ S18CappedGoodLevels P A B (fun R ω => s R 0 ω) AH pStar c) hdens'
  set J := HigherDimLQGMetric.scaleWin ε R \ {j ∈ HigherDimLQGMetric.scaleWin ε R |
      j ∈ S18CappedGoodLevels P A B (fun R ω => s R 0 ω) AH pStar c} with hJ
  have hJW : J ⊆ HigherDimLQGMetric.scaleWin ε R := sdiff_subset
  have hJbad : ∀ j ∈ J, P {ω | CappedWitness (A ω) (B ω) 0 ((64 : ℝ) ^ j) c
      (s ((64 : ℝ) ^ j) 0 ω) AH} < ENNReal.ofReal pStar := by
    intro j hj
    have hjG : j ∉ S18CappedGoodLevels P A B (fun R ω => s R 0 ω) AH pStar c :=
      fun hjG => hj.2 ⟨hj.1, hjG⟩
    exact not_le.mp hjG
  have hLJ := hL R hR ε hε0 hε64 J hJW hJbad
  have hSW := hS R hR ε hε0 hε64
  have hWlong := scaleWin_long (R := R) hε0 hε64 hR hεε₁
  have hincl : {ω | BufferedWitness (A ω) (B ω) (cappedConstraint (0 : Space d) R)
      (C₀ - (C₀ - c) * aH / AH / 8) (s R 0 ω) aBuf ABuf (ρBuf * R) (ρEnd * R)} ⊆
      {ω | ¬ ∀ x ∈ cappedConstraint (0 : Space d) R,
        J.ncard ≤ 2 * {j ∈ J | LocalLabel (A ω) (B ω) (fun r z => s r z ω) c aH AH x j}.ncard} ∪
      {ω | ¬ ∀ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R),
        ConstrainedGeodesic (A ω) (cappedConstraint (0 : Space d) R) Q 0 L →
        HasUnitSpeedOn ((A ω).pt ∘ fun t => (Q t : Space d)) (Icc 0 L) →
        ∀ t ∈ Icc 0 L, 16 * {j ∈ HigherDimLQGMetric.scaleWin ε R |
          ¬ SpanGood (fun r z => s r z ω) AH (fun τ => (Q τ : Space d)) L (Q t)
            ((64 : ℝ) ^ j)}.ncard ≤ (HigherDimLQGMetric.scaleWin ε R).ncard} ∪
      {ω | ¬ ∀ x y, B ω (x, y) ≤ ENNReal.ofReal C₀ * A ω (x, y)} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, mem_setOf_eq, not_or, not_not] at hnot
    exact buffered_excluded_of_labels (A ω) (B ω) (fun r z => s r z ω) J hC₀ hc0 hc2 haH hAH
      haA (fun r z => hs r z ω) hWfin hJW hJcard
      (fun j hj => level_small hR hρBuf (by norm_num) le_rfl hε0.le
        (lt_of_lt_of_le hεε₂ (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))) hj)
      (fun j hj => level_small hR hρEnd (by norm_num) (by norm_num) hε0.le
        (lt_of_lt_of_le hεε₂ (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity))) hj)
      hnot.1.1 hnot.1.2 hnot.2 hω
  have hnull : P {ω | ¬ ∀ x y, B ω (x, y) ≤ ENNReal.ofReal C₀ * A ω (x, y)} = 0 :=
    ae_iff.mp hcomp
  have hupper := (measure_mono (μ := P) hincl).trans ((measure_union_le (μ := P) _ _).trans
    (add_le_add (measure_union_le (μ := P) _ _) le_rfl))
  rw [hnull, add_zero] at hupper
  have hupper' := hupper.trans (add_le_add hLJ hSW)
  have hW0 : (0 : ℝ) ≤ (HigherDimLQGMetric.scaleWin ε R).ncard := Nat.cast_nonneg _
  have hexpJ : Real.exp (-ac * J.ncard) ≤
      Real.exp (-(min ac as) * ((HigherDimLQGMetric.scaleWin ε R).ncard / 4)) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul (min_le_left ac as)
      (by linarith : ((HigherDimLQGMetric.scaleWin ε R).ncard : ℝ) / 4 ≤ J.ncard)
      (by positivity) hac.le
    linarith
  have hexpW : Real.exp (-as * (HigherDimLQGMetric.scaleWin ε R).ncard) ≤
      Real.exp (-(min ac as) * ((HigherDimLQGMetric.scaleWin ε R).ncard / 4)) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul (min_le_right ac as)
      (by linarith : ((HigherDimLQGMetric.scaleWin ε R).ncard : ℝ) / 4 ≤
        (HigherDimLQGMetric.scaleWin ε R).ncard) (by positivity) has.le
    linarith
  have hsum : ENNReal.ofReal (Cc * Real.exp (-ac * J.ncard)) +
      ENNReal.ofReal (Cs * Real.exp (-as * (HigherDimLQGMetric.scaleWin ε R).ncard)) ≤
      ENNReal.ofReal ((max Cc 0 + max Cs 0) *
        Real.exp (-(min ac as) * ((HigherDimLQGMetric.scaleWin ε R).ncard / 4))) := by
    rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add
      (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (le_max_left Cc 0)
        (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left hexpJ (le_max_right _ _))))
      (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (le_max_left Cs 0)
        (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left hexpW (le_max_right _ _))))
  have htail := exp_tail_lt hM0 ha0 hp hWlong
  have hfinal := (hbuf.trans hupper').trans hsum
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hfinal
  linarith

end PositiveQMetric

#print axioms PositiveQMetric.norm_le_sqrt_mul_cubicalRadius
#print axioms PositiveQMetric.siteSuccess_of_label
#print axioms PositiveQMetric.buffered_excluded_of_labels
#print axioms PositiveQMetric.capped_density_of_buffered
