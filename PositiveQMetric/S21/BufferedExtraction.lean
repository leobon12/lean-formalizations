import PositiveQMetric.S21.OptimalStrong
import PositiveQMetric.S18.Constrained
import PositiveQMetric.S13.Lemma13_1
import LQGMetric.Metric.WeylConcat

/-!
# SV-21.4: extraction of buffered upper witnesses

Theorem 13.46, first paragraph, paper p. 96, text lines 5044–5047, and the
buffered-witness paragraph preceding Lemma 13.29 (SV-21.4 of the blueprint).
For a strong competitor `D` and a deterministic threshold `0 < t`, positive
probability of a strict discrepancy `t D(x,y) < E(x,y)` gives one **fixed**
countably coded configuration — an annular closed constraint
`cappedConstraint (N e₁) N` with clearance `1`, central-half reserve
`1/(n_E+1)` and length bounds `[s/(n_L+1), (n_L+1)s]` relative to a given
positive unit `s` — whose literal `BufferedWitness` event has positive
(outer) probability.

The geodesic of the discrepant pair comes from Lemma 13.1 for strong
assignments (`S13.lemma13_1`, no inputs): finite pairs are joined by
Euclidean-continuous unit-speed `D`-geodesics. A global geodesic inside the
constraint is a constrained geodesic, and the constrained canonical distance is
at least the global one, so the discrepancy persists. No deterministic-point
finiteness is used, and no measurability of the witness event is needed (outer
measure and countable subadditivity).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

/-- A curve with `edist (F u) (F v) = |u - v|` on `[0,L]` has unit speed and
is continuous there. -/
theorem s21_unitSpeed_of_isometric {E : Type*} [PseudoEMetricSpace E] {F : ℝ → E} {L : ℝ}
    (hF : ∀ u ∈ Icc 0 L, ∀ v ∈ Icc 0 L, edist (F u) (F v) = ENNReal.ofReal |u - v|) :
    HasUnitSpeedOn F (Icc 0 L) ∧ ContinuousOn F (Icc 0 L) := by
  have hLip : LipschitzOnWith 1 F (Icc 0 L) := by
    intro u hu v hv
    rw [hF u hu v hv, ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]
  refine ⟨hasUnitSpeedOn_Icc_iff'.mpr fun s t hs hst ht => le_antisymm ?_ ?_, hLip.continuousOn⟩
  · have hsub : Icc s t ⊆ Icc 0 L := Icc_subset_Icc hs ht
    calc curveLength F s t = eVariationOn (F ∘ id) (Icc s t) := rfl
      _ ≤ (1 : ℝ≥0) * eVariationOn id (Icc s t) :=
          (hLip.mono hsub).comp_eVariationOn_le (mapsTo_id _)
      _ = ENNReal.ofReal (t - s) := by rw [eVariationOn_id_Icc, ENNReal.coe_one, one_mul]
  · calc ENNReal.ofReal (t - s) = edist (F s) (F t) := by
          rw [hF s ⟨hs, hst.trans ht⟩ t ⟨hs.trans hst, ht⟩, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr hst)]
      _ ≤ curveLength F s t := edist_le_curveLength F hst

/-- Coordinates of Euclidean vectors are bounded by the Euclidean norm, and the
cubical radius (sup norm) is bounded by it as well. -/
theorem s21_cubicalRadius_le_norm {d : ℕ} (v : Space d) : cubicalRadius v ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun i => PiLp.norm_apply_le v i

theorem s21_abs_apply_le_cubicalRadius {d : ℕ} (v : Space d) (i : Fin d) :
    |v i| ≤ cubicalRadius v :=
  norm_le_pi_norm (fun j : Fin d => v j) i

theorem s21_abs_cubicalRadius_sub_le {d : ℕ} (a b : Space d) :
    |cubicalRadius a - cubicalRadius b| ≤ ‖a - b‖ := by
  have h := abs_norm_sub_norm_le (fun i : Fin d => a i) (fun i : Fin d => b i)
  have heq : (fun i : Fin d => a i) - (fun i : Fin d => b i) = fun i : Fin d => (a - b) i := by
    funext i; simp
  rw [heq] at h
  exact h.trans (s21_cubicalRadius_le_norm (a - b))

/-- The fixed annular constraints `cappedConstraint (N e₁) N`: every point of
the Euclidean ball of radius `M` lies inside with clearance `1` once
`4(M+1) ≤ N`. -/
theorem s21_annulus_clearance {d : ℕ} (hd : 1 ≤ d) {M : ℝ} (hM : 0 ≤ M) (N : ℕ)
    (hN : 4 * (M + 1) ≤ N) (x : Space d) (hx : ‖x‖ ≤ M) :
    x ∈ cappedConstraint ((N : ℝ) • EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)) N ∧
      ∀ y ∉ cappedConstraint ((N : ℝ) • EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)) N,
        1 ≤ dist x y := by
  set z : Space d := (N : ℝ) • EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) with hz
  have hznorm : ‖z‖ = N := by simp [hz, norm_smul]
  have hlow : (N : ℝ) - M ≤ cubicalRadius (x - z) := by
    have h0 := s21_abs_apply_le_cubicalRadius (x - z) ⟨0, hd⟩
    have hx0 : |x ⟨0, hd⟩| ≤ M := (PiLp.norm_apply_le x _).trans hx
    have hz0 : z ⟨0, hd⟩ = N := by simp [hz]
    have : (x - z) ⟨0, hd⟩ = x ⟨0, hd⟩ - N := by simp [hz0]
    rw [this] at h0
    have := abs_le.mp hx0
    have h1 : (N : ℝ) - M ≤ |x ⟨0, hd⟩ - N| := by
      rw [abs_sub_comm]; exact (le_abs_self _).trans' (by linarith)
    linarith
  have hhigh : cubicalRadius (x - z) ≤ N + M := by
    calc cubicalRadius (x - z) ≤ ‖x - z‖ := s21_cubicalRadius_le_norm _
      _ ≤ ‖x‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ N + M := by rw [hznorm]; linarith
  refine ⟨⟨by linarith, by linarith⟩, fun y hy => ?_⟩
  simp only [cappedConstraint, mem_ofPred_eq, not_and_or, not_le] at hy
  have hcr := s21_abs_cubicalRadius_sub_le (x - z) (y - z)
  rw [sub_sub_sub_cancel_right] at hcr
  rw [dist_eq_norm]
  rcases hy with hy | hy
  · have := (abs_le.mp hcr).2
    linarith
  · have := (abs_le.mp hcr).1
    linarith

/-- SV-21.4, deterministic part: a global unit-speed `D`-geodesic from `x` to
`y` (Euclidean continuous) lying in `K` with clearance and central-half
separation, of length within the stated bounds and with `c L < E(x,y)`, is a
literal buffered witness in `K` (after clamping the time parameter). -/
theorem s21_bufferedWitness_of_geodesic {d : ℕ} (D E : ExtMetric (Space d))
    (K : Set (Space d)) {c s aBuf ABuf ρBuf ρEnd L : ℝ} (γ : ℝ → Space d) (hL : 0 < L)
    (hγc : ContinuousOn γ (Icc 0 L))
    (hγ : ∀ u ∈ Icc 0 L, ∀ v ∈ Icc 0 L, D (γ u, γ v) = ENNReal.ofReal |u - v|)
    (hK : ∀ u ∈ Icc 0 L, γ u ∈ K) (hρBuf : 0 < ρBuf) (hρEnd : 0 < ρEnd)
    (hclear : ∀ u ∈ Icc 0 L, ∀ y ∉ K, ρBuf ≤ dist (γ u) y)
    (hend : ∀ u ∈ Icc (L / 4) (3 * L / 4), ρEnd ≤ dist (γ u) (γ 0) ∧ ρEnd ≤ dist (γ u) (γ L))
    (ha : 0 < aBuf * s) (haL : aBuf * s ≤ L) (hLA : L ≤ ABuf * s)
    (hdisc : ENNReal.ofReal c * ENNReal.ofReal L < E (γ 0, γ L)) :
    BufferedWitness D E K c s aBuf ABuf ρBuf ρEnd := by
  let π : ℝ → Icc 0 L := projIcc 0 L hL.le
  let P : ℝ → K := fun u => ⟨γ (π u), hK _ (π u).2⟩
  have hPeq : ∀ u ∈ Icc 0 L, (P u : Space d) = γ u := fun u hu => by
    simp only [P, π, projIcc_of_mem hL.le hu]
  have hP0 : (P 0 : Space d) = γ 0 := hPeq 0 ⟨le_rfl, hL.le⟩
  have hPL : (P L : Space d) = γ L := hPeq L ⟨hL.le, le_rfl⟩
  obtain ⟨hunit, hcontD⟩ := s21_unitSpeed_of_isometric (F := D.pt ∘ fun u => (P u : Space d))
    (L := L) (fun u hu v hv => by
      simp only [Function.comp, ExtMetric.edist_pt, hPeq u hu, hPeq v hv]
      exact hγ u hu v hv)
  have hlen : D.len (fun u => (P u : Space d)) 0 L = ENNReal.ofReal L := by
    have := curveLength_of_hasUnitSpeedOn hunit (s := 0) (t := L) ⟨le_rfl, hL.le⟩ ⟨hL.le, le_rfl⟩
    rw [sub_zero] at this
    exact this
  have hcurve : D.IsCurve (fun u => (P u : Space d)) 0 L := ⟨hL.le, hcontD⟩
  have hgeo : ConstrainedGeodesic D K P 0 L := by
    refine ⟨hcurve, le_antisymm ?_ (D.internal_le_len K hcurve fun u _ => (P u).2)⟩
    rw [hlen]
    have h1 := D.le_internal K (P 0, P L)
    simp only [hP0, hPL, hγ 0 ⟨le_rfl, hL.le⟩ L ⟨hL.le, le_rfl⟩, zero_sub, abs_neg,
      abs_of_pos hL] at h1
    exact h1
  refine ⟨hρBuf, hρEnd, L, P, ha, haL, hLA, hgeo, hunit,
    hγc.congr fun u hu => hPeq u hu, ?_, fun u hu y hy => ?_, fun u hu => ?_⟩
  · calc ENNReal.ofReal c * ENNReal.ofReal L < E (γ 0, γ L) := hdisc
      _ = E ((P 0 : Space d), (P L : Space d)) := by rw [hP0, hPL]
      _ ≤ E.internal K (P 0, P L) := E.le_internal K (P 0, P L)
  · rw [hPeq u hu]; exact hclear u hu y hy
  · have hu' : u ∈ Icc 0 L := ⟨by linarith [hu.1, hL], by linarith [hu.2, hL]⟩
    rw [hPeq u hu', hP0, hPL]
    exact hend u hu

/-- Positive Euclidean separation of the central half from both endpoints, for
an injective continuous curve (here: a `D`-geodesic of positive length). -/
theorem s21_exists_center_reserve {d : ℕ} (D : ExtMetric (Space d)) (γ : ℝ → Space d)
    {L : ℝ} (hL : 0 < L) (hγc : ContinuousOn γ (Icc 0 L))
    (hγ : ∀ u ∈ Icc 0 L, ∀ v ∈ Icc 0 L, D (γ u, γ v) = ENNReal.ofReal |u - v|) :
    ∃ n : ℕ, ∀ u ∈ Icc (L / 4) (3 * L / 4),
      1 / ((n : ℝ) + 1) ≤ dist (γ u) (γ 0) ∧ 1 / ((n : ℝ) + 1) ≤ dist (γ u) (γ L) := by
  have hsub : Icc (L / 4) (3 * L / 4) ⊆ Icc 0 L :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hne : (Icc (L / 4) (3 * L / 4)).Nonempty := nonempty_Icc.mpr (by linarith)
  have hpos (e : ℝ) (he : e ∈ Icc 0 L) (hfar : ∀ u ∈ Icc (L / 4) (3 * L / 4), e ≠ u ∧ L / 4 ≤ |u - e|) :
      ∃ m > 0, ∀ u ∈ Icc (L / 4) (3 * L / 4), m ≤ dist (γ u) (γ e) := by
    have hcont : ContinuousOn (fun u => dist (γ u) (γ e)) (Icc (L / 4) (3 * L / 4)) :=
      continuous_dist.comp_continuousOn ((hγc.mono hsub).prodMk continuousOn_const)
    obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont
    refine ⟨dist (γ u₀) (γ e), ?_, fun u hu => hmin hu⟩
    apply dist_pos.mpr
    intro heq
    have h1 := hγ u₀ (hsub hu₀) e he
    rw [heq, D.self] at h1
    have h2 : 0 < |u₀ - e| := lt_of_lt_of_le (by linarith) (hfar u₀ hu₀).2
    exact (ENNReal.ofReal_pos.mpr h2).ne' h1.symm
  obtain ⟨m₀, hm₀, h₀⟩ := hpos 0 ⟨le_rfl, hL.le⟩ fun u hu =>
    ⟨by intro h; rw [← h] at hu; linarith [hu.1], by
      rw [sub_zero, abs_of_nonneg (by linarith [hu.1])]; exact hu.1⟩
  obtain ⟨m₁, hm₁, h₁⟩ := hpos L ⟨hL.le, le_rfl⟩ fun u hu =>
    ⟨by intro h; rw [← h] at hu; linarith [hu.2], by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hu.2])]; linarith [hu.2]⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hm₀ hm₁)
  exact ⟨n, fun u hu => ⟨(hn.le.trans (min_le_left _ _)).trans (h₀ u hu),
    (hn.le.trans (min_le_right _ _)).trans (h₁ u hu)⟩⟩

/-- Rational length reserves relative to a positive unit. -/
theorem s21_exists_length_reserve {L s : ℝ} (hL : 0 < L) (hs : 0 < s) :
    ∃ n : ℕ, 0 < 1 / ((n : ℝ) + 1) * s ∧ 1 / ((n : ℝ) + 1) * s ≤ L ∧ L ≤ ((n : ℝ) + 1) * s := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (s / L) (L / s))
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  refine ⟨n, by positivity, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hn1]
    have : s / L < n + 1 := (le_max_left _ _).trans_lt (by linarith)
    rw [div_lt_iff₀ hL] at this
    linarith
  · have : L / s < n + 1 := (le_max_right _ _).trans_lt (by linarith)
    rw [div_lt_iff₀ hs] at this
    linarith

/-- **SV-21.4, buffered witnesses.** For a strong competitor `D` (any
canonical/other assignment `E`), a positive unit `s`, and a deterministic
threshold `t > 0` whose strict discrepancy event has positive probability,
some fixed countably coded configuration — annulus `cappedConstraint (N e₁) N`
with clearance `1`, central-half reserve `1/(n_E+1)`, length window
`[s/(n_L+1), (n_L+1) s]` — has a literal buffered witness of positive
(outer) probability. -/
theorem s21_exists_buffered_witness (p : Assembly.Parameters) (D E : Assembly.Rule p)
    (hD : Assembly.Strong p D)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : Ω → Distribution p.d) (hh : HigherDimLQGMetric.IsNormalizedLGF h μ)
    (s : Ω → ℝ) (hs : ∀ ω, 0 < s ω) {t : ℝ} (ht : 0 < t)
    (hpos : 0 < μ {ω | ∃ x y, ENNReal.ofReal t * (D (h ω)).toExtMetric (x, y) <
      (E (h ω)).toExtMetric (x, y)}) :
    ∃ N nE nL : ℕ, 0 < μ {ω | BufferedWitness (D (h ω)).toExtMetric (E (h ω)).toExtMetric
      (cappedConstraint ((N : ℝ) • EuclideanSpace.single
        (⟨0, le_trans (by norm_num) p.dimension⟩ : Fin p.d) (1 : ℝ)) N)
      t (s ω) (1 / ((nL : ℝ) + 1)) ((nL : ℝ) + 1) 1 (1 / ((nE : ℝ) + 1))} := by
  have hd : 1 ≤ p.d := le_trans (by norm_num) p.dimension
  set W : ℕ × ℕ × ℕ → Set Ω := fun k => {ω | BufferedWitness (D (h ω)).toExtMetric
      (E (h ω)).toExtMetric (cappedConstraint ((k.1 : ℝ) • EuclideanSpace.single
        (⟨0, hd⟩ : Fin p.d) (1 : ℝ)) k.1)
      t (s ω) (1 / ((k.2.2 : ℝ) + 1)) ((k.2.2 : ℝ) + 1) 1 (1 / ((k.2.1 : ℝ) + 1))} with hW
  by_contra hall
  push Not at hall
  have hnull : ∀ k, μ (W k) = 0 := fun k => le_antisymm (hall k.1 k.2.1 k.2.2) bot_le
  have hgeom := (S13.lemma13_1 p D hD.2.1 hD.1 hD.2.2 μ h hh).1
  have hcover : ∀ᵐ ω ∂μ, (∃ x y, ENNReal.ofReal t * (D (h ω)).toExtMetric (x, y) <
      (E (h ω)).toExtMetric (x, y)) → ω ∈ ⋃ k, W k := by
    filter_upwards [hgeom] with ω hω
    rintro ⟨x, y, hxy⟩
    have hfin : D (h ω) (x, y) < ⊤ := by
      by_contra hinf
      rw [not_lt, top_le_iff] at hinf
      have : (D (h ω)).toExtMetric (x, y) = ⊤ := hinf
      rw [this, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ht).ne'] at hxy
      exact not_top_lt hxy
    obtain ⟨γ, hγ0, hγL, hγc, hγ⟩ := hω.2.2.2 x y hfin
    set L := (D (h ω) (x, y)).toReal with hLdef
    have hxyne : x ≠ y := by
      rintro rfl
      have : (E (h ω)).toExtMetric (x, x) = 0 := (E (h ω)).toExtMetric.self x
      rw [this] at hxy
      exact not_lt_zero hxy
    have hLpos : 0 < L := by
      apply ENNReal.toReal_pos _ hfin.ne
      intro h0
      exact hxyne (((D (h ω)).toExtMetric.eq_zero_iff x y).mp h0)
    have hγ' : ∀ u ∈ Icc 0 L, ∀ v ∈ Icc 0 L,
        (D (h ω)).toExtMetric (γ u, γ v) = ENNReal.ofReal |u - v| := hγ
    obtain ⟨M₀, hM₀⟩ := ((isCompact_Icc.image_of_continuousOn hγc).isBounded).exists_norm_le
    set M := max M₀ 0
    obtain ⟨N, hN⟩ := exists_nat_ge (4 * (M + 1))
    have hann := fun u (hu : u ∈ Icc 0 L) => s21_annulus_clearance hd (le_max_right M₀ 0) N hN
      (γ u) ((hM₀ _ (mem_image_of_mem γ hu)).trans (le_max_left _ _))
    obtain ⟨nE, hnE⟩ := s21_exists_center_reserve (D (h ω)).toExtMetric γ hLpos hγc hγ'
    obtain ⟨nL, hnL1, hnL2, hnL3⟩ := s21_exists_length_reserve hLpos (hs ω)
    refine mem_iUnion.mpr ⟨(N, nE, nL), ?_⟩
    simp only [hW, mem_ofPred_eq]
    apply s21_bufferedWitness_of_geodesic _ _ _ γ hLpos hγc hγ'
      (fun u hu => (hann u hu).1) one_pos (by positivity)
      (fun u hu y hy => (hann u hu).2 y hy) hnE hnL1 hnL2 hnL3
    rw [hγ0, hγL, hLdef, ENNReal.ofReal_toReal hfin.ne]
    exact hxy
  have hU : μ (⋃ k, W k) = 0 := measure_iUnion_null hnull
  have hzero : μ {ω | ∃ x y, ENNReal.ofReal t * (D (h ω)).toExtMetric (x, y) <
      (E (h ω)).toExtMetric (x, y)} = 0 := by
    rw [← nonpos_iff_eq_zero]
    calc μ {ω | ∃ x y, ENNReal.ofReal t * (D (h ω)).toExtMetric (x, y) <
          (E (h ω)).toExtMetric (x, y)}
        ≤ μ ((⋃ k, W k) ∪ {ω | ¬ ((∃ x y, ENNReal.ofReal t * (D (h ω)).toExtMetric (x, y) <
            (E (h ω)).toExtMetric (x, y)) → ω ∈ ⋃ k, W k)}) := by
          apply measure_mono
          intro ω hω
          by_cases hc : ω ∈ ⋃ k, W k
          · exact Or.inl hc
          · exact Or.inr fun himp => hc (himp hω)
      _ ≤ μ (⋃ k, W k) + μ {ω | ¬ ((∃ x y, ENNReal.ofReal t * (D (h ω)).toExtMetric (x, y) <
            (E (h ω)).toExtMetric (x, y)) → ω ∈ ⋃ k, W k)} := measure_union_le _ _
      _ = 0 := by rw [hU, zero_add]; exact ae_iff.mp hcover
  exact hpos.ne' hzero

/-- **SV-21.4 (complete).** For a strong competitor `D` and any assignment
`E` with the one-sided comparison of Corollary 13.9 under the canonical law,
the optimal constant `C = inf USet` satisfies `0 < C`, the comparison is
attained at `C` almost surely, and for every deterministic `0 < t < C` some
fixed countably coded annular configuration carries a literal buffered
witness with positive (outer) probability. Law transfer to any probability
space carrying a normalized field is `s21_ae_transfer_of_law`. -/
theorem s21_optimal_constant_and_buffered_witnesses (p : Assembly.Parameters)
    (D E : Assembly.Rule p) (hD : Assembly.Strong p D)
    (hupper : S21UpperComparisonInput (HigherDimLQGMetric.normLGFLaw p.d)
      (fun g => (D g).toExtMetric) (fun g => (E g).toExtMetric))
    (s : Distribution p.d → ℝ) (hs : ∀ g, 0 < s g) :
    let C := sInf (s21_upperConstants (HigherDimLQGMetric.normLGFLaw p.d)
      (fun g => (D g).toExtMetric) (fun g => (E g).toExtMetric))
    0 < C ∧
      (∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw p.d, ∀ x y,
        (E g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (D g).toExtMetric (x, y)) ∧
      ∀ t : ℝ, 0 < t → t < C → ∃ N nE nL : ℕ,
        0 < HigherDimLQGMetric.normLGFLaw p.d {g | BufferedWitness (D g).toExtMetric
          (E g).toExtMetric
          (cappedConstraint ((N : ℝ) • EuclideanSpace.single
            (⟨0, le_trans (by norm_num) p.dimension⟩ : Fin p.d) (1 : ℝ)) N)
          t (s g) (1 / ((nL : ℝ) + 1)) ((nL : ℝ) + 1) 1 (1 / ((nE : ℝ) + 1))} := by
  intro C
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, hplus⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  obtain ⟨hC, hcomp, hopt⟩ := s21_optimal_upper_constant_strong p D E hD.2.1
    (HigherDimLQGMetric.normLGFLaw p.d) id hplus hupper
  exact ⟨hC, hcomp, fun t ht htC =>
    s21_exists_buffered_witness p D E hD (HigherDimLQGMetric.normLGFLaw p.d) id hnorm s hs ht
      (hopt t ht htC)⟩

end PositiveQMetric

#print axioms PositiveQMetric.s21_unitSpeed_of_isometric
#print axioms PositiveQMetric.s21_annulus_clearance
#print axioms PositiveQMetric.s21_bufferedWitness_of_geodesic
#print axioms PositiveQMetric.s21_exists_center_reserve
#print axioms PositiveQMetric.s21_exists_length_reserve
#print axioms PositiveQMetric.s21_exists_buffered_witness
#print axioms PositiveQMetric.s21_optimal_constant_and_buffered_witnesses
