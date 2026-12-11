import PositiveQMetric.S10.B_16
import PositiveQMetric.S11.SmoothMetric

/-!
# SV-10.16 for arbitrary continuous finite-length arms

Blueprint SV-10.16, paragraph "Proof of a countable event": "For an arbitrary continuous
rectifiable arm, trim to buffered crossing levels first, approximate by polygons in V with
images uniformly close and weighted lengths converging from above (the chord/modulus-of-
continuity argument in 6.1), then send the boundary-patch and trimming errors to zero."
Paper Proposition 11.2: "simultaneously for all finite-length crossing arms" (text line 2127).

The metric is the actual LFPP metric of the continuous field `ψ`, as a separating extended
metric on the Euclidean carrier: `s10bFieldMetric ξ ψ hψ = S11.contExtMetric (fieldLfppMetric
ξ ψ)` (reused; its distance is the LFPP path infimum over all of space, `lfppDistOn … univ`).
Arms are curves continuous for this metric (`ExtMetric.IsCurve`) with finite metric length
(`ExtMetric.len`, the supremum of partition sums), in `V`, from `Bin` to `Bout` — the arms of
the §12 consumer `S11.B_IsArm`.

* `s10b_curve_approx`: inscribed polygons. For a fine uniform partition, the chord from `P(tᵢ)`
  to `P(tᵢ₊₁)` costs at most `e^{2ϖ}` times the LFPP distance between its endpoints (segment
  upper bound versus the exit-time lower bound of the library, with the oscillation `ϖ` of
  `ξψ` on a compact thickening), and the distances of consecutive partition points sum to at
  most the metric length. The polygon lies in `V` and within `κ` of the arm.
* `s10b_curveArms_of_pcwArms`: the crossing and attachment clauses transfer from piecewise
  `C¹` arms (coefficient `ε₁`) to all finite-length arms (any coefficient `ε > ε₁`).
* `s10b_two_arm_curves`: (11.3) for finite-length arms.
* `s10b_local_metric_event_curves`: SV-10.16 with all clauses for all finite-length arms.
-/

set_option autoImplicit false
noncomputable section
open Set Metric MeasureTheory Filter Topology
open scoped ENNReal

namespace PositiveQMetric

open HigherDimLFPP

/-- The actual LFPP metric of a continuous field, as an extended metric on `Space d`
(reused bridge `S11.contExtMetric` of the library metric `fieldLfppMetric`). -/
def s10bFieldMetric {d : ℕ} (ξ : ℝ) (ψ : Space d → ℝ) (hψ : Continuous ψ) :
    ExtMetric (Space d) :=
  S11.contExtMetric (HigherDimLQGMetric.fieldLfppMetric ξ ⟨ψ, hψ⟩)

theorem s10bFieldMetric_apply {d : ℕ} (ξ : ℝ) {ψ : Space d → ℝ} (hψ : Continuous ψ)
    (x y : Space d) :
    s10bFieldMetric ξ ψ hψ (x, y) = ENNReal.ofReal (lfppDistOn ξ ψ univ x y) := by
  rw [s10bFieldMetric, S11.contExtMetric_apply, HigherDimLQGMetric.fieldLfppMetric_apply]
  exact congrArg ENNReal.ofReal (HigherDimLQGMetric.fieldLfpp_eq_lfppDistOn hψ (x, y))

/-- Partition sums of consecutive distances are bounded by the metric length. -/
theorem s10b_sum_dist_le_len {α : Type*} (D : ExtMetric α) (P : ℝ → α) {a h : ℝ}
    (hh : 0 ≤ h) (N : ℕ) :
    ∑ i ∈ Finset.range N, D (P (a + i * h), P (a + (i + 1 : ℕ) * h)) ≤
      D.len P a (a + N * h) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : a ≤ a + n * h := le_add_of_nonneg_right (by positivity)
    have h2 : a + n * h ≤ a + (n + 1 : ℕ) * h := by push_cast; nlinarith
    calc _ ≤ D.len P a (a + n * h) + D.len P (a + n * h) (a + (n + 1 : ℕ) * h) :=
          add_le_add ih (D.le_len P h2)
      _ = D.len P a (a + (n + 1 : ℕ) * h) := D.len_add P h1 h2

/-- **Inscribed polygonal approximation of a finite-length arm.** -/
theorem s10b_curve_approx {d : ℕ} {ξ : ℝ} {ψ : Space d → ℝ} (hψ : Continuous ψ)
    {V : Set (Space d)} (hV : IsOpen V) {P : ℝ → Space d} {a b : ℝ}
    (hP : (s10bFieldMetric ξ ψ hψ).IsCurve P a b) (hPV : MapsTo P (Icc a b) V)
    (hfin : (s10bFieldMetric ξ ψ hψ).len P a b < ⊤) {κ η : ℝ} (hκ : 0 < κ) (hη : 0 < η) :
    ∃ Q : ℝ → Space d, IsPcwC1Path Q (P a) (P b) ∧ MapsTo Q (Icc 0 1) V ∧
      MapsTo Q (Icc 0 1) (thickening κ (P '' Icc a b)) ∧
      lfppLength ξ ψ Q ≤ ((s10bFieldMetric ξ ψ hψ).len P a b).toReal + η := by
  set D := s10bFieldMetric ξ ψ hψ with hDdef
  obtain ⟨hab, hPc⟩ := hP
  -- Euclidean continuity of the arm
  have hPcont : ContinuousOn P (Icc a b) :=
    (S11.continuous_contExtMetric_val _).comp_continuousOn hPc
  set K := P '' Icc a b with hKdef
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hPcont
  have hKV : K ⊆ V := by rintro _ ⟨t, ht, rfl⟩; exact hPV ht
  set V' := V ∩ thickening κ K with hV'def
  have hV' : IsOpen V' := hV.inter isOpen_thickening
  have hKV' : K ⊆ V' := fun z hz => ⟨hKV hz, self_subset_thickening hκ K hz⟩
  obtain ⟨r₀, hr₀, hr₀V⟩ := hK.exists_cthickening_subset_open hV' hKV'
  have hK' : IsCompact (cthickening r₀ K) := hK.cthickening
  have hf : Continuous fun z : Space d => ξ * ψ z := continuous_const.mul hψ
  set L := (D.len P a b).toReal with hLdef
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  -- the oscillation allowance
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), Real.exp (2 * x) < 1 + η / (L + 1) := by
    have hc : Continuous fun x : ℝ => Real.exp (2 * x) := by fun_prop
    refine (hc.tendsto 0).eventually (gt_mem_nhds ?_)
    simp only [mul_zero, Real.exp_zero]
    have : 0 < η / (L + 1) := by positivity
    linarith
  obtain ⟨ϖ₀, hϖ₀, hϖ₀b⟩ := Metric.eventually_nhds_iff.mp hev
  set ϖ := ϖ₀ / 2 with hϖdef
  have hϖ : 0 < ϖ := by positivity
  have hexpϖ : Real.exp (2 * ϖ) < 1 + η / (L + 1) :=
    hϖ₀b (by rw [Real.dist_eq, sub_zero, abs_of_pos hϖ]; linarith)
  obtain ⟨ρ, hρ, hfρ⟩ := Metric.uniformContinuousOn_iff.mp
    (hK'.uniformContinuousOn_of_continuous hf.continuousOn) ϖ hϖ
  set ρ₁ := min ρ r₀ with hρ₁def
  have hρ₁ : 0 < ρ₁ := lt_min hρ hr₀
  obtain ⟨δ, hδ, hPδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hPcont) ρ₁ hρ₁
  -- the uniform partition
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  set N : ℕ := n + 1 with hNdef
  have hNpos : (0 : ℝ) < N := by positivity
  set h := (b - a) / N with hhdef
  have hh0 : 0 ≤ h := div_nonneg (by linarith) hNpos.le
  have hhδ : h < δ := by
    rw [hhdef, div_lt_iff₀ hNpos]
    have : (b - a) / δ < N := by rw [hNdef]; push_cast; linarith
    rw [div_lt_iff₀ hδ] at this
    linarith
  have hNh : a + N * h = b := by rw [hhdef]; field_simp; ring
  set t : ℕ → ℝ := fun i => a + i * h with htdef
  have ht_mem : ∀ i ≤ N, t i ∈ Icc a b := by
    intro i hi
    refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
    calc a + i * h ≤ a + N * h := by
          have : (i : ℝ) ≤ N := by exact_mod_cast hi
          nlinarith
      _ = b := hNh
  set p : ℕ → Space d := fun i => P (t i) with hpdef
  have hpK : ∀ i ≤ N, p i ∈ K := fun i hi => ⟨t i, ht_mem i hi, rfl⟩
  have hstep : ∀ i < N, dist (p (i + 1)) (p i) < ρ₁ := by
    intro i hi
    refine hPδ _ (ht_mem (i + 1) hi) _ (ht_mem i hi.le) ?_
    rw [Real.dist_eq]
    have : t (i + 1) - t i = h := by simp only [htdef]; push_cast; ring
    rw [this, abs_of_nonneg hh0]
    exact hhδ
  -- points near a partition point lie in the compact thickening, with small oscillation
  have hnear : ∀ i < N, ∀ z, dist z (p i) ≤ dist (p (i + 1)) (p i) →
      z ∈ cthickening r₀ K ∧ |ξ * ψ z - ξ * ψ (p i)| < ϖ := by
    intro i hi z hz
    have hzr : dist z (p i) < ρ₁ := hz.trans_lt (hstep i hi)
    have hzK : z ∈ cthickening r₀ K :=
      mem_cthickening_of_dist_le z (p i) r₀ K (hpK i hi.le) (hzr.le.trans (min_le_right _ _))
    refine ⟨hzK, ?_⟩
    have := hfρ z hzK (p i) (self_subset_cthickening K (hpK i hi.le))
      (hzr.trans_le (min_le_left _ _))
    rwa [Real.dist_eq] at this
  -- per-edge comparison with the LFPP distance
  have hedge : ∀ i ∈ Finset.range N, lfppLength ξ ψ (segPath (p i) (p (i + 1))) ≤
      Real.exp (2 * ϖ) * lfppDistOn ξ ψ univ (p i) (p (i + 1)) := by
    intro i hi
    have hiN : i < N := Finset.mem_range.mp hi
    have hup : lfppLength ξ ψ (segPath (p i) (p (i + 1))) ≤
        Real.exp (ξ * ψ (p i) + ϖ) * ‖p (i + 1) - p i‖ := by
      refine lfppLength_segPath_le hψ _ _ fun u hu => Real.exp_le_exp.mpr ?_
      have hz := (hnear i hiN (segPath (p i) (p (i + 1)) u) (by
        rw [dist_eq_norm, dist_eq_norm]; exact norm_segPath_sub _ _ hu)).2
      linarith [(abs_lt.mp hz).2]
    have hlow : Real.exp (ξ * ψ (p i) - ϖ) * ‖p (i + 1) - p i‖ ≤
        lfppDistOn ξ ψ univ (p i) (p (i + 1)) :=
      exp_mul_le_lfppDistOn hψ (PcwJoined.of_convex convex_univ (mem_univ _) (mem_univ _))
        le_rfl fun z hz => by
          have hz' := (hnear i hiN z (by
            rw [dist_eq_norm (p (i + 1))]; exact mem_closedBall.mp hz)).2
          linarith [(abs_lt.mp hz').1]
    calc lfppLength ξ ψ (segPath (p i) (p (i + 1)))
        ≤ Real.exp (ξ * ψ (p i) + ϖ) * ‖p (i + 1) - p i‖ := hup
      _ = Real.exp (2 * ϖ) * (Real.exp (ξ * ψ (p i) - ϖ) * ‖p (i + 1) - p i‖) := by
          rw [← mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le
  -- the distances along the partition sum to at most the length
  have hsumD : ∑ i ∈ Finset.range N, lfppDistOn ξ ψ univ (p i) (p (i + 1)) ≤ L := by
    have hE := s10b_sum_dist_le_len D P (a := a) hh0 N
    rw [hNh] at hE
    simp only [hDdef, s10bFieldMetric_apply] at hE
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => lfppDistOn_nonneg _ _ _ _ _] at hE
    have := (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp hE
    convert this using 2
  refine ⟨polygonPath p N, ?_, ?_, ?_, ?_⟩
  · have := isPcwC1Path_polygonPath p N
    simpa only [hpdef, htdef, CharP.cast_eq_zero, zero_mul, add_zero, hNh] using this
  · have hmap : MapsTo (polygonPath p N) (Icc 0 1) V' := by
      refine mapsTo_polygonPath p N (hKV' (hpK 0 (Nat.zero_le _))) fun i hi u hu => ?_
      exact hr₀V (hnear i hi _ (by
        rw [dist_eq_norm, dist_eq_norm]; exact norm_segPath_sub _ _ hu)).1
    exact fun u hu => (hmap hu).1
  · have hmap : MapsTo (polygonPath p N) (Icc 0 1) V' := by
      refine mapsTo_polygonPath p N (hKV' (hpK 0 (Nat.zero_le _))) fun i hi u hu => ?_
      exact hr₀V (hnear i hi _ (by
        rw [dist_eq_norm, dist_eq_norm]; exact norm_segPath_sub _ _ hu)).1
    exact fun u hu => (hmap hu).2
  · rw [lfppLength_polygonPath hψ]
    calc ∑ i ∈ Finset.range N, lfppLength ξ ψ (segPath (p i) (p (i + 1)))
        ≤ ∑ i ∈ Finset.range N, Real.exp (2 * ϖ) * lfppDistOn ξ ψ univ (p i) (p (i + 1)) :=
          Finset.sum_le_sum hedge
      _ = Real.exp (2 * ϖ) * ∑ i ∈ Finset.range N, lfppDistOn ξ ψ univ (p i) (p (i + 1)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp (2 * ϖ) * L := mul_le_mul_of_nonneg_left hsumD (Real.exp_pos _).le
      _ ≤ (1 + η / (L + 1)) * L := mul_le_mul_of_nonneg_right hexpϖ.le hL0
      _ ≤ L + η := by
          have h1 : η / (L + 1) * L ≤ η := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith
          nlinarith

/-- A crossing arm for the actual LFPP metric `D`: a `D`-continuous curve of finite `D`-length
in `V`, from `Bin` to `Bout` (the arms of `S11.B_IsArm`, in one orientation). -/
def S10BIsCurveArm {d : ℕ} (D : ExtMetric (Space d)) (V Bin Bout : Set (Space d))
    (P : ℝ → Space d) (a b : ℝ) : Prop :=
  D.IsCurve P a b ∧ D.len P a b < ⊤ ∧ MapsTo P (Icc a b) V ∧ P a ∈ Bin ∧ P b ∈ Bout

/-- **Transfer to arbitrary finite-length arms.** The crossing and attachment clauses for
piecewise `C¹` arms (attachment coefficient `ε₁`) give the same clauses for every
finite-length arm of the actual LFPP metric, at any coefficient `ε > ε₁`. -/
theorem s10b_curveArms_of_pcwArms {d : ℕ} {ξ : ℝ} {ψ : Space d → ℝ} (hψ : Continuous ψ)
    {V Bin Bout : Set (Space d)} (hV : IsOpen V) (hdisj : Disjoint Bin Bout)
    {S' : Finset (Space d)} {ab ε₁ ε : ℝ} (hε₁ : 0 ≤ ε₁) (hε : ε₁ < ε)
    (hcross : ∀ P, S10BIsArm V Bin Bout P → ENNReal.ofReal ab ≤ weightedLength ξ ψ P)
    (hatt : ∀ P, S10BIsArm V Bin Bout P → ∃ v ∈ S', ∃ s ∈ Icc (0 : ℝ) 1,
      weightedDistanceIn ξ ψ V (P s) v ≤ ENNReal.ofReal ε₁ * weightedLength ξ ψ P) :
    (∀ P a b, S10BIsCurveArm (s10bFieldMetric ξ ψ hψ) V Bin Bout P a b →
      ENNReal.ofReal ab ≤ (s10bFieldMetric ξ ψ hψ).len P a b) ∧
    (∀ P a b, S10BIsCurveArm (s10bFieldMetric ξ ψ hψ) V Bin Bout P a b →
      ∃ v ∈ S', ∃ s ∈ Icc a b, weightedDistanceIn ξ ψ V (P s) v ≤
        ENNReal.ofReal ε * (s10bFieldMetric ξ ψ hψ).len P a b) := by
  set D := s10bFieldMetric ξ ψ hψ with hDdef
  -- a piecewise `C¹` approximant with the same endpoints is an arm
  have harmQ : ∀ (P : ℝ → Space d) (a b : ℝ) (Q : ℝ → Space d), P a ∈ Bin → P b ∈ Bout →
      IsPcwC1Path Q (P a) (P b) → MapsTo Q (Icc 0 1) V → S10BIsArm V Bin Bout Q := by
    intro P a b Q hPa hPb hQ hQV
    refine ⟨by rw [hQ.source, hQ.target]; exact hQ, hQV, ?_, ?_⟩
    · rw [hQ.source]; exact hPa
    · rw [hQ.target]; exact hPb
  constructor
  · rintro P a b ⟨hP, hfin, hPV, hPa, hPb⟩
    rw [← ENNReal.ofReal_toReal hfin.ne]
    by_cases hab : ab ≤ 0
    · rw [ENNReal.ofReal_of_nonpos hab]; exact bot_le
    apply ENNReal.ofReal_le_ofReal
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨Q, hQ, hQV, -, hQlen⟩ := s10b_curve_approx hψ hV hP hPV hfin one_pos hη
    have h := hcross Q (harmQ P a b Q hPa hPb hQ hQV)
    rw [s10b_weightedLength_eq hψ hQ, ENNReal.ofReal_le_ofReal_iff (lfppLength_nonneg _ _ _)] at h
    linarith
  · rintro P a b ⟨hP, hfin, hPV, hPa, hPb⟩
    have hPcont : ContinuousOn P (Icc a b) :=
      (S11.continuous_contExtMetric_val _).comp_continuousOn hP.2
    set L := (D.len P a b).toReal with hLdef
    have hLeq : D.len P a b = ENNReal.ofReal L := (ENNReal.ofReal_toReal hfin.ne).symm
    have hL : 0 < L := by
      have hne : P a ≠ P b := hdisj.ne_of_mem hPa hPb
      have h1 : D (P a, P b) ≠ 0 := fun h => hne ((D.eq_zero_iff _ _).mp h)
      have h2 : 0 < D.len P a b := (pos_iff_ne_zero.mpr h1).trans_le (D.le_len P hP.1)
      exact ENNReal.toReal_pos h2.ne' hfin.ne
    have hK : IsCompact (P '' Icc a b) := isCompact_Icc.image_of_continuousOn hPcont
    have hKV : P '' Icc a b ⊆ V := by rintro _ ⟨t, ht, rfl⟩; exact hPV ht
    obtain ⟨r, W, hr, hW0, -, -, hloc⟩ := s10b_local_segment_bound (ξ := ξ) hψ hV hK hKV
    set g := (ε - ε₁) * L with hgdef
    have hg : 0 < g := mul_pos (by linarith) hL
    set κ := min r (g / (2 * (W + 1))) with hκdef
    have hκ : 0 < κ := lt_min hr (by positivity)
    set η := g / (2 * (ε₁ + 1)) with hηdef
    have hη : 0 < η := by positivity
    obtain ⟨Q, hQ, hQV, hQκ, hQlen⟩ := s10b_curve_approx hψ hV hP hPV hfin hκ hη
    obtain ⟨v, hv, s, hs, hd⟩ := hatt Q (harmQ P a b Q hPa hPb hQ hQV)
    rw [s10b_weightedLength_eq hψ hQ] at hd
    obtain ⟨z, ⟨s'', hs'', rfl⟩, hz⟩ := mem_thickening_iff.mp (hQκ hs)
    refine ⟨v, hv, s'', hs'', ?_⟩
    have h1 := (hloc (P s'') ⟨s'', hs'', rfl⟩ (Q s) (hz.le.trans (min_le_left _ _))).1
    have hnorm : ‖Q s - P s''‖ ≤ κ := by rw [← dist_eq_norm]; exact hz.le
    have hreal : W * ‖Q s - P s''‖ + ε₁ * lfppLength ξ ψ Q ≤ ε * L := by
      have hκg : κ ≤ g / (2 * (W + 1)) := min_le_right _ _
      have h2 : W * ‖Q s - P s''‖ ≤ g / 2 := by
        calc W * ‖Q s - P s''‖ ≤ (W + 1) * κ := by
              have := norm_nonneg (Q s - P s'')
              nlinarith
          _ ≤ (W + 1) * (g / (2 * (W + 1))) := mul_le_mul_of_nonneg_left hκg (by linarith)
          _ = g / 2 := by field_simp
      have h3 : ε₁ * η ≤ g / 2 := by
        calc ε₁ * η ≤ (ε₁ + 1) * η := by nlinarith
          _ = g / 2 := by rw [hηdef]; field_simp
      have h4 : ε₁ * lfppLength ξ ψ Q ≤ ε₁ * (L + η) := mul_le_mul_of_nonneg_left hQlen hε₁
      nlinarith
    calc weightedDistanceIn ξ ψ V (P s'') v
        ≤ weightedDistanceIn ξ ψ V (P s'') (Q s) + weightedDistanceIn ξ ψ V (Q s) v :=
          HigherDimLQGMetric.fieldDistIn_triangle hψ _ _ _
      _ ≤ ENNReal.ofReal (W * ‖Q s - P s''‖) +
            ENNReal.ofReal ε₁ * ENNReal.ofReal (lfppLength ξ ψ Q) := add_le_add h1 hd
      _ = ENNReal.ofReal (W * ‖Q s - P s''‖ + ε₁ * lfppLength ξ ψ Q) := by
          rw [← ENNReal.ofReal_mul hε₁, ← ENNReal.ofReal_add (by positivity)
            (mul_nonneg hε₁ (lfppLength_nonneg _ _ _))]
      _ ≤ ENNReal.ofReal (ε * L) := ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal ε * D.len P a b := by rw [hLeq, ENNReal.ofReal_mul (by linarith)]

/-- The arithmetic of (11.3) for two attached points with finite arm lengths `ℓ₁, ℓ₂ ≥ ab`. -/
theorem s10b_two_arm_core {d : ℕ} {ξ : ℝ} {ψ : Space d → ℝ} (hψ : Continuous ψ)
    {V : Set (Space d)} {x₁ x₂ v₁ v₂ : Space d} {ℓ₁ ℓ₂ : ℝ≥0∞} (hℓ₁ : ℓ₁ ≠ ⊤) (hℓ₂ : ℓ₂ ≠ ⊤)
    {Tb ab ε : ℝ} (hab : 0 < ab) (hTb : 0 ≤ Tb) (hε : 0 ≤ ε)
    (hpair : weightedDistanceIn ξ ψ V v₁ v₂ ≤ ENNReal.ofReal Tb)
    (hc₁ : ENNReal.ofReal ab ≤ ℓ₁) (hc₂ : ENNReal.ofReal ab ≤ ℓ₂)
    (hd₁ : weightedDistanceIn ξ ψ V x₁ v₁ ≤ ENNReal.ofReal ε * ℓ₁)
    (hd₂ : weightedDistanceIn ξ ψ V x₂ v₂ ≤ ENNReal.ofReal ε * ℓ₂) :
    weightedDistanceIn ξ ψ V x₁ x₂ ≤ ENNReal.ofReal (ε + Tb / (2 * ab)) * (ℓ₁ + ℓ₂) := by
  set L₁ := ℓ₁.toReal
  set L₂ := ℓ₂.toReal
  have e₁ : ℓ₁ = ENNReal.ofReal L₁ := (ENNReal.ofReal_toReal hℓ₁).symm
  have e₂ : ℓ₂ = ENNReal.ofReal L₂ := (ENNReal.ofReal_toReal hℓ₂).symm
  have hL₁ : 0 ≤ L₁ := ENNReal.toReal_nonneg
  have hL₂ : 0 ≤ L₂ := ENNReal.toReal_nonneg
  rw [e₁, ENNReal.ofReal_le_ofReal_iff hL₁] at hc₁
  rw [e₂, ENNReal.ofReal_le_ofReal_iff hL₂] at hc₂
  rw [e₁] at hd₁
  rw [e₂, s10b_weightedDistanceIn_comm hψ] at hd₂
  rw [e₁, e₂]
  have hreal : ε * L₁ + Tb + ε * L₂ ≤ (ε + Tb / (2 * ab)) * (L₁ + L₂) := by
    have hq : 0 ≤ Tb / (2 * ab) := by positivity
    have h2 : Tb / (2 * ab) * (2 * ab) = Tb := by field_simp
    have : Tb ≤ Tb / (2 * ab) * (L₁ + L₂) := by
      calc Tb = Tb / (2 * ab) * (2 * ab) := h2.symm
        _ ≤ Tb / (2 * ab) * (L₁ + L₂) := mul_le_mul_of_nonneg_left (by linarith) hq
    nlinarith
  calc weightedDistanceIn ξ ψ V x₁ x₂
      ≤ weightedDistanceIn ξ ψ V x₁ v₁ + weightedDistanceIn ξ ψ V v₁ x₂ :=
        HigherDimLQGMetric.fieldDistIn_triangle hψ _ _ _
    _ ≤ weightedDistanceIn ξ ψ V x₁ v₁ +
          (weightedDistanceIn ξ ψ V v₁ v₂ + weightedDistanceIn ξ ψ V v₂ x₂) :=
        add_le_add le_rfl (HigherDimLQGMetric.fieldDistIn_triangle hψ _ _ _)
    _ ≤ ENNReal.ofReal ε * ENNReal.ofReal L₁ +
          (ENNReal.ofReal Tb + ENNReal.ofReal ε * ENNReal.ofReal L₂) :=
        add_le_add hd₁ (add_le_add hpair hd₂)
    _ = ENNReal.ofReal (ε * L₁ + Tb + ε * L₂) := by
        rw [← ENNReal.ofReal_mul hε, ← ENNReal.ofReal_mul hε,
          ← ENNReal.ofReal_add hTb (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), add_assoc]
    _ ≤ ENNReal.ofReal ((ε + Tb / (2 * ab)) * (L₁ + L₂)) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (ε + Tb / (2 * ab)) * (ENNReal.ofReal L₁ + ENNReal.ofReal L₂) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hL₁ hL₂]

/-- **SV-10.16 for all finite-length arms** (Proposition 11.2), conditional on SV-10.14.
Same events as `s10b_local_metric_event` (measurable from the density on `V`, probability at
least `1-p_*`); on them one finite connected core with eligible vertices in the deterministic
menu serves every finite-length crossing arm of the actual LFPP metric. -/
theorem s10b_local_metric_event_curves {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℝ} (φ : ℝ → Ω → Space d → ℝ)
    (hc : ∀ t ω, Continuous (φ t ω)) (hm : ∀ t z, Measurable fun ω => φ t ω z)
    {V Bin Bout : Set (Space d)} (hV : IsOpen V) (hdisj : Disjoint Bin Bout)
    (b : ℝ → ℝ) (hb : ∀ t, 0 ≤ t → 0 < b t) (hcap : S10BCappedMenuInput μ ξ φ V Bin Bout b)
    {ε pStar : ℝ} (hε : 0 < ε) (hp0 : 0 < pStar) (hp1 : pStar < 1) :
    ∃ (S : Finset (Space d)) (C Tc a t₀ : ℝ), (↑S : Set (Space d)) ⊆ V ∧ 0 ≤ C ∧ 0 < Tc ∧
      0 < a ∧ ∀ t : ℝ, t₀ ≤ t → ∃ E : Set Ω,
        MeasurableSet[s10bDensitySigma (φ t) V] E ∧ MeasurableSet E ∧
        ENNReal.ofReal (1 - pStar) ≤ μ E ∧
        ∀ ω ∈ E, ∃ G : S10BFieldCore ξ (φ t ω) V,
          (∀ v ∈ G.eligible, G.vertex v ∈ S) ∧
          G.mass ≤ ENNReal.ofReal (Tc * b t) ∧
          (∀ P a' b', S10BIsCurveArm (s10bFieldMetric ξ (φ t ω) (hc t ω)) V Bin Bout P a' b' →
            ENNReal.ofReal (a * b t) ≤ (s10bFieldMetric ξ (φ t ω) (hc t ω)).len P a' b') ∧
          (∀ P a' b', S10BIsCurveArm (s10bFieldMetric ξ (φ t ω) (hc t ω)) V Bin Bout P a' b' →
            ∃ v ∈ G.eligible, ∃ s ∈ Icc a' b',
              weightedDistanceIn ξ (φ t ω) V (P s) (G.vertex v) ≤
                ENNReal.ofReal ε * (s10bFieldMetric ξ (φ t ω) (hc t ω)).len P a' b') ∧
          ∀ P₁ a₁ b₁ P₂ a₂ b₂,
            S10BIsCurveArm (s10bFieldMetric ξ (φ t ω) (hc t ω)) V Bin Bout P₁ a₁ b₁ →
            S10BIsCurveArm (s10bFieldMetric ξ (φ t ω) (hc t ω)) V Bin Bout P₂ a₂ b₂ →
            ∃ s₁ ∈ Icc a₁ b₁, ∃ s₂ ∈ Icc a₂ b₂,
              weightedDistanceIn ξ (φ t ω) V (P₁ s₁) (P₂ s₂) ≤
                ENNReal.ofReal C * ((s10bFieldMetric ξ (φ t ω) (hc t ω)).len P₁ a₁ b₁ +
                  (s10bFieldMetric ξ (φ t ω) (hc t ω)).len P₂ a₂ b₂) := by
  classical
  obtain ⟨S, C₀, Tc, a, t₀, hSV, _hC₀, hTc, ha, hev⟩ :=
    s10b_local_metric_event φ hc hm hV hdisj b hb hcap (ε := ε / 2) (by positivity) hp0 hp1
  refine ⟨S, ε + Tc / (2 * a), Tc, a, max t₀ 0, hSV, by positivity, hTc, ha, fun t ht => ?_⟩
  obtain ⟨E, hEd, hEm, hEμ, hE⟩ := hev t ((le_max_left _ _).trans ht)
  refine ⟨E, hEd, hEm, hEμ, fun ω hω => ?_⟩
  obtain ⟨G, hGS, hmass, hcrossP, hattP, -⟩ := hE ω hω
  set D := s10bFieldMetric ξ (φ t ω) (hc t ω) with hDdef
  have hbt := hb t ((le_max_right _ _).trans ht)
  obtain ⟨hcrossC, hattC⟩ := s10b_curveArms_of_pcwArms (hc t ω) hV hdisj
    (S' := G.eligible.image G.vertex) (ab := a * b t) (ε₁ := ε / 2) (ε := ε) (by positivity)
    (by linarith) hcrossP (fun P hP => by
      obtain ⟨v, hv, s, hs, hd⟩ := hattP P hP
      exact ⟨G.vertex v, Finset.mem_image_of_mem _ hv, s, hs, hd⟩)
  have hattC' : ∀ P a' b', S10BIsCurveArm D V Bin Bout P a' b' →
      ∃ v ∈ G.eligible, ∃ s ∈ Icc a' b', weightedDistanceIn ξ (φ t ω) V (P s) (G.vertex v) ≤
        ENNReal.ofReal ε * D.len P a' b' := by
    intro P a' b' hP
    obtain ⟨x, hx, s, hs, hd⟩ := hattC P a' b' hP
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨v, hv, s, hs, hd⟩
  refine ⟨G, hGS, hmass, hcrossC, hattC', ?_⟩
  intro P₁ a₁ b₁ P₂ a₂ b₂ h₁ h₂
  obtain ⟨v₁, -, s₁, hs₁, hd₁⟩ := hattC' P₁ a₁ b₁ h₁
  obtain ⟨v₂, -, s₂, hs₂, hd₂⟩ := hattC' P₂ a₂ b₂ h₂
  refine ⟨s₁, hs₁, s₂, hs₂, ?_⟩
  have hpair : weightedDistanceIn ξ (φ t ω) V (G.vertex v₁) (G.vertex v₂) ≤
      ENNReal.ofReal (Tc * b t) := (s10b_core_vertex_dist_le_mass (hc t ω) G v₁ v₂).trans hmass
  have h := s10b_two_arm_core (hc t ω) h₁.2.1.ne h₂.2.1.ne (ab := a * b t) (by positivity)
    (by positivity) hε.le hpair (hcrossC _ _ _ h₁) (hcrossC _ _ _ h₂) hd₁ hd₂
  refine h.trans_eq ?_
  congr 2
  field_simp

/-- Reversing an arm exchanges its two boundary components and keeps its length. -/
theorem s10b_curveArm_reverse {d : ℕ} {D : ExtMetric (Space d)} {V B₁ B₂ : Set (Space d)}
    {P : ℝ → Space d} {a b : ℝ} (hP : S10BIsCurveArm D V B₁ B₂ P a b) :
    S10BIsCurveArm D V B₂ B₁ (fun t => P (a + b - t)) a b ∧
      D.len (fun t => P (a + b - t)) a b = D.len P a b := by
  obtain ⟨⟨hab, hc⟩, hfin, hPV, h1, h2⟩ := hP
  have hmaps : MapsTo (fun t : ℝ => a + b - t) (Icc a b) (Icc a b) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hlen := D.len_reverse P hab
  refine ⟨⟨⟨hab, hc.comp (by fun_prop) hmaps⟩, by rw [hlen]; exact hfin,
    fun t ht => hPV (hmaps ht), by simp only [add_sub_cancel_left]; exact h2,
    by simp only [add_sub_cancel_right]; exact h1⟩, hlen⟩

/-- **SV-10.16 for all finite-length arms, in either orientation.** On the events of
`s10b_local_metric_event_curves`, the crossing, attachment and (11.3) clauses hold for every
finite-length arm joining the two boundary components in either direction. -/
theorem s10b_local_metric_event_curves_either {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℝ} (φ : ℝ → Ω → Space d → ℝ)
    (hc : ∀ t ω, Continuous (φ t ω)) (hm : ∀ t z, Measurable fun ω => φ t ω z)
    {V Bin Bout : Set (Space d)} (hV : IsOpen V) (hdisj : Disjoint Bin Bout)
    (b : ℝ → ℝ) (hb : ∀ t, 0 ≤ t → 0 < b t) (hcap : S10BCappedMenuInput μ ξ φ V Bin Bout b)
    {ε pStar : ℝ} (hε : 0 < ε) (hp0 : 0 < pStar) (hp1 : pStar < 1) :
    ∃ (S : Finset (Space d)) (C Tc a t₀ : ℝ), (↑S : Set (Space d)) ⊆ V ∧ 0 ≤ C ∧ 0 < Tc ∧
      0 < a ∧ ∀ t : ℝ, t₀ ≤ t → ∃ E : Set Ω,
        MeasurableSet[s10bDensitySigma (φ t) V] E ∧ MeasurableSet E ∧
        ENNReal.ofReal (1 - pStar) ≤ μ E ∧
        ∀ ω ∈ E, ∃ G : S10BFieldCore ξ (φ t ω) V,
          (∀ v ∈ G.eligible, G.vertex v ∈ S) ∧
          G.mass ≤ ENNReal.ofReal (Tc * b t) ∧
          (∀ P a' b', (S10BIsCurveArm (s10bFieldMetric ξ (φ t ω) (hc t ω)) V Bin Bout P a' b' ∨
              S10BIsCurveArm (s10bFieldMetric ξ (φ t ω) (hc t ω)) V Bout Bin P a' b') →
            ENNReal.ofReal (a * b t) ≤ (s10bFieldMetric ξ (φ t ω) (hc t ω)).len P a' b' ∧
            ∃ v ∈ G.eligible, ∃ s ∈ Icc a' b',
              weightedDistanceIn ξ (φ t ω) V (P s) (G.vertex v) ≤
                ENNReal.ofReal ε * (s10bFieldMetric ξ (φ t ω) (hc t ω)).len P a' b') ∧
          ∀ P₁ a₁ b₁ P₂ a₂ b₂,
            (S10BIsCurveArm (s10bFieldMetric ξ (φ t ω) (hc t ω)) V Bin Bout P₁ a₁ b₁ ∨
              S10BIsCurveArm (s10bFieldMetric ξ (φ t ω) (hc t ω)) V Bout Bin P₁ a₁ b₁) →
            (S10BIsCurveArm (s10bFieldMetric ξ (φ t ω) (hc t ω)) V Bin Bout P₂ a₂ b₂ ∨
              S10BIsCurveArm (s10bFieldMetric ξ (φ t ω) (hc t ω)) V Bout Bin P₂ a₂ b₂) →
            ∃ s₁ ∈ Icc a₁ b₁, ∃ s₂ ∈ Icc a₂ b₂,
              weightedDistanceIn ξ (φ t ω) V (P₁ s₁) (P₂ s₂) ≤
                ENNReal.ofReal C * ((s10bFieldMetric ξ (φ t ω) (hc t ω)).len P₁ a₁ b₁ +
                  (s10bFieldMetric ξ (φ t ω) (hc t ω)).len P₂ a₂ b₂) := by
  classical
  obtain ⟨S, C₀, Tc, a, t₀, hSV, _hC₀, hTc, ha, hev⟩ :=
    s10b_local_metric_event_curves φ hc hm hV hdisj b hb hcap hε hp0 hp1
  refine ⟨S, ε + Tc / (2 * a), Tc, a, max t₀ 0, hSV, by positivity, hTc, ha, fun t ht => ?_⟩
  obtain ⟨E, hEd, hEm, hEμ, hE⟩ := hev t ((le_max_left _ _).trans ht)
  refine ⟨E, hEd, hEm, hEμ, fun ω hω => ?_⟩
  obtain ⟨G, hGS, hmass, hcrossC, hattC, -⟩ := hE ω hω
  set D := s10bFieldMetric ξ (φ t ω) (hc t ω) with hDdef
  have hbt := hb t ((le_max_right _ _).trans ht)
  -- both clauses in either orientation
  have hboth : ∀ P a' b', (S10BIsCurveArm D V Bin Bout P a' b' ∨
      S10BIsCurveArm D V Bout Bin P a' b') →
      ENNReal.ofReal (a * b t) ≤ D.len P a' b' ∧
      ∃ v ∈ G.eligible, ∃ s ∈ Icc a' b',
        weightedDistanceIn ξ (φ t ω) V (P s) (G.vertex v) ≤ ENNReal.ofReal ε * D.len P a' b' := by
    rintro P a' b' (hP | hP)
    · exact ⟨hcrossC P a' b' hP, hattC P a' b' hP⟩
    · obtain ⟨hR, hlen⟩ := s10b_curveArm_reverse hP
      refine ⟨hlen ▸ hcrossC _ a' b' hR, ?_⟩
      obtain ⟨v, hv, s, hs, hd⟩ := hattC _ a' b' hR
      refine ⟨v, hv, a' + b' - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
      rw [← hlen]
      exact hd
  refine ⟨G, hGS, hmass, hboth, ?_⟩
  intro P₁ a₁ b₁ P₂ a₂ b₂ h₁ h₂
  obtain ⟨hc₁, v₁, -, s₁, hs₁, hd₁⟩ := hboth P₁ a₁ b₁ h₁
  obtain ⟨hc₂, v₂, -, s₂, hs₂, hd₂⟩ := hboth P₂ a₂ b₂ h₂
  have hfin : ∀ P a' b', (S10BIsCurveArm D V Bin Bout P a' b' ∨
      S10BIsCurveArm D V Bout Bin P a' b') → D.len P a' b' ≠ ⊤ := by
    rintro P a' b' (hP | hP) <;> exact hP.2.1.ne
  refine ⟨s₁, hs₁, s₂, hs₂, ?_⟩
  have hpair : weightedDistanceIn ξ (φ t ω) V (G.vertex v₁) (G.vertex v₂) ≤
      ENNReal.ofReal (Tc * b t) := (s10b_core_vertex_dist_le_mass (hc t ω) G v₁ v₂).trans hmass
  have h := s10b_two_arm_core (hc t ω) (hfin _ _ _ h₁) (hfin _ _ _ h₂) (ab := a * b t)
    (by positivity) (by positivity) hε.le hpair hc₁ hc₂ hd₁ hd₂
  refine h.trans_eq ?_
  congr 2
  field_simp

end PositiveQMetric

#print axioms PositiveQMetric.s10b_curve_approx
#print axioms PositiveQMetric.s10b_local_metric_event_curves
#print axioms PositiveQMetric.s10b_local_metric_event_curves_either
