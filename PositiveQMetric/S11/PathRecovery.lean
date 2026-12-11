import PositiveQMetric.S11.LinkRecovery

/-!
# SV-11.19: full path recovery, Lemma 12.8

Lemma 12.8, paper §12.3 p. 44, text lines 2353–2373. Every finite `D`-path `P` on a compact
parameter interval is the Euclidean uniform limit of prelimit paths `P_n` with
`Len D_n P_n → Len D P`; rational endpoint values are kept exactly and the recoveries stay inside
any prescribed open neighborhood of the image.

Proof: constant paths are recovered by themselves. Otherwise SV-11.18 is applied at accuracies
`a_j = min(c, 1/(j+1))` (`c` a clearance of the compact image inside `O`) and excesses
`η_j = 1/(j+1)`; the thresholds are made strictly increasing and the `j(n)`-th construction is
used with `j(n) = max{j : N_j ≤ n} → ∞`. The varying-metric partition lower bound of SV-11.12
(`length_le_liminf_of_epigraph`) gives the reverse inequality. The finitely many initial indices
are filled by any finite-length prelimit curve in `O` with the same endpoints, built from short
near-minimizing links along a fine partition (`exists_finite_curve_in_open`; this uses only that
each prelimit metric is a length metric inducing the Euclidean topology). An arbitrary compact
parameter interval is reduced to `[0,1]` affinely.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S11

/-- Affine reparametrization from `[0,1]` onto `[a,b]` preserves curves and lengths. -/
theorem isCurve_len_affine_from_unit {α : Type*} (E : ExtMetric α) {Q : ℝ → α}
    (hQ : E.IsCurve Q 0 1) {a b : ℝ} (hab : a < b) :
    E.IsCurve (fun t => Q ((t - a) / (b - a))) a b ∧
      E.len (fun t => Q ((t - a) / (b - a))) a b = E.len Q 0 1 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let φ : ℝ → ℝ := fun t => (t - a) / (b - a)
  have hφc : Continuous φ := (continuous_id.sub continuous_const).div_const _
  have hφm : MonotoneOn φ (Icc a b) := fun s _ t _ hst =>
    div_le_div_of_nonneg_right (by linarith) hba.le
  have hmaps : MapsTo φ (Icc a b) (Icc 0 1) := fun t ht =>
    ⟨div_nonneg (by linarith [ht.1]) hba.le, (div_le_one hba).mpr (by linarith [ht.2])⟩
  refine ⟨⟨hab.le, hQ.2.comp hφc.continuousOn hmaps⟩, ?_⟩
  have h := curveLength_comp_of_continuousOn_monotoneOn (E.pt ∘ Q) hab.le hφc.continuousOn hφm
  have h0 : φ a = 0 := by simp [φ]
  have h1 : φ b = 1 := by simp [φ, div_self hba.ne']
  rw [h0, h1] at h
  exact h

/-- Affine reparametrization from `[a,b]` onto `[0,1]` preserves curves and lengths. -/
theorem isCurve_len_affine_to_unit {α : Type*} (E : ExtMetric α) {P : ℝ → α} {a b : ℝ}
    (hP : E.IsCurve P a b) (hab : a < b) :
    E.IsCurve (fun s => P (a + s * (b - a))) 0 1 ∧
      E.len (fun s => P (a + s * (b - a))) 0 1 = E.len P a b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let φ : ℝ → ℝ := fun s => a + s * (b - a)
  have hφc : Continuous φ := continuous_const.add (continuous_id.mul continuous_const)
  have hφm : MonotoneOn φ (Icc 0 1) := fun s _ t _ hst => by
    simp only [φ]; nlinarith
  have hmaps : MapsTo φ (Icc 0 1) (Icc a b) := fun s hs =>
    ⟨by simp only [φ]; nlinarith [hs.1], by simp only [φ]; nlinarith [hs.2]⟩
  refine ⟨⟨zero_le_one, hP.2.comp hφc.continuousOn hmaps⟩, ?_⟩
  have h := curveLength_comp_of_continuousOn_monotoneOn (E.pt ∘ P) zero_le_one
    hφc.continuousOn hφm
  have h0 : φ 0 = a := by simp [φ]
  have h1 : φ 1 = b := by simp [φ]
  rw [h0, h1] at h
  exact h

open LQGMetric.GM.Tight in
/-- A length metric inducing the Euclidean topology joins the endpoints of any Euclidean curve
inside an open set by a finite-length curve inside that open set. -/
theorem exists_finite_curve_in_open {X : Type*} [MetricSpace X] (E : ExtMetric X)
    (hE : E.IsLength) (hval : Continuous E.val) (hpt : Continuous E.pt)
    {P : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hP : ContinuousOn P (Icc a b))
    {O : Set X} (hO : IsOpen O) (hPO : MapsTo P (Icc a b) O) :
    ∃ Q : ℝ → X, E.IsCurve Q a b ∧ E.len Q a b < ∞ ∧ MapsTo Q (Icc a b) O ∧
      Q a = P a ∧ Q b = P b := by
  classical
  rcases hab.eq_or_lt with rfl | hlt
  · refine ⟨fun _ => P a, ⟨le_rfl, continuousOn_const⟩, by simp [ExtMetric.len_self], ?_,
      rfl, rfl⟩
    intro t ht
    exact hPO (show a ∈ Icc a a from ⟨le_rfl, le_rfl⟩)
  have hba : 0 < b - a := sub_pos.mpr hlt
  let f : ℝ → E.Space := fun s => E.pt (P s)
  have hf : ContinuousOn f (Icc a b) := hpt.comp_continuousOn hP
  have hK : IsCompact (f '' Icc a b) := isCompact_Icc.image_of_continuousOn hf
  have hU : IsOpen (E.val ⁻¹' O) := hO.preimage hval
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_emetric (c := fun _ : Unit => E.val ⁻¹' O)
    hK (fun _ => hU) (fun z hz => by
      obtain ⟨s, hs, rfl⟩ := hz
      exact mem_iUnion.mpr ⟨(), hPO hs⟩)
  have hball' : ∀ s ∈ Icc a b, eball (f s) δ ⊆ E.val ⁻¹' O := fun s hs => by
    obtain ⟨_, h⟩ := hball (f s) (mem_image_of_mem f hs)
    exact h
  have huc := (EMetric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf)) (δ / 2)
    (ENNReal.half_pos hδ.ne')
  obtain ⟨τ, hτ, hτf⟩ := huc
  -- A fine uniform partition.
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ENNReal.ofReal ((b - a) / (m + 1)) < τ := by
    obtain ⟨r, hr0, hrτ⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < τ := by
      rcases eq_or_ne τ ∞ with h | h
      · exact ⟨1, one_pos, h ▸ ENNReal.ofReal_lt_top⟩
      · refine ⟨τ.toReal / 2, by have := ENNReal.toReal_pos hτ.ne' h; positivity, ?_⟩
        rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) h]
        have := ENNReal.toReal_pos hτ.ne' h
        linarith
    obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / r)
    refine ⟨m, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hrτ⟩
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hr0] at hm
    nlinarith
  set k : ℕ := m + 1 with hk
  have hkR : (0 : ℝ) < k := by positivity
  let u : ℕ → ℝ := fun i => a + ((min i k : ℕ) : ℝ) * ((b - a) / k)
  have hu_mem (i : ℕ) : u i ∈ Icc a b := by
    have hmin : ((min i k : ℕ) : ℝ) ≤ k := by exact_mod_cast min_le_right i k
    refine ⟨by simp only [u]; exact le_add_of_nonneg_right (by positivity), ?_⟩
    simp only [u]
    have : ((min i k : ℕ) : ℝ) * ((b - a) / k) ≤ k * ((b - a) / k) :=
      mul_le_mul_of_nonneg_right hmin (by positivity)
    rw [mul_div_cancel₀ _ hkR.ne'] at this
    linarith
  have hu_step (i : ℕ) (hi : i < k) : edist (u i) (u (i + 1)) < τ := by
    have h1 : min i k = i := Nat.min_eq_left hi.le
    have h2 : min (i + 1) k = i + 1 := Nat.min_eq_left hi
    rw [edist_dist, Real.dist_eq]
    simp only [u, h1, h2]
    push_cast
    have : |a + (i : ℝ) * ((b - a) / k) - (a + ((i : ℝ) + 1) * ((b - a) / k))| =
        (b - a) / k := by
      rw [show a + (i : ℝ) * ((b - a) / k) - (a + ((i : ℝ) + 1) * ((b - a) / k)) =
        -((b - a) / k) by ring, abs_neg, abs_of_pos (by positivity)]
    rw [this]
    simpa only [hk, Nat.cast_add, Nat.cast_one] using hm
  have hu_step' (i : ℕ) : edist (u i) (u (i + 1)) < τ := by
    by_cases hi : i < k
    · exact hu_step i hi
    · have h1 : min i k = k := Nat.min_eq_right (not_lt.mp hi)
      have h2 : min (i + 1) k = k := Nat.min_eq_right (Nat.le_succ_of_le (not_lt.mp hi))
      have : u i = u (i + 1) := by simp only [u, h1, h2]
      rw [this, edist_self]; exact hτ
  have hlink (i : ℕ) : ∃ γ : Path (E.pt (P (u i))) (E.pt (P (u (i + 1)))),
      pathLength γ < δ / 2 := by
    have hlt := hτf (hu_mem i) (hu_mem (i + 1)) (hu_step' i)
    have hint : internalEDist univ (E.pt (P (u i))) (E.pt (P (u (i + 1)))) < δ / 2 := by
      rw [hE]; exact hlt
    obtain ⟨γ', hγ'⟩ := iInf_lt_iff.mp hint
    exact ⟨γ'.1, hγ'⟩
  choose γ hγ using hlink
  let w : ℕ → E.Space := fun i => E.pt (P (u i))
  let C : ℝ → E.Space := concatCurve w γ k
  let φ : ℝ → ℝ := fun t => (k : ℝ) * ((t - a) / (b - a))
  have hφc : Continuous φ :=
    continuous_const.mul ((continuous_id.sub continuous_const).div_const _)
  let Q : ℝ → X := fun t => E.val (C (φ t))
  have hQc : ContinuousOn (E.pt ∘ Q) (Icc a b) :=
    ((continuous_concatCurve w γ k).comp hφc).continuousOn
  have hφm : MonotoneOn φ (Icc a b) := fun s _ t _ hst =>
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hba.le) hkR.le
  have hφa : φ a = 0 := by simp [φ]
  have hφb : φ b = k := by simp [φ, div_self hba.ne']
  refine ⟨Q, ⟨hab, hQc⟩, ?_, ?_, ?_, ?_⟩
  · have h := curveLength_comp_of_continuousOn_monotoneOn C hab hφc.continuousOn hφm
    rw [hφa, hφb] at h
    change curveLength (C ∘ φ) a b < ∞
    rw [h, curveLength_concatCurve w γ k]
    exact ENNReal.sum_lt_top.mpr fun i _ => lt_top_iff_ne_top.mpr (ne_top_of_lt (hγ i))
  · intro t ht
    have hs : φ t ∈ Icc (0 : ℝ) k := by
      refine ⟨by rw [← hφa]; exact hφm ⟨le_rfl, hab⟩ ht ht.1,
        by rw [← hφb]; exact hφm ht ⟨hab, le_rfl⟩ ht.2⟩
    obtain ⟨j, hj, -, hCj⟩ := concatCurve_mem w γ k (by omega) hs
    change E.val (C (φ t)) ∈ O
    rw [show C (φ t) = _ from hCj]
    have hmem : (γ j).extend (φ t - j) ∈ eball (w j) δ := by
      rw [mem_eball, edist_comm]
      have h := edist_path_apply_le_length (γ j) 0 (Set.projIcc 0 1 zero_le_one (φ t - j))
      rw [Path.source] at h
      exact h.trans_lt ((hγ j).trans_le ENNReal.half_le_self)
    exact hball' (u j) (hu_mem j) hmem
  · change E.val (concatCurve w γ k (φ a)) = P a
    rw [hφa]
    have h := concatCurve_eqOn w γ k 0 (by omega)
      (show (0 : ℝ) ∈ Icc ((0 : ℕ) : ℝ) ((0 : ℕ) + 1) by norm_num)
    simp only [Nat.cast_zero, sub_zero, Path.extend_zero] at h
    rw [h]
    simp [w, u]
  · change E.val (concatCurve w γ k (φ b)) = P b
    rw [hφb, concatCurve_of_ge w γ k k le_rfl]
    simp only [w, u, min_self]
    change P (a + (k : ℝ) * ((b - a) / k)) = P b
    rw [mul_div_cancel₀ _ hkR.ne']
    ring_nf

/-- A constant curve has zero length. -/
theorem len_const {α : Type*} (E : ExtMetric α) (c : α) (a b : ℝ) :
    E.len (fun _ => c) a b = 0 :=
  eVariationOn.constant_on (by
    rintro _ ⟨s, -, rfl⟩ _ ⟨t, -, rfl⟩
    rfl)

/-- A curve constant on its interval has zero length. -/
theorem len_eq_zero_of_const_on {α : Type*} (E : ExtMetric α) {P : ℝ → α} {a b : ℝ}
    (h : ∀ t ∈ Icc a b, P t = P a) : E.len P a b = 0 := by
  apply eVariationOn.constant_on
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  simp only [Function.comp_apply, h s hs, h t ht]

/-- SV-11.19 on the unit parameter interval. -/
theorem finite_path_recovery_unit {d : ℕ}
    (D : LSCMetric (Space d)) (Dn : ℕ → ExtMetric (Space d))
    (hD : SupercriticalLQGUniqueness.LSCTendsto
      (fun n p => (Dn n p : EReal)) (fun p => (D p : EReal)))
    (hLen : ∀ n, (Dn n).IsLength) (hfinite : ∀ n x y, Dn n (x, y) < ∞)
    (hval : ∀ n, Continuous (Dn n).val) (hpt : ∀ n, Continuous (Dn n).pt)
    (hbounded : ∀ x : Space d, Bornology.IsBounded {y : Space d | D (y, x) ≤ 1})
    (hdens : ∀ x : Space d, D.toExtMetric.Nonsingular x → ∀ r : ℝ, 0 < r →
      ∀ θ : ℝ≥0∞, 0 < θ → ∃ q : Fin d → ℚ,
        dist (HigherDimLFPP.ratPt q) x < r ∧ D (x, HigherDimLFPP.ratPt q) < θ)
    (hrat : ∀ p q : Fin d → ℚ,
      Tendsto (fun n => Dn n (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q)) atTop
        (𝓝 (D (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q))))
    {P : ℝ → Space d} (hP : D.toExtMetric.IsCurve P 0 1)
    (hfin : D.toExtMetric.len P 0 1 < ∞)
    {O : Set (Space d)} (hO : IsOpen O) (hPO : MapsTo P (Icc 0 1) O) :
    ∃ Pn : ℕ → ℝ → Space d,
      (∀ n, (Dn n).IsCurve (Pn n) 0 1 ∧ (Dn n).len (Pn n) 0 1 < ∞ ∧
        MapsTo (Pn n) (Icc 0 1) O ∧
        (∀ q : Fin d → ℚ, P 0 = HigherDimLFPP.ratPt q → Pn n 0 = P 0) ∧
        (∀ q : Fin d → ℚ, P 1 = HigherDimLFPP.ratPt q → Pn n 1 = P 1)) ∧
      TendstoUniformlyOn Pn P atTop (Icc 0 1) ∧
      Tendsto (fun n => (Dn n).len (Pn n) 0 1) atTop (𝓝 (D.toExtMetric.len P 0 1)) := by
  classical
  have hPe : ContinuousOn P (Icc 0 1) := D.finite_path_euclidean_continuous hbounded hP
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  by_cases hnc : ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, P s ≠ P t
  swap
  · push Not at hnc
    have hconst : ∀ t ∈ Icc (0 : ℝ) 1, P t = P 0 := fun t ht => hnc t ht 0 h0I
    have hlen0 : D.toExtMetric.len P 0 1 = 0 := len_eq_zero_of_const_on _ hconst
    refine ⟨fun _ _ => P 0, fun n => ⟨⟨zero_le_one, continuousOn_const⟩, ?_,
      fun _ _ => hPO h0I, fun _ _ => rfl, fun _ _ => (hconst 1 h1I).symm⟩, ?_, ?_⟩
    · rw [len_const]; exact ENNReal.zero_lt_top
    · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => Eventually.of_forall fun n t ht => ?_
      rw [hconst t ht, dist_self]; exact hε
    · simp only [len_const, hlen0, tendsto_const_nhds]
  -- Clearance of the compact image in O.
  obtain ⟨c, hc, hcO⟩ := (isCompact_Icc.image_of_continuousOn hPe).exists_thickening_subset_open
    hO (image_subset_iff.mpr hPO)
  have hball : ∀ r : ℝ, r ≤ c → ∀ t ∈ Icc (0 : ℝ) 1, ball (P t) r ⊆ O := fun r hr t ht =>
    (ball_subset_ball hr).trans ((ball_subset_thickening (mem_image_of_mem P ht) c).trans hcO)
  let acc : ℕ → ℝ := fun j => min c (1 / ((j : ℝ) + 1))
  have hacc (j : ℕ) : 0 < acc j := lt_min hc (by positivity)
  have hrec (j : ℕ) := eventual_quantitative_rational_link_recovery D Dn hD hLen hfinite hval
    hbounded hdens hrat hP hfin hnc (hacc j) (by positivity : (0 : ℝ) < 1 / ((j : ℝ) + 1))
    (hball (acc j) (min_le_left _ _))
  choose N hN using fun j => eventually_atTop.mp (hrec j)
  let N' : ℕ → ℕ := fun j => (Finset.range (j + 1)).sup N + j
  have hNN' (j : ℕ) : N j ≤ N' j :=
    (Finset.le_sup (f := N) (Finset.self_mem_range_succ j)).trans (Nat.le_add_right _ _)
  have hjN' (j : ℕ) : j ≤ N' j := Nat.le_add_left _ _
  have hN'mono : Monotone N' := by
    intro i j hij
    exact Nat.add_le_add (Finset.sup_mono (Finset.range_subset_range.mpr (by omega))) hij
  let J : ℕ → ℕ := fun n => Nat.findGreatest (fun j => N' j ≤ n) n
  have hJspec (n : ℕ) (h : N' 0 ≤ n) : N' (J n) ≤ n :=
    Nat.findGreatest_spec (P := fun j => N' j ≤ n) (Nat.zero_le n) h
  have hJge (j n : ℕ) (h : N' j ≤ n) : j ≤ J n :=
    Nat.le_findGreatest ((hjN' j).trans h) h
  have hfill (n : ℕ) := exists_finite_curve_in_open (Dn n) (hLen n) (hval n) (hpt n)
    zero_le_one hPe hO hPO
  choose F hF using hfill
  have hmain (n : ℕ) (h : N' 0 ≤ n) := hN (J n) n ((hNN' (J n)).trans (hJspec n h))
  let Pn : ℕ → ℝ → Space d := fun n =>
    if h : N' 0 ≤ n then Classical.choose (hmain n h) else F n
  have hPn_main (n : ℕ) (h : N' 0 ≤ n) : Pn n = Classical.choose (hmain n h) := by
    simp only [Pn, dif_pos h]
  have hPn_fill (n : ℕ) (h : ¬ N' 0 ≤ n) : Pn n = F n := by
    simp only [Pn, dif_neg h]
  -- Properties for every index.
  have hall (n : ℕ) : (Dn n).IsCurve (Pn n) 0 1 ∧ (Dn n).len (Pn n) 0 1 < ∞ ∧
      MapsTo (Pn n) (Icc 0 1) O ∧
      (∀ q : Fin d → ℚ, P 0 = HigherDimLFPP.ratPt q → Pn n 0 = P 0) ∧
      (∀ q : Fin d → ℚ, P 1 = HigherDimLFPP.ratPt q → Pn n 1 = P 1) := by
    by_cases h : N' 0 ≤ n
    · obtain ⟨hc1, hc2, -, hc4, hc5, hc6⟩ := Classical.choose_spec (hmain n h)
      rw [hPn_main n h]
      exact ⟨hc1, hc2.trans_lt (ENNReal.add_lt_top.mpr ⟨hfin, ENNReal.ofReal_lt_top⟩),
        hc4, hc5, hc6⟩
    · obtain ⟨hf1, hf2, hf3, hf4, hf5⟩ := hF n
      rw [hPn_fill n h]
      exact ⟨hf1, hf2, hf3, fun _ _ => hf4, fun _ _ => hf5⟩
  -- Accuracy and excess along the diagonal.
  have hJtend : Tendsto J atTop atTop :=
    tendsto_atTop.mpr fun j => (eventually_ge_atTop (N' j)).mono fun n hn => hJge j n hn
  have herr : ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1, dist (Pn n t) (P t) < acc (J n) :=
    (eventually_ge_atTop (N' 0)).mono fun n h t ht => by
      rw [hPn_main n h]
      exact (Classical.choose_spec (hmain n h)).2.2.1 t ht
  have hlenub : ∀ᶠ n in atTop, (Dn n).len (Pn n) 0 1 ≤
      D.toExtMetric.len P 0 1 + ENNReal.ofReal (1 / ((J n : ℝ) + 1)) :=
    (eventually_ge_atTop (N' 0)).mono fun n h => by
      rw [hPn_main n h]
      exact (Classical.choose_spec (hmain n h)).2.1
  have hunif : TendstoUniformlyOn Pn P atTop (Icc 0 1) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    obtain ⟨j0, hj0⟩ := exists_nat_one_div_lt hε
    filter_upwards [herr, hJtend.eventually (eventually_ge_atTop j0)] with n hn hJn t ht
    rw [dist_comm]
    calc dist (Pn n t) (P t) < acc (J n) := hn t ht
      _ ≤ 1 / ((J n : ℝ) + 1) := min_le_right _ _
      _ ≤ 1 / ((j0 : ℝ) + 1) := by
          apply one_div_le_one_div_of_le (by positivity)
          exact_mod_cast Nat.add_le_add_right hJn 1
      _ < ε := hj0
  refine ⟨Pn, hall, hunif, ?_⟩
  -- Lengths: lower bound from SV-11.12, upper bound from SV-11.18.
  have hlow := length_le_liminf_of_epigraph D.toExtMetric Dn hD (P := P) (Pn := Pn) (a := 0)
    (b := 1) (fun t ht => hunif.tendsto_at ht)
  have hzero : Tendsto (fun n => ENNReal.ofReal (1 / ((J n : ℝ) + 1))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat.comp hJtend)
  have hup : limsup (fun n => (Dn n).len (Pn n) 0 1) atTop ≤ D.toExtMetric.len P 0 1 := by
    have h := (limsup_le_limsup hlenub).trans_eq
      ((tendsto_const_nhds.add hzero).limsup_eq)
    simpa only [add_zero] using h
  exact tendsto_of_le_liminf_of_limsup_le hlow hup

/-- SV-11.19 / Lemma 12.8 on an arbitrary compact parameter interval, in the exact form of
`B_FinitePathRecoveryInput` (used by SV-11.20 and SV-11.22). -/
theorem finite_path_recovery {d : ℕ}
    (D : LSCMetric (Space d)) (Dn : ℕ → ExtMetric (Space d))
    (hD : SupercriticalLQGUniqueness.LSCTendsto
      (fun n p => (Dn n p : EReal)) (fun p => (D p : EReal)))
    (hLen : ∀ n, (Dn n).IsLength) (hfinite : ∀ n x y, Dn n (x, y) < ∞)
    (hval : ∀ n, Continuous (Dn n).val) (hpt : ∀ n, Continuous (Dn n).pt)
    (hbounded : ∀ x : Space d, Bornology.IsBounded {y : Space d | D (y, x) ≤ 1})
    (hdens : ∀ x : Space d, D.toExtMetric.Nonsingular x → ∀ r : ℝ, 0 < r →
      ∀ θ : ℝ≥0∞, 0 < θ → ∃ q : Fin d → ℚ,
        dist (HigherDimLFPP.ratPt q) x < r ∧ D (x, HigherDimLFPP.ratPt q) < θ)
    (hrat : ∀ p q : Fin d → ℚ,
      Tendsto (fun n => Dn n (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q)) atTop
        (𝓝 (D (HigherDimLFPP.ratPt p, HigherDimLFPP.ratPt q)))) :
    B_FinitePathRecoveryInput D.toExtMetric Dn := by
  intro P a b hP hfin O hO hPO
  rcases hP.1.eq_or_lt with rfl | hab
  · have hmem : ∀ t ∈ Icc a a, t = a := fun t ht => le_antisymm ht.2 ht.1
    refine ⟨fun _ _ => P a, fun n => ⟨⟨le_rfl, continuousOn_const⟩, ?_, fun _ _ =>
      hPO ⟨le_rfl, le_rfl⟩⟩, ?_, ?_, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    · rw [len_const]; exact ENNReal.zero_lt_top
    · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => Eventually.of_forall fun n t ht => ?_
      rw [hmem t ht, dist_self]; exact hε
    · simp only [len_const, ExtMetric.len_self, tendsto_const_nhds]
  -- Reduce to the unit interval.
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨hP', hlen'⟩ := isCurve_len_affine_to_unit D.toExtMetric hP hab
  set P' : ℝ → Space d := fun s => P (a + s * (b - a)) with hP'def
  have hP'O : MapsTo P' (Icc 0 1) O := fun s hs =>
    hPO ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  obtain ⟨Qn, hQall, hQunif, hQlen⟩ := finite_path_recovery_unit D Dn hD hLen hfinite hval hpt
    hbounded hdens hrat hP' (hlen' ▸ hfin) hO hP'O
  let ψ : ℝ → ℝ := fun t => (t - a) / (b - a)
  have hψmem : ∀ t ∈ Icc a b, ψ t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨div_nonneg (by linarith [ht.1]) hba.le, (div_le_one hba).mpr (by linarith [ht.2])⟩
  have hP'ψ : ∀ t, P' (ψ t) = P t := fun t => by
    simp only [hP'def, ψ]
    congr 1
    field_simp
    ring
  refine ⟨fun n t => Qn n (ψ t), fun n => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3, -, -⟩ := hQall n
    obtain ⟨hc, hl⟩ := isCurve_len_affine_from_unit (Dn n) h1 hab
    exact ⟨hc, hl ▸ h2, fun t ht => h3 (hψmem t ht)⟩
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hQunif ε hε] with n hn t ht
    rw [← hP'ψ t]
    exact hn (ψ t) (hψmem t ht)
  · have heq : (fun n => (Dn n).len (fun t => Qn n (ψ t)) a b) =
        fun n => (Dn n).len (Qn n) 0 1 := funext fun n =>
      (isCurve_len_affine_from_unit (Dn n) (hQall n).1 hab).2
    rw [heq, ← hlen']
    exact hQlen
  · intro q hq n
    have h0 : ψ a = 0 := by simp [ψ]
    have hq' : P' 0 = HigherDimLFPP.ratPt q := by rw [← h0, hP'ψ]; exact hq
    change Qn n (ψ a) = P a
    rw [h0, (hQall n).2.2.2.1 q hq', ← h0, hP'ψ]
  · intro q hq n
    have h1 : ψ b = 1 := by simp [ψ, div_self hba.ne']
    have hq' : P' 1 = HigherDimLFPP.ratPt q := by rw [← h1, hP'ψ]; exact hq
    change Qn n (ψ b) = P b
    rw [h1, (hQall n).2.2.2.2 q hq', ← h1, hP'ψ]

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.exists_finite_curve_in_open
#print axioms PositiveQMetric.S11.finite_path_recovery_unit
#print axioms PositiveQMetric.S11.finite_path_recovery
