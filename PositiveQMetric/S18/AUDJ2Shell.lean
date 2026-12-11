import PositiveQMetric.S18.T18PDc2Shell

/-!
# AUD-J-2: the C6 label geometry makes the profile useless for insertion

Audit AUD-J-2 of QAUDIT-9 §J (field 4, design C6). C6 puts the collector level, the arms' contacts
and the core's contact ball at `ρ = 2r` (`ρc = gm = 2`), but keeps the profile inside the Euclidean
ball `B(z, r)` (`hsuppR`, now a contract clause) with its positive part inside `ρ < r/2` (`hposf`).
So the label's charged middle shell `{r ≤ ρ(· − z) ≤ 2r}` is **untouched** and lies **between** every
contact and every point where the profile discounts.

* `audj2_cross_times`, `audj2_cross_times_rev`: a continuous radius profile that goes from `≤ r` to
  `≥ 2r` (or back) has a full crossing interval of the closed shell.
* `audj2_wl_cross`: a curve piece whose radius goes from `≥ 2r` to `≤ r` (or back), with weight
  `≥ 1` on the shell, has weighted length `≥ m` (the shell's lower crossing).
* `audj2_shell_dichotomy`: if the weight is `≥ 1` on `{ρ(· − z) ≥ r}`, then between two points with
  `ρ ≥ 2r` the weighted internal distance in any region `U` is at least
  `min (2m) (unweighted internal distance in U)`.
* `audj2_insertion_profile_free`: hence an insertion bound `< a/2` with `a ≤ m` (the core's
  `hinsE` with `hmcharge`, or the working event's insertion clause on the lower-crossing event)
  forces the **unweighted** internal distance `< a/2`: the profile plays no role.
* `audj2_untouched_of_ball`: C6's `hsuppR` gives weight `exp (−ξ f) = 1` on `{ρ(· − z) ≥ r}`.
* `audj2_c6_insertion_profile_free`: the two combined, in the exact form of the C6 core's `hinsE`
  for a label whose profile has Euclidean support in `B(z, r)` and whose eligible pair sits on the
  contact sphere `ρ = 2r`.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- A continuous profile going from `≤ r` to `≥ 2r` crosses the closed shell `[r, 2r]` on a full
interval `[t₁, t₂]`. -/
theorem audj2_cross_times {g : ℝ → ℝ} {a b r : ℝ} (hr : 0 < r) (hab : a ≤ b)
    (hgc : ContinuousOn g (Icc a b)) (ha : g a ≤ r) (hb : 2 * r ≤ g b) :
    ∃ t₁ t₂ : ℝ, a ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ b ∧ g t₁ = r ∧ g t₂ = 2 * r ∧
      ∀ s ∈ Icc t₁ t₂, r ≤ g s ∧ g s ≤ 2 * r := by
  set A : Set ℝ := Icc a b ∩ g ⁻¹' Ici (2 * r) with hAdef
  have hAc : IsClosed A := hgc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := 2 * r))
  have hAne : A.Nonempty := ⟨b, ⟨⟨hab, le_rfl⟩, hb⟩⟩
  have hAbdd : BddBelow A := ⟨a, fun t ht => ht.1.1⟩
  set t₂ := sInf A with ht₂def
  have ht₂A : t₂ ∈ A := hAc.csInf_mem hAne hAbdd
  have ht₂a : a ≤ t₂ := ht₂A.1.1
  have ht₂b : t₂ ≤ b := ht₂A.1.2
  have hbefore : ∀ t ∈ Icc a b, t < t₂ → g t < 2 * r := by
    intro t ht htt
    by_contra hge
    push Not at hge
    exact absurd (csInf_le hAbdd ⟨ht, hge⟩) (not_le.mpr htt)
  have hgt₂ : g t₂ = 2 * r := by
    have hsub : Icc a t₂ ⊆ Icc a b := Icc_subset_Icc le_rfl ht₂b
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc ht₂a (hgc.mono hsub)
      ⟨ha.trans (by linarith), ht₂A.2⟩
    have hsA : s ∈ A := ⟨hsub hs, Set.mem_Ici.mpr hgs.ge⟩
    have hst : t₂ ≤ s := csInf_le hAbdd hsA
    have : s = t₂ := le_antisymm hs.2 hst
    rw [← this, hgs]
  set B : Set ℝ := Icc a t₂ ∩ g ⁻¹' Iic r with hBdef
  have hBc : IsClosed B :=
    (hgc.mono (Icc_subset_Icc le_rfl ht₂b)).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_Iic (a := r))
  have hBne : B.Nonempty := ⟨a, ⟨⟨le_rfl, ht₂a⟩, ha⟩⟩
  have hBbdd : BddAbove B := ⟨t₂, fun t ht => ht.1.2⟩
  set t₁ := sSup B with ht₁def
  have ht₁B : t₁ ∈ B := hBc.csSup_mem hBne hBbdd
  have ht₁a : a ≤ t₁ := ht₁B.1.1
  have ht₁₂ : t₁ ≤ t₂ := ht₁B.1.2
  have hafter : ∀ t ∈ Icc a t₂, t₁ < t → r < g t := by
    intro t ht htt
    by_contra hle
    push Not at hle
    exact absurd (le_csSup hBbdd ⟨ht, hle⟩) (not_le.mpr htt)
  have hgt₁ : g t₁ = r := by
    have hsub : Icc t₁ t₂ ⊆ Icc a b := Icc_subset_Icc ht₁a ht₂b
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc ht₁₂ (hgc.mono hsub)
      ⟨ht₁B.2, by rw [hgt₂]; linarith⟩
    have hsB : s ∈ B := ⟨⟨ht₁a.trans hs.1, hs.2⟩, Set.mem_Iic.mpr hgs.le⟩
    have hst : s ≤ t₁ := le_csSup hBbdd hsB
    have : s = t₁ := le_antisymm hst hs.1
    rw [← this, hgs]
  refine ⟨t₁, t₂, ht₁a, ht₁₂, ht₂b, hgt₁, hgt₂, fun s hs => ⟨?_, ?_⟩⟩
  · rcases hs.1.eq_or_lt with h | h
    · rw [← h]; exact hgt₁.ge
    · exact (hafter s ⟨ht₁a.trans hs.1, hs.2⟩ h).le
  · rcases hs.2.eq_or_lt with h | h
    · rw [h]; exact hgt₂.le
    · exact (hbefore s ⟨ht₁a.trans hs.1, hs.2.trans ht₂b⟩ h).le

/-- The reverse crossing: from `≥ 2r` to `≤ r`. -/
theorem audj2_cross_times_rev {g : ℝ → ℝ} {a b r : ℝ} (hr : 0 < r) (hab : a ≤ b)
    (hgc : ContinuousOn g (Icc a b)) (ha : 2 * r ≤ g a) (hb : g b ≤ r) :
    ∃ t₁ t₂ : ℝ, a ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ b ∧ g t₁ = 2 * r ∧ g t₂ = r ∧
      ∀ s ∈ Icc t₁ t₂, r ≤ g s ∧ g s ≤ 2 * r := by
  set g' : ℝ → ℝ := fun s => g (a + b - s) with hg'
  have hmaps : MapsTo (fun s : ℝ => a + b - s) (Icc a b) (Icc a b) := by
    intro s hs; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hg'c : ContinuousOn g' (Icc a b) :=
    hgc.comp (by fun_prop) hmaps
  have ha' : g' a ≤ r := by simp only [hg']; rw [show a + b - a = b by ring]; exact hb
  have hb' : 2 * r ≤ g' b := by simp only [hg']; rw [show a + b - b = a by ring]; exact ha
  obtain ⟨s₁, s₂, hs₁, hs₁₂, hs₂, hg₁, hg₂, hmid⟩ := audj2_cross_times hr hab hg'c ha' hb'
  refine ⟨a + b - s₂, a + b - s₁, by linarith, by linarith, by linarith, hg₂, hg₁, ?_⟩
  intro s hs
  have := hmid (a + b - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  simpa [hg', show a + b - (a + b - s) = s by ring] using this

/-- **One full crossing of the shell costs `m` in any weight `≥ 1` on the shell.** -/
theorem audj2_wl_cross {d : ℕ} (D : ExtMetric (Space d)) (hD : Continuous D.val)
    (w : Space d → ℝ) {z : Space d} {r m : ℝ} (hr : 0 < r)
    (hw : ∀ x, r ≤ cubicalRadius (x - z) → cubicalRadius (x - z) ≤ 2 * r → 1 ≤ w x)
    (hlow : MiddleShellLowerCrossing D z r m) {P : ℝ → D.Space} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn P (Icc a b))
    (hcross : (cubicalRadius (D.val (P a) - z) ≤ r ∧ 2 * r ≤ cubicalRadius (D.val (P b) - z)) ∨
      (2 * r ≤ cubicalRadius (D.val (P a) - z) ∧ cubicalRadius (D.val (P b) - z) ≤ r)) :
    ENNReal.ofReal m ≤ HigherDimLQGMetric.weightedLength (w ∘ D.val) P a b := by
  set g : ℝ → ℝ := fun t => cubicalRadius (D.val (P t) - z) with hgdef
  have hgc : ContinuousOn g (Icc a b) :=
    (s18_continuous_cubicalRadius_sub z).comp_continuousOn (hD.comp_continuousOn hc)
  -- a crossing interval and the bound on it
  have key : ∀ t₁ t₂ : ℝ, a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b →
      ENNReal.ofReal m ≤ edist (P t₁) (P t₂) →
      (∀ s ∈ Icc t₁ t₂, r ≤ g s ∧ g s ≤ 2 * r) →
      ENNReal.ofReal m ≤ HigherDimLQGMetric.weightedLength (w ∘ D.val) P a b := by
    intro t₁ t₂ ht₁ ht₁₂ ht₂ hm hmid
    have hshell : ∀ s ∈ Icc t₁ t₂, (1 : ℝ) ≤ (w ∘ D.val) (P s) := fun s hs =>
      hw _ (hmid s hs).1 (hmid s hs).2
    calc ENNReal.ofReal m ≤ edist (P t₁) (P t₂) := hm
      _ ≤ LQGMetric.MetricGeometry.curveLength P t₁ t₂ :=
          LQGMetric.MetricGeometry.edist_le_curveLength P ht₁₂
      _ = ENNReal.ofReal 1 * LQGMetric.MetricGeometry.curveLength P t₁ t₂ := by
          rw [ENNReal.ofReal_one, one_mul]
      _ ≤ HigherDimLQGMetric.weightedLength (w ∘ D.val) P t₁ t₂ :=
          ofReal_mul_curveLength_le_weightedLength ht₁₂ hshell
      _ ≤ HigherDimLQGMetric.weightedLength (w ∘ D.val) P a b :=
          weightedLength_mono_interval ht₁ ht₁₂ ht₂
  rcases hcross with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨t₁, t₂, ht₁, ht₁₂, ht₂, hg₁, hg₂, hmid⟩ := audj2_cross_times hr hab hgc ha hb
    exact key t₁ t₂ ht₁ ht₁₂ ht₂ (hlow _ _ hg₁ hg₂) hmid
  · obtain ⟨t₁, t₂, ht₁, ht₁₂, ht₂, hg₁, hg₂, hmid⟩ := audj2_cross_times_rev hr hab hgc ha hb
    refine key t₁ t₂ ht₁ ht₁₂ ht₂ ?_ hmid
    rw [edist_comm]
    exact hlow _ _ hg₂ hg₁

/-- **The dichotomy.** With weight `≥ 1` on `{ρ(· − z) ≥ r}` and the shell's lower crossing `m`,
the weighted internal distance (in any region `U`) between two points with `ρ ≥ 2r` is at least
`min (2m)` of the *unweighted* internal distance in `U`: a competitor either enters `{ρ ≤ r}` (two
full crossings of the untouched shell) or never sees the region where the weight can be `< 1`. -/
theorem audj2_shell_dichotomy {d : ℕ} (D : ExtMetric (Space d)) (hD : Continuous D.val)
    (w : Space d → ℝ) (U : Set (Space d)) {z : Space d} {r m : ℝ} (hr : 0 < r)
    (hw : ∀ x, r ≤ cubicalRadius (x - z) → 1 ≤ w x)
    (hlow : MiddleShellLowerCrossing D z r m) {u v : Space d}
    (hu : 2 * r ≤ cubicalRadius (u - z)) (hv : 2 * r ≤ cubicalRadius (v - z)) :
    min (ENNReal.ofReal (2 * m)) (D.weightedDistOn (fun _ => 1) U (u, v)) ≤
      D.weightedDistOn w U (u, v) := by
  unfold ExtMetric.weightedDistOn
  refine le_weylDistOn fun P hc h0 h1 hS => ?_
  by_cases hin : ∃ t ∈ Icc (0 : ℝ) 1, cubicalRadius (D.val (P t) - z) ≤ r
  · obtain ⟨t, ht, hgt⟩ := hin
    refine min_le_left _ _ |>.trans ?_
    have hw' : ∀ x, r ≤ cubicalRadius (x - z) → cubicalRadius (x - z) ≤ 2 * r → 1 ≤ w x :=
      fun x hx _ => hw x hx
    have hP0 : cubicalRadius (D.val (P 0) - z) = cubicalRadius (u - z) := by rw [h0]; rfl
    have hP1 : cubicalRadius (D.val (P 1) - z) = cubicalRadius (v - z) := by rw [h1]; rfl
    have hA := audj2_wl_cross D hD w hr hw' hlow ht.1 (hc.mono (Icc_subset_Icc le_rfl ht.2))
      (Or.inr ⟨by rw [hP0]; exact hu, hgt⟩)
    have hB := audj2_wl_cross D hD w hr hw' hlow ht.2 (hc.mono (Icc_subset_Icc ht.1 le_rfl))
      (Or.inl ⟨hgt, by rw [hP1]; exact hv⟩)
    rw [← weightedLength_add ht.1 ht.2]
    by_cases hm : 0 ≤ m
    · rw [show 2 * m = m + m by ring, ENNReal.ofReal_add hm hm]
      exact add_le_add hA hB
    · push Not at hm
      rw [ENNReal.ofReal_of_nonpos (by linarith)]
      exact bot_le
  · push Not at hin
    refine min_le_right _ _ |>.trans ?_
    calc weylDistOn ((fun _ => (1 : ℝ)) ∘ D.val) (D.pt '' U) (D.pt u) (D.pt v)
        ≤ HigherDimLQGMetric.weightedLength ((fun _ => (1 : ℝ)) ∘ D.val) P 0 1 :=
          weylDistOn_le hc h0 h1 hS
      _ ≤ HigherDimLQGMetric.weightedLength (w ∘ D.val) P 0 1 :=
          weightedLength_mono_weight fun s hs => hw _ (hin s hs).le

/-- **The insertion bound is profile-free.** An insertion bound `< a/2` between two points with
`ρ ≥ 2r`, with `a ≤ m` (the charge is at most the shell's lower crossing: the core's `hmcharge`),
forces the *unweighted* internal distance in `U` below `a/2`. -/
theorem audj2_insertion_profile_free {d : ℕ} (D : ExtMetric (Space d)) (hD : Continuous D.val)
    (w : Space d → ℝ) (U : Set (Space d)) {z : Space d} {r m a : ℝ} (hr : 0 < r)
    (hw : ∀ x, r ≤ cubicalRadius (x - z) → 1 ≤ w x)
    (hlow : MiddleShellLowerCrossing D z r m) (ham : a ≤ m) {u v : Space d}
    (hu : 2 * r ≤ cubicalRadius (u - z)) (hv : 2 * r ≤ cubicalRadius (v - z))
    (hins : D.weightedDistOn w U (u, v) < ENNReal.ofReal (a / 2)) :
    D.weightedDistOn (fun _ => 1) U (u, v) < ENNReal.ofReal (a / 2) := by
  have hdich := (audj2_shell_dichotomy D hD w U hr hw hlow hu hv).trans_lt hins
  rcases min_lt_iff.mp hdich with h2m | hplain
  · exfalso
    have hpos : 0 < a / 2 := by
      by_contra hle
      push Not at hle
      rw [ENNReal.ofReal_of_nonpos hle] at hins
      exact absurd hins (not_lt.mpr bot_le)
    have := (ENNReal.ofReal_lt_ofReal_iff hpos).mp h2m
    linarith
  · exact hplain

/-- **C6's `hsuppR` leaves the shell untouched**: a profile with `tsupport f ⊆ B(z, r)` (Euclidean)
has weight `exp (−ξ f) = 1` on `{ρ(· − z) ≥ r}`. -/
theorem audj2_untouched_of_ball {d : ℕ} {f : Space d → ℝ} {z : Space d} {r : ℝ} (ξ : ℝ)
    (hsuppR : tsupport f ⊆ Metric.ball z r) :
    ∀ x, r ≤ cubicalRadius (x - z) → 1 ≤ Real.exp (-ξ * f x) := by
  intro x hx
  have hfx : f x = 0 := by
    by_contra hne
    have hxs : x ∈ tsupport f := subset_tsupport f hne
    have h1 := hsuppR hxs
    rw [Metric.mem_ball, dist_eq_norm] at h1
    have h2 := cubicalRadius_le_norm (x - z)
    linarith
  rw [hfx, mul_zero, Real.exp_zero]

/-- **The C6 core's `hinsE` is profile-free** (the exact shape of `S18SurvivorLabelCoreRWSPd.hinsE`
at a label `(z, rad)` with C6's `gm = 2`, `hsuppR` and `hmcharge`): any eligible pair on the contact
sphere `ρ = 2·rad` satisfies the insertion bound only if its two points are joined, inside the
connector ball `s18CBall z (wm·rad)` and with **no discount at all**, below `aI/2 ≤ m/2`. -/
theorem audj2_c6_insertion_profile_free {d : ℕ} (D : ExtMetric (Space d)) (hD : Continuous D.val)
    (ξ : ℝ) (f : Space d → ℝ) {z : Space d} {rad wm m aI : ℝ} (hrad : 0 < rad)
    (hsuppR : tsupport f ⊆ Metric.ball z rad)
    (hlow : MiddleShellLowerCrossing D z rad m) (hmcharge : aI ≤ m) {u v : Space d}
    (hu : cubicalRadius (u - z) = 2 * rad) (hv : cubicalRadius (v - z) = 2 * rad)
    (hinsE : D.weightedDistOn (fun z' => Real.exp (-ξ * f z')) (s18CBall z (wm * rad)) (u, v) <
      ENNReal.ofReal (aI / 2)) :
    D.weightedDistOn (fun _ => 1) (s18CBall z (wm * rad)) (u, v) < ENNReal.ofReal (aI / 2) :=
  audj2_insertion_profile_free D hD _ _ hrad (audj2_untouched_of_ball ξ hsuppR) hlow hmcharge
    hu.ge hv.ge hinsE

/-- **A C6 label at a geodesic is contradictory.** Take the C6 core's data at one label: contact
ball `s18CBall z (2·rad)` (`gm = 2`), profile with Euclidean support in `B(z, rad)` (`hsuppR`), the
shell's lower crossing `m > 0` (`hlow`, `hmLB`), `aI ≤ m` (`hmcharge`), and the designated eligible
pair: the entrance `P τ` and the last visit `P ℓ`, both on the contact sphere, with the deep visit
`P τ₀` (`ρ < rad/2`, `hvisit`) in between. If the path is 1-Lipschitz for `D` (unit speed) and a
geodesic for the connector ball (`hgeo`: the unweighted internal distance in the ball between
`P τ` and `P ℓ` is at least `ℓ − τ`, true for a constrained geodesic of any constraint containing
the ball), then the core's `hinsE` at that pair is impossible. -/
theorem audj2_c6_label_false {d : ℕ} (D : ExtMetric (Space d)) (hD : Continuous D.val)
    (ξ : ℝ) (f : Space d → ℝ) {z : Space d} {rad wm m aI : ℝ} (hrad : 0 < rad)
    (hsuppR : tsupport f ⊆ Metric.ball z rad)
    (hlow : MiddleShellLowerCrossing D z rad m) (hmcharge : aI ≤ m) (hm : 0 < m)
    (P : ℝ → Space d) (hPc : Continuous P)
    (hspeed : ∀ s t : ℝ, s ≤ t → D (P s, P t) ≤ ENNReal.ofReal (t - s))
    {τ τ₀ ℓ : ℝ} (hττ₀ : τ ≤ τ₀) (hτ₀ℓ : τ₀ ≤ ℓ)
    (hu : cubicalRadius (P τ - z) = 2 * rad) (hv : cubicalRadius (P ℓ - z) = 2 * rad)
    (hdeep : cubicalRadius (P τ₀ - z) < rad / 2)
    (hgeo : ENNReal.ofReal (ℓ - τ) ≤
      D.weightedDistOn (fun _ => 1) (s18CBall z (wm * rad)) (P τ, P ℓ))
    (hinsE : D.weightedDistOn (fun z' => Real.exp (-ξ * f z')) (s18CBall z (wm * rad))
      (P τ, P ℓ) < ENNReal.ofReal (aI / 2)) : False := by
  have hplain := audj2_c6_insertion_profile_free D hD ξ f hrad hsuppR hlow hmcharge hu hv hinsE
  set g : ℝ → ℝ := fun t => cubicalRadius (P t - z) with hgdef
  have hgc : Continuous g := (s18_continuous_cubicalRadius_sub z).comp hPc
  -- a crossing on `[t₁, t₂]` costs at most `t₂ − t₁` and at least `m`
  have hcost : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → ENNReal.ofReal m ≤ D (P t₁, P t₂) → m ≤ t₂ - t₁ := by
    intro t₁ t₂ h12 hmD
    have := hmD.trans (hspeed t₁ t₂ h12)
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp this
  -- inward crossing on `[τ, τ₀]`
  obtain ⟨t₁, t₂, ht₁, ht₁₂, ht₂, hg₁, hg₂, -⟩ :=
    audj2_cross_times_rev hrad hττ₀ hgc.continuousOn (by simp only [hgdef]; rw [hu])
      (by simp only [hgdef]; linarith)
  have hin : m ≤ t₂ - t₁ := hcost t₁ t₂ ht₁₂ (by rw [D.comm]; exact hlow _ _ hg₂ hg₁)
  -- outward crossing on `[τ₀, ℓ]`
  obtain ⟨t₃, t₄, ht₃, ht₃₄, ht₄, hg₃, hg₄, -⟩ :=
    audj2_cross_times hrad hτ₀ℓ hgc.continuousOn (by simp only [hgdef]; linarith)
      (by simp only [hgdef]; rw [hv])
  have hout : m ≤ t₄ - t₃ := hcost t₃ t₄ ht₃₄ (hlow _ _ hg₃ hg₄)
  -- the geodesic segment is at least `2m`, the connector below `m/2`
  have hlen : 2 * m ≤ ℓ - τ := by linarith
  have hlt := hgeo.trans_lt hplain
  have hpos : 0 < aI / 2 := by
    by_contra hle
    push Not at hle
    rw [ENNReal.ofReal_of_nonpos hle] at hplain
    exact absurd hplain (not_lt.mpr bot_le)
  have := (ENNReal.ofReal_lt_ofReal_iff hpos).mp hlt
  linarith

end PositiveQMetric

end

#print axioms PositiveQMetric.audj2_cross_times
#print axioms PositiveQMetric.audj2_cross_times_rev
#print axioms PositiveQMetric.audj2_wl_cross
#print axioms PositiveQMetric.audj2_shell_dichotomy
#print axioms PositiveQMetric.audj2_insertion_profile_free
#print axioms PositiveQMetric.audj2_untouched_of_ball
#print axioms PositiveQMetric.audj2_c6_insertion_profile_free
#print axioms PositiveQMetric.audj2_c6_label_false
