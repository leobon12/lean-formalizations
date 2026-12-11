import PositiveQMetric.S18.O1CertF2
import PositiveQMetric.S18.C7Rev
import PositiveQMetric.S18.T18PDc3cRatio
import PositiveQMetric.S18.T18PDbClose
import PositiveQMetric.S15.BridgedCentreField
import PositiveQMetric.S18.CappedToBuffered
import PositiveQMetric.S18.T18WL

/-!
# O1-CertS, part 1: at a fixed shift the protected marks have a macroscopic scale

**What this file proves (no hypothesis beyond `0 < Q p`, a canonical `E` and its rescaling profile `c`).**
O1-Cert (finding F2, `S18/O1CertF2.lean`) proved that every cut of a Definition 13.24 certificate at a label of
radius `r = 64^(j+σ)` is a strict low-ratio pair of `D`-scale above the certificate's threshold `b = b'·c(r)`, and
that the paper's only low-ratio pairs are the protected marks at the trial radius `R = 64^j`, whose scale is
`o_P(c(r))` as `σ → ∞`. So the threshold must be chosen after the microscopic ratio (paper, 3671, 4137–4139,
4164–4166). This file proves the positive half of that repair: **once the shift `σ` is fixed, the marks are
macroscopic in label units with high probability, uniformly in the level `j` and the centre `z`.**

`o1certs_scale`: for every shift `σ ≥ 0`, every finite family of boxes (centres `u i`, radius `θb`, label units)
and every `q > 0` there is `β > 0` such that, for every level `j ∈ ℤ` and every centre `z`, outside probability `q`
every trial pair `(a, b)` of every point `x` of every box (`ρ(a − x) = 64^j`, `ρ(b − x) = 2·64^j`, both in the capped
constraint, i.e. exactly the pairs of the relaxed reverse witness `T18D1R4DistRW`) has `E`-internal distance
`≥ β · s_r(w)`, where `s_r(w) = c(r)·e^{ξ h_r(w)}` is the raw unit of the label (`r = 64^(j+σ)`, `w = z + v(j+σ)`).

Route (the paper's scaling argument, made uniform):
* a finite grid (`finite_cover_balls_of_compact` in label units, depending on `σ`, `θb` only) puts every box point
  within `ρ ≤ R/4` of a grid point `y`; a crossing of `y`'s annulus `[5R/4, 7R/4]` bounds the internal distance of
  every trial pair of `x` (deterministic, `o1certs_internal_ge_of_cross`; curves are Euclidean-continuous since `E`'s
  balls are bounded, `t18pdbc_boundedBalls`);
* Lemma 13.2's quantile at the trial scale, translated (`o1certs_cross`, from `s21sq_canonical_annulus_of_profileA`);
* (13.2) at `η = 1` (`t18pdcr_rawProfileRatio`): `c(64^j) ≥ κ_σ c(64^(j+σ))`, `κ_σ` free of `j`;
* Lemma 2.1's variance bound and Gaussian exponential moments (`exists_variance_sphereAvg_sub_le`,
  `S15.lintegral_exp_abs_sphereAvg_sub_le`): `h_R(y) − h_r(w) ≥ −M` outside a small probability, with a variance
  bound `σ log 64 + O(1)` free of `j`, `z`;
* a union bound over the grid (outer measure; no measurability of the scale event is claimed).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ## §1. Deterministic: a crossing at a nearby centre bounds the internal distance of trial pairs -/

/-- **A crossing of the annulus `[5R/4, 7R/4]` about `y` bounds the internal distance of every trial pair of
a point `x` with `ρ(x − y) ≤ R/4`**, in any constraint, for an extended metric whose topology is finer than the
Euclidean one (`Continuous A.val`): every curve from the sphere `ρ(· − x) = R` to the sphere `ρ(· − x) = 2R`
crosses `y`'s annulus. -/
theorem o1certs_internal_ge_of_cross {d : ℕ} (A : ExtMetric (Space d)) (hval : Continuous A.val)
    {x y : Space d} {R m : ℝ} (hxy : cubicalRadius (x - y) ≤ R / 4)
    (hcross : ∀ s t : Space d, cubicalRadius (s - y) = 5 / 4 * R →
      cubicalRadius (t - y) = 7 / 4 * R → ENNReal.ofReal m ≤ A (s, t))
    (U : Set (Space d)) (a b : U) (ha : cubicalRadius ((a : Space d) - x) = R)
    (hb : cubicalRadius ((b : Space d) - x) = 2 * R) :
    ENNReal.ofReal m ≤ A.internal U (a, b) := by
  have hR : 0 ≤ R := by
    have h0 : 0 ≤ cubicalRadius (x - y) := by unfold cubicalRadius; exact norm_nonneg _
    linarith
  rw [ExtMetric.internal_eq_iInf_len]
  refine le_iInf fun P => le_iInf fun s => le_iInf fun t => le_iInf fun hP =>
    le_iInf fun _ => le_iInf fun hPs => le_iInf fun hPt => ?_
  have hPc : ContinuousOn P (Icc s t) := hval.comp_continuousOn hP.2
  set f : ℝ → ℝ := fun τ => cubicalRadius (P τ - y) with hf
  have hfc : ContinuousOn f (Icc s t) :=
    continuous_cubicalRadius.comp_continuousOn (hPc.sub continuousOn_const)
  have hfs : f s ≤ 5 / 4 * R := by
    have e : f s = cubicalRadius ((a : Space d) - y) := by simp only [hf, hPs]
    rw [e]
    have := cubicalRadius_sub_le (a : Space d) x y
    linarith
  have hft : 7 / 4 * R ≤ f t := by
    have e : f t = cubicalRadius ((b : Space d) - y) := by simp only [hf, hPt]
    rw [e]
    have h1 := cubicalRadius_sub_le (b : Space d) y x
    rw [cubicalRadius_sub_comm y x] at h1
    linarith
  obtain ⟨τ₁, hτ₁, hfτ₁⟩ := intermediate_value_Icc hP.1 hfc ⟨hfs, by linarith⟩
  have hfc' : ContinuousOn f (Icc τ₁ t) := hfc.mono (Icc_subset_Icc hτ₁.1 le_rfl)
  obtain ⟨τ₂, hτ₂, hfτ₂⟩ := intermediate_value_Icc hτ₁.2 hfc' ⟨by rw [hfτ₁]; linarith, hft⟩
  have h1 := hcross (P τ₁) (P τ₂) hfτ₁ hfτ₂
  have h2 := A.le_len P hτ₂.1
  have h3 : A.len P τ₁ τ₂ ≤ A.len P s t :=
    calc A.len P τ₁ τ₂ ≤ A.len P τ₁ τ₂ + A.len P τ₂ t := le_self_add
      _ = A.len P τ₁ t := A.len_add P hτ₂.1 hτ₂.2
      _ ≤ A.len P s τ₁ + A.len P τ₁ t := le_add_self
      _ = A.len P s t := A.len_add P hτ₁.1 hτ₁.2
  exact h1.trans (h2.trans h3)

/-! ## §2. Lemma 13.2's crossing quantile at any centre and any shell ratio -/

/-- The crossing failure event at centre `w`, shell radii `a·R`, `b·R`, charge `ℓ` in the unit `s_R(w)`. -/
def o1certsCrossEvent (p : Parameters) (A : Rule p) (c : ℝ → ℝ) (w : Space p.d) (a b R ℓ : ℝ) :
    Set (Distribution p.d) :=
  {h | ¬ ∀ s t : Space p.d, cubicalRadius (s - w) = a * R → cubicalRadius (t - w) = b * R →
    ENNReal.ofReal (ℓ * i11RawUnit p c R w h) ≤ i11Metric A h (s, t)}

/-- **One translation step** (as `c7r_crossEvent_le`, general shell ratio). -/
theorem o1certs_crossEvent_le (p : Parameters) {A : Rule p} (hA : Canonical p A) (c : ℝ → ℝ)
    {w w' v : Space p.d} (hw : w' + v = w) {a b R : ℝ} (hR : 0 < R) (ℓ : ℝ) :
    i11Law p (o1certsCrossEvent p A c w a b R ℓ) ≤ i11Law p (o1certsCrossEvent p A c w' a b R ℓ) := by
  have hsub : ∀ᵐ h ∂i11Law p, h ∈ o1certsCrossEvent p A c w a b R ℓ →
      h ∈ tlShift v ⁻¹' o1certsCrossEvent p A c w' a b R ℓ := by
    filter_upwards [tl_canonical_shift p hA v, tl_ae_sphereAvg_shift p v w hR] with h hAh hu hW
    have hw' : w - v = w' := by rw [← hw, add_sub_cancel_right]
    set l := Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h 1 v) with hl
    have hl0 : 0 < l := Real.exp_pos _
    have hunit : i11RawUnit p c R w h = l * i11RawUnit p c R w' (tlShift v h) := by
      unfold i11RawUnit
      rw [hu, hw', mul_add, Real.exp_add]
      ring
    simp only [o1certsCrossEvent, mem_preimage, mem_ofPred_eq] at hW ⊢
    intro hcross
    apply hW
    intro x y hx hy
    have hx' : cubicalRadius ((x - v) - w') = a * R := by
      rw [← hw', sub_sub_sub_cancel_right]; exact hx
    have hy' : cubicalRadius ((y - v) - w') = b * R := by
      rw [← hw', sub_sub_sub_cancel_right]; exact hy
    have h1 := hcross (x - v) (y - v) hx' hy'
    have hAxy := hAh (x - v) (y - v)
    rw [sub_add_cancel, sub_add_cancel] at hAxy
    change ENNReal.ofReal (ℓ * i11RawUnit p c R w h) ≤ A h (x, y)
    rw [hAxy, hunit, show ℓ * (l * i11RawUnit p c R w' (tlShift v h)) =
      l * (ℓ * i11RawUnit p c R w' (tlShift v h)) by ring, ENNReal.ofReal_mul hl0.le]
    gcongr
    exact h1
  calc i11Law p (o1certsCrossEvent p A c w a b R ℓ)
      ≤ i11Law p (tlShift v ⁻¹' o1certsCrossEvent p A c w' a b R ℓ) := measure_mono_ae hsub
    _ ≤ (i11Law p).map (tlShift v) (o1certsCrossEvent p A c w' a b R ℓ) :=
        Measure.le_map_apply (tl_measurable_shift v).aemeasurable _
    _ = i11Law p (o1certsCrossEvent p A c w' a b R ℓ) := by rw [tl_map_shift p v]

/-- **Lemma 13.2's crossing quantile, uniform in the radius and the centre**, for any shell ratio
`0 < a < b` (from `s21sq_canonical_annulus_of_profileA` at the origin and one translation). -/
theorem o1certs_cross (p : Parameters) (hQ : 0 < Q p) {E : Rule p} (hE : Canonical p E)
    {c : ℝ → ℝ} (hc : I11RescalingProfile p E c) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ q : ℝ, 0 < q → ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ R : ℝ, 0 < R → ∀ w : Space p.d,
      i11Law p (o1certsCrossEvent p E c w a b R ℓ) ≤ ENNReal.ofReal q := by
  intro q hq
  obtain ⟨ℓ, hℓ, hq'⟩ := s21sq_canonical_annulus_of_profileA (s21sq_xferA_of_pos p hQ) hc ha hab q hq
  refine ⟨ℓ, hℓ, fun R hR w => ?_⟩
  calc i11Law p (o1certsCrossEvent p E c w a b R ℓ)
      ≤ i11Law p (o1certsCrossEvent p E c 0 a b R ℓ) :=
        o1certs_crossEvent_le p hE c (zero_add w) hR ℓ
    _ ≤ i11Law p {h | ¬ ∀ x y : Space p.d, cubicalRadius x = a * R → cubicalRadius y = b * R →
          ENNReal.ofReal (ℓ * i11RawUnit p c R 0 h) ≤ i11Metric E h (x, y)} := by
        refine measure_mono fun h hh hgood => hh ?_
        intro x y hx hy
        rw [sub_zero] at hx hy
        exact hgood x y hx hy
    _ ≤ ENNReal.ofReal q := hq' R hR

/-! ## §3. The Gaussian increment between the trial and the label scale -/

/-- **Lower tail of a sphere-average increment** from Lemma 2.1's exponential moments:
`P(h_R(y) − h_r(w) < −M) ≤ 2 e^{V/2} e^{−M}` whenever the increment's variance is `≤ V`. -/
theorem o1certs_incr_tail (p : Parameters) {R r V : ℝ} (hR : 0 < R) (hr : 0 < r) (y w : Space p.d)
    (hV : ProbabilityTheory.variance (fun h : Distribution p.d =>
      HigherDimLQGMetric.sphereAvg h R y - HigherDimLQGMetric.sphereAvg h r w) (i11Law p) ≤ V)
    (M : ℝ) :
    i11Law p {h | HigherDimLQGMetric.sphereAvg h R y - HigherDimLQGMetric.sphereAvg h r w < -M} ≤
      ENNReal.ofReal (2 * Real.exp (V / 2) * Real.exp (-M)) := by
  have hd := i11_two_le_dim p
  have hid := (i11_isNormalizedLGF_id p).1
  set X : Distribution p.d → ℝ := fun h =>
    HigherDimLQGMetric.sphereAvg h R y - HigherDimLQGMetric.sphereAvg h r w with hX
  have hmom := S15.lintegral_exp_abs_sphereAvg_sub_le hd hid hR hr zero_le_one y w (V := V) hV
  have hXm : Measurable X :=
    (HigherDimLQGMetric.measurable_sphereAvg_left R y).sub
      (HigherDimLQGMetric.measurable_sphereAvg_left r w)
  have hfm : AEMeasurable (fun h : Distribution p.d =>
      ENNReal.ofReal (Real.exp (1 * |X h|))) (i11Law p) :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (continuous_abs.measurable.comp hXm)))).aemeasurable
  have hmk := mul_meas_ge_le_lintegral₀ hfm (ENNReal.ofReal (Real.exp M))
  have hsub : {h | X h < -M} ⊆
      {h | ENNReal.ofReal (Real.exp M) ≤ ENNReal.ofReal (Real.exp (1 * |X h|))} := by
    intro h hh
    simp only [mem_ofPred_eq] at hh ⊢
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    rw [one_mul]
    have : -X h ≤ |X h| := neg_le_abs _
    linarith
  have hmom' : ∫⁻ h, ENNReal.ofReal (Real.exp (1 * |X h|)) ∂i11Law p ≤
      2 * ENNReal.ofReal (Real.exp (V * 1 ^ 2 / 2)) := hmom
  have heM : 0 < Real.exp M := Real.exp_pos M
  have key : ENNReal.ofReal (Real.exp M) * i11Law p {h | X h < -M} ≤
      2 * ENNReal.ofReal (Real.exp (V / 2)) := by
    have e : V * 1 ^ 2 / 2 = V / 2 := by ring
    rw [e] at hmom'
    exact (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans (hmk.trans hmom')
  have hne : ENNReal.ofReal (Real.exp M) ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]; exact heM
  have hnt : ENNReal.ofReal (Real.exp M) ≠ ∞ := ENNReal.ofReal_ne_top
  calc i11Law p {h | X h < -M}
      = (ENNReal.ofReal (Real.exp M))⁻¹ * (ENNReal.ofReal (Real.exp M) * i11Law p {h | X h < -M}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hne hnt, one_mul]
    _ ≤ (ENNReal.ofReal (Real.exp M))⁻¹ * (2 * ENNReal.ofReal (Real.exp (V / 2))) := by gcongr
    _ = ENNReal.ofReal (2 * Real.exp (V / 2) * Real.exp (-M)) := by
        rw [← ENNReal.ofReal_inv_of_pos heM, ← Real.exp_neg, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        ring

/-! ## §4. The scale event and the main theorem -/

/-- **The scale event at a fixed shift** (label `r = 64^(j+σ)` at the centre `w`, trial radius `R = 64^j`): every
trial pair `(a, b)` (`ρ(a − x) = R`, `ρ(b − x) = 2R`, in the capped constraint at `x`) of every point `x` of every
box `i` (centre `cen i z (j+σ)`, radius `θb·r`) has `E`-internal distance at least `β·s_r(w)`. These are exactly
the pairs carried by the relaxed reverse witness `T18D1R4DistRW` at `(x, j)`. -/
def o1certsScaleEvent (p : Parameters) (E : Rule p) (c : ℝ → ℝ) {m : ℕ}
    (cen : Fin m → Space p.d → ℤ → Space p.d) (θb β : ℝ) (σ : ℤ) (w z : Space p.d) (j : ℤ) :
    Set (Distribution p.d) :=
  {h | ∀ i : Fin m, ∀ x ∈ Metric.closedBall (cen i z (j + σ)) (θb * (64 : ℝ) ^ (j + σ)),
    ∀ a b : cappedConstraint x ((64 : ℝ) ^ j), cubicalRadius ((a : Space p.d) - x) = (64 : ℝ) ^ j →
      cubicalRadius ((b : Space p.d) - x) = 2 * (64 : ℝ) ^ j →
      ENNReal.ofReal (β * i11RawUnit p c ((64 : ℝ) ^ (j + σ)) w h) ≤
        (i11Metric E h).internal (cappedConstraint x ((64 : ℝ) ^ j)) (a, b)}

/-- The increment failure event `h_R(y) − h_r(w) < −M`. -/
def o1certsIncrEvent (p : Parameters) (R : ℝ) (y : Space p.d) (r : ℝ) (w : Space p.d) (M : ℝ) :
    Set (Distribution p.d) :=
  {h | HigherDimLQGMetric.sphereAvg h R y - HigherDimLQGMetric.sphereAvg h r w < -M}

theorem o1certs_max_log_le {x : ℝ} (hx : 0 ≤ x) : max 0 (Real.log x) ≤ x := by
  refine max_le hx ?_
  rcases hx.eq_or_lt with h | h
  · rw [← h, Real.log_zero]
  · linarith [Real.log_le_sub_one_of_pos h]

/-- **(13.2) at `η = 1`, at a fixed shift**: `κ_σ c(64^(j+σ)) ≤ c(64^j)` for every level `j`, with `κ_σ > 0`
free of `j`. -/
theorem o1certs_profile_ratio (p : Parameters) (hQ : 0 < Q p) {E : Rule p} (hE : Canonical p E)
    {c : ℝ → ℝ} (hc : I11RescalingProfile p E c) (σ : ℤ) (hσ : 0 ≤ σ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ j : ℤ, κ * c ((64 : ℝ) ^ (j + σ)) ≤ c ((64 : ℝ) ^ j) := by
  obtain ⟨C, hC1, hCr⟩ := t18pdcr_rawProfileRatio hQ hE hc 1 one_pos
  refine ⟨C⁻¹ * ((64 : ℝ) ^ σ)⁻¹ ^ (p.ξ.1 * Q p + 1),
    mul_pos (inv_pos.2 (by linarith)) (by positivity), fun j => ?_⟩
  have hR : (0 : ℝ) < (64 : ℝ) ^ j := zpow_pos (by norm_num) j
  have hr : (0 : ℝ) < (64 : ℝ) ^ (j + σ) := zpow_pos (by norm_num) _
  have hsplit : (64 : ℝ) ^ (j + σ) = (64 : ℝ) ^ j * (64 : ℝ) ^ σ := zpow_add₀ (by norm_num) j σ
  have hle : (64 : ℝ) ^ j ≤ (64 : ℝ) ^ (j + σ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h := (hCr _ _ hR hle).1
  have hratio : (64 : ℝ) ^ j / (64 : ℝ) ^ (j + σ) = ((64 : ℝ) ^ σ)⁻¹ := by
    rw [hsplit, div_mul_eq_div_div, div_self hR.ne', one_div]
  rw [hratio] at h
  have hcr := (hc _ hr).1
  rwa [le_div_iff₀ hcr] at h

/-- A finite grid of the ball `closedBall 0 θb` at mesh `e` (compactness). -/
theorem o1certs_grid {d : ℕ} (θb e : ℝ) (he : 0 < e) :
    ∃ G : Finset (Space d), (∀ g ∈ G, ‖g‖ ≤ θb) ∧
      ∀ x ∈ Metric.closedBall (0 : Space d) θb, ∃ g ∈ G, ‖x - g‖ < e := by
  obtain ⟨t, hts, htf, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : Space d) θb) he
  refine ⟨htf.toFinset, fun g hg => ?_, fun x hx => ?_⟩
  · have := hts ((Set.Finite.mem_toFinset htf).mp hg)
    rwa [mem_closedBall_zero_iff] at this
  · obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.mp (hcov hx)
    exact ⟨g, (Set.Finite.mem_toFinset htf).mpr hg, by rwa [Metric.mem_ball, dist_eq_norm] at hxg⟩

/-- **O1-CertS, the scale lemma: at a fixed shift the protected marks are macroscopic in label units, uniformly
in the level and the centre.** For every shift `σ ≥ 0`, boxes `u`, radius `θb` and `q > 0` there is `β > 0` such
that for every level `j` and every centre `z`, outside probability `q`, every trial pair of every box point has
`E`-internal distance `≥ β·s_r(w)` (`r = 64^(j+σ)`, `w = z + v(j+σ)`, the C7 placement `o1placedCen v u`). -/
theorem o1certs_scale (p : Parameters) (hQ : 0 < Q p) {E : Rule p} (hE : Canonical p E)
    {c : ℝ → ℝ} (hc : I11RescalingProfile p E c) (v : ℤ → Space p.d) {m : ℕ}
    (u : Fin m → Space p.d) (θb : ℝ) (σ : ℤ) (hσ : 0 ≤ σ) {q : ℝ} (hq : 0 < q) :
    ∃ β : ℝ, 0 < β ∧ ∀ (j : ℤ) (z : Space p.d),
      i11Law p (o1certsScaleEvent p E c (o1placedCen v u) θb β σ (z + v (j + σ)) z j)ᶜ ≤
        ENNReal.ofReal q := by
  have hd := i11_two_le_dim p
  have hξ : 0 < p.ξ.1 := p.ξ.2
  -- the grid, in label units (depends on `σ`, `θb` only)
  have he : (0 : ℝ) < (64 : ℝ) ^ (-σ) / 4 := by positivity
  obtain ⟨G, hGn, hGc⟩ := o1certs_grid (d := p.d) θb _ he
  set I : Finset (Fin m × Space p.d) := Finset.univ ×ˢ G with hI
  set n : ℝ := (I.card : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set q' : ℝ := q / (2 * (n + 1)) with hq'
  have hq'0 : 0 < q' := div_pos hq (by positivity)
  -- the crossing charge at failure `q'` (Lemma 13.2, annulus `[5/4, 7/4]`)
  obtain ⟨ℓ, hℓ, hcross⟩ := o1certs_cross p hQ hE hc (a := 5 / 4) (b := 7 / 4) (by norm_num)
    (by norm_num) q' hq'0
  -- the variance bound and the increment level
  obtain ⟨Kv, hKv⟩ := HigherDimLQGMetric.exists_variance_sphereAvg_sub_le hd
  set Bu : ℝ := (∑ i, ‖u i‖) + |θb| with hBu
  set V : ℝ := Real.log ((64 : ℝ) ^ σ) + 2 * Bu + Kv with hV
  set M : ℝ := V / 2 + Real.log (2 / q') with hM
  have hMq : 2 * Real.exp (V / 2) * Real.exp (-M) = q' := by
    have h1 : Real.exp (-M) = (Real.exp (V / 2))⁻¹ * (q' / 2) := by
      rw [hM, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log (by positivity),
        inv_div]
    rw [h1, ← mul_assoc, mul_assoc 2, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
    ring
  -- the profile ratio
  obtain ⟨κ, hκ, hκr⟩ := o1certs_profile_ratio p hQ hE hc σ hσ
  refine ⟨ℓ * κ * Real.exp (-(p.ξ.1 * M)), by positivity, fun j z => ?_⟩
  set R : ℝ := (64 : ℝ) ^ j with hRdef
  set r : ℝ := (64 : ℝ) ^ (j + σ) with hrdef
  set w : Space p.d := z + v (j + σ) with hw
  have hR : 0 < R := zpow_pos (by norm_num) j
  have hr : 0 < r := zpow_pos (by norm_num) _
  have hsplit : r = R * (64 : ℝ) ^ σ := zpow_add₀ (by norm_num) j σ
  have h64σ : 0 < (64 : ℝ) ^ σ := zpow_pos (by norm_num) σ
  have hrR : r * (64 : ℝ) ^ (-σ) = R := by
    rw [hsplit, zpow_neg, mul_assoc, mul_inv_cancel₀ h64σ.ne', mul_one]
  have hRr : R ≤ r := by
    rw [hsplit]; exact le_mul_of_one_le_right hR.le (one_le_zpow₀ (by norm_num) hσ)
  let y : Fin m × Space p.d → Space p.d := fun ig => w + r • (u ig.1 + ig.2)
  have hB1 : ∀ ig, i11Law p (o1certsCrossEvent p E c (y ig) (5 / 4) (7 / 4) R ℓ) ≤
      ENNReal.ofReal q' := fun ig => hcross R hR (y ig)
  have hB2 : ∀ ig ∈ I, i11Law p (o1certsIncrEvent p R (y ig) r w M) ≤ ENNReal.ofReal q' := by
    intro ig hig
    have hgG : ig.2 ∈ G := (Finset.mem_product.mp hig).2
    have hVar : ProbabilityTheory.variance (fun h : Distribution p.d =>
        HigherDimLQGMetric.sphereAvg h R (y ig) - HigherDimLQGMetric.sphereAvg h r w) (i11Law p) ≤ V := by
      have h1 := (hKv (i11_isNormalizedLGF_id p).1 hR hr (y ig) w).1 hRr
      refine h1.trans ?_
      have hyw : ‖y ig - w‖ / r = ‖u ig.1 + ig.2‖ := by
        have e : y ig - w = r • (u ig.1 + ig.2) := by simp only [y, add_sub_cancel_left]
        rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_div_assoc, mul_div_cancel₀ _ hr.ne']
      have hlog : Real.log (r / R) = Real.log ((64 : ℝ) ^ σ) := by
        rw [hsplit, mul_div_cancel_left₀ _ hR.ne']
      have hbu : ‖u ig.1 + ig.2‖ ≤ Bu := by
        have h2 : ‖u ig.1‖ ≤ ∑ i, ‖u i‖ :=
          Finset.single_le_sum (fun i _ => norm_nonneg (u i)) (Finset.mem_univ ig.1)
        have h3 : ‖ig.2‖ ≤ |θb| := (hGn _ hgG).trans (le_abs_self θb)
        have h4 := norm_add_le (u ig.1) ig.2
        rw [hBu]; linarith
      rw [hyw, hlog, hV]
      have := o1certs_max_log_le (norm_nonneg (u ig.1 + ig.2))
      linarith
    have := o1certs_incr_tail p hR hr (y ig) w hVar M
    rwa [hMq] at this
  have hN0 : i11Law p {h | ¬ MetricBallsBoundedInput (E h).toExtMetric} = 0 :=
    ae_iff.mp (t18pdbc_boundedBalls p hQ E hE)
  -- the inclusion
  have hincl : (o1certsScaleEvent p E c (o1placedCen v u) θb (ℓ * κ * Real.exp (-(p.ξ.1 * M))) σ w
      z j)ᶜ ⊆ {h | ¬ MetricBallsBoundedInput (E h).toExtMetric} ∪
        ⋃ ig ∈ I, (o1certsCrossEvent p E c (y ig) (5 / 4) (7 / 4) R ℓ ∪
          o1certsIncrEvent p R (y ig) r w M) := by
    intro h hh
    by_contra hnot
    have hBB : MetricBallsBoundedInput (E h).toExtMetric := by
      by_contra hc'; exact hnot (Or.inl hc')
    have hnB : ∀ ig ∈ I, h ∉ o1certsCrossEvent p E c (y ig) (5 / 4) (7 / 4) R ℓ ∧
        h ∉ o1certsIncrEvent p R (y ig) r w M := fun ig hig =>
      ⟨fun h1 => hnot (Or.inr (mem_iUnion₂.mpr ⟨ig, hig, Or.inl h1⟩)),
        fun h2 => hnot (Or.inr (mem_iUnion₂.mpr ⟨ig, hig, Or.inr h2⟩))⟩
    apply hh
    intro i x hx a b ha hb
    have hcen : o1placedCen v u i z (j + σ) = w + r • u i := rfl
    rw [hcen, Metric.mem_closedBall, dist_eq_norm] at hx
    set g₀ : Space p.d := r⁻¹ • (x - (w + r • u i)) with hg₀
    have hg₀n : g₀ ∈ Metric.closedBall (0 : Space p.d) θb := by
      rw [mem_closedBall_zero_iff, hg₀, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
      rw [inv_mul_le_iff₀ hr]; linarith
    obtain ⟨g, hgG, hgg⟩ := hGc g₀ hg₀n
    have hig : (i, g) ∈ I := Finset.mem_product.mpr ⟨Finset.mem_univ _, hgG⟩
    obtain ⟨hn1, hn2⟩ := hnB (i, g) hig
    -- the grid point is within `R/4`
    have hxy : cubicalRadius (x - y (i, g)) ≤ R / 4 := by
      have e : x - y (i, g) = r • (g₀ - g) := by
        have h1 : r • g₀ = x - (w + r • u i) := by rw [hg₀, smul_inv_smul₀ hr.ne']
        simp only [y]
        rw [smul_sub, h1, smul_add]; abel
      refine (cubicalRadius_le_norm _).trans ?_
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      have : r * ‖g₀ - g‖ < r * ((64 : ℝ) ^ (-σ) / 4) := mul_lt_mul_of_pos_left hgg hr
      have e2 : r * ((64 : ℝ) ^ (-σ) / 4) = R / 4 := by rw [← mul_div_assoc, hrR]
      linarith
    -- the crossing at the grid point
    have hcy : ∀ s t : Space p.d, cubicalRadius (s - y (i, g)) = 5 / 4 * R →
        cubicalRadius (t - y (i, g)) = 7 / 4 * R →
        ENNReal.ofReal (ℓ * i11RawUnit p c R (y (i, g)) h) ≤ i11Metric E h (s, t) := by
      by_contra hcy; exact hn1 hcy
    have hval : Continuous (i11Metric E h).val := t18wl_continuous_val_of_mbb (E h) hBB
    have hint := o1certs_internal_ge_of_cross (i11Metric E h) hval hxy hcy
      (cappedConstraint x R) a b ha hb
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hint
    -- the unit comparison
    have hinc : -M ≤ HigherDimLQGMetric.sphereAvg h R (y (i, g)) -
        HigherDimLQGMetric.sphereAvg h r w := by
      by_contra hlt; exact hn2 (lt_of_not_ge hlt)
    have e1 : Real.exp (-(p.ξ.1 * M)) * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r w) ≤
        Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h R (y (i, g))) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left hinc hξ.le
      linarith
    have hcr : 0 < c r := (hc r hr).1
    unfold i11RawUnit
    calc ℓ * κ * Real.exp (-(p.ξ.1 * M)) * (c r * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r w))
        = ℓ * ((κ * c r) * (Real.exp (-(p.ξ.1 * M)) *
            Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r w))) := by ring
      _ ≤ ℓ * (c R * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h R (y (i, g)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (hκr j) e1 (by positivity) ?_) hℓ.le
          exact (hc R hR).1.le
  calc i11Law p (o1certsScaleEvent p E c (o1placedCen v u) θb (ℓ * κ * Real.exp (-(p.ξ.1 * M))) σ w
        z j)ᶜ
      ≤ i11Law p ({h | ¬ MetricBallsBoundedInput (E h).toExtMetric} ∪
          ⋃ ig ∈ I, (o1certsCrossEvent p E c (y ig) (5 / 4) (7 / 4) R ℓ ∪
            o1certsIncrEvent p R (y ig) r w M)) := measure_mono hincl
    _ ≤ i11Law p {h | ¬ MetricBallsBoundedInput (E h).toExtMetric} +
          i11Law p (⋃ ig ∈ I, (o1certsCrossEvent p E c (y ig) (5 / 4) (7 / 4) R ℓ ∪
            o1certsIncrEvent p R (y ig) r w M)) := measure_union_le _ _
    _ ≤ 0 + ∑ ig ∈ I, (ENNReal.ofReal q' + ENNReal.ofReal q') := by
        rw [hN0]
        gcongr
        refine (measure_biUnion_finset_le I _).trans (Finset.sum_le_sum fun ig hig => ?_)
        exact (measure_union_le _ _).trans (add_le_add (hB1 ig) (hB2 ig hig))
    _ = ENNReal.ofReal (n * (q' + q')) := by
        rw [zero_add, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_add hq'0.le hq'0.le, hn,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal q := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e : n * (q' + q') = q * (n / (n + 1)) := by
          rw [hq']; field_simp; ring
        rw [e]
        have : n / (n + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        nlinarith

end PositiveQMetric
