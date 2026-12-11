import PositiveQMetric.S20.S20cObstacle
import PositiveQMetric.S20.GeodesicCodes
import PositiveQMetric.S20.FixedDataBridges
import PositiveQMetric.S08.BandGeometry
import PositiveQMetric.S20.S20ChainSample
import PositiveQMetric.S11.CompactPaths
import LQGMetric.Metric.Geodesic

/-!
# S20c-Obstacle: the code event from the moduli event (Lemma 13.39, piece 1)

Paper: Lemma 13.39's proof, pp. 89–90, text 4720–4746 (SV-20.3). Packet S20c-Obstacle; see
`planning/reports/S20c-Obstacle.md`.

`S20cObstacle.lean` reduces `S20cObstacleClassInput` to `S20cCodeEventInput` (every relevant
geodesic piece is covered by a code of the window fibre, with probability `≥ 1-ε` on a
completed-local event). This file proves `S20cCodeEventInput` from the *moduli event*
`S20cModuliEventInput`: on a completed-local event of probability `≥ 1-ε`, deterministic constants
`A, M, α, β, c₁, c₂` bound, for every relevant geodesic piece,

* the span between its first and last visit to the collector `{r ≤ 3}` (Lemma 13.37's span cap),
* the second modulus of (13.34) on the occupation shell `{9/8 ≤ r ≤ 23/8}`,

the inverse Hölder bound `‖x - y‖ ≤ M E(x,y)^α` holds on the closed annulus `{1 ≤ r ≤ 4}`, and
the crossing distances of the sphere pairs `(3, 2)` and `(2, 3/2)` are at least `c₁`, `c₂`
("local lower shell bounds"). Here `r` is the sup-norm radius `s20Rad`. The first modulus of
(13.34) in the collapsed annulus follows from the inverse Hölder bound along the geodesic piece
(`s20c_quotient_holder`).

The deterministic construction is SV-20.3's: the first-to-last collector span of the piece is
parametrized by arclength (`lengthParam`, Euclidean-continuous by bounded balls), its quotient
code is extended by its terminal value, which lies on `{r = 3}` where the cutoff vanishes, two
crossing times of the middle sphere `{r = 2}` of the port band `{7/4 ≤ r ≤ 9/4}` carry the
windows, and the windows pass PR-SV-20's internal speed test along the piece itself. The
routing region is the open connected shell `{3/2 < r < 5/2}` and the trace buffer is
`{5/4 ≤ r ≤ 11/4}`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal
open LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

variable {d : ℕ}

/-! ### Radii -/

theorem s20c_abs_rad_sub_le (x y : Space d) : |s20Rad x - s20Rad y| ≤ dist x y := by
  have h1 := abs_norm_sub_norm_le (WithLp.ofLp x) (WithLp.ofLp y)
  have h2 : ‖WithLp.ofLp x - WithLp.ofLp y‖ ≤ dist x y := by
    rw [← WithLp.ofLp_sub]
    refine (pi_norm_le_iff_of_nonneg dist_nonneg).mpr fun i => ?_
    have := s20_coord_le_dist x y i
    simpa [Real.norm_eq_abs] using this
  exact h1.trans h2

theorem s20c_rad_le_add_dist (x y : Space d) : s20Rad x ≤ s20Rad y + dist x y := by
  have := (abs_le.mp (s20c_abs_rad_sub_le x y)).2
  linarith

/-- The closed sup-norm shell `{a ≤ r ≤ b}`. -/
def s20cShell (d : ℕ) (a b : ℝ) : Set (Space d) := {x | a ≤ s20Rad x ∧ s20Rad x ≤ b}

theorem isCompact_s20cShell (a b : ℝ) : IsCompact (s20cShell d a b) :=
  (s20_isCompact_radLe b).of_isClosed_subset
    ((isClosed_le continuous_const (continuous_s20Rad d)).inter
      (isClosed_le (continuous_s20Rad d) continuous_const)) (fun _ hx => hx.2)

theorem s20cShell_subset_annulus {a b : ℝ} (ha : 1 < a) (hb : b < 4) :
    s20cShell d a b ⊆ s20Annulus d := fun _ hx =>
  ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 hb⟩

theorem s20c_compl_annulus_nonempty (d : ℕ) : ((s20Annulus d)ᶜ).Nonempty :=
  ⟨0, zero_notMem_s20Annulus d⟩

/-- A point at sup-radius in `[1+δ, 4-δ]` is at distance `≥ δ` from the complement of the
annulus. -/
theorem s20c_le_infDist_compl {x : Space d} {δ : ℝ} (h1 : 1 + δ ≤ s20Rad x)
    (h2 : s20Rad x ≤ 4 - δ) : δ ≤ infDist x (s20Annulus d)ᶜ := by
  rw [le_infDist (s20c_compl_annulus_nonempty d)]
  intro y hy
  have hr := s20c_abs_rad_sub_le x y
  simp only [s20Annulus, mem_compl_iff, mem_ofPred_eq, not_and_or, not_lt] at hy
  change 1 ≥ s20Rad y ∨ s20Rad y ≥ 4 at hy
  rcases hy with hy | hy
  · have := (abs_le.mp hr).2; linarith
  · have := (abs_le.mp hr).1; linarith

theorem s20c_quotient_injOn {x y : Space d} (hx : x ∈ s20Annulus d)
    (h : annulusQuotient x = annulusQuotient y) : x = y := by
  rcases (collapseMap_eq_iff (isOpen_s20Annulus d).isClosed_compl
    (s20c_compl_annulus_nonempty d) x y).mp h with h | h
  · exact h
  · exact absurd hx h.1

/-- A point of sup-radius `ρ` with sup-norm vector. -/
theorem s20c_exists_rad (hd : 1 ≤ d) {ρ : ℝ} (hρ : 0 ≤ ρ) : ∃ x : Space d, s20Rad x = ρ := by
  refine ⟨WithLp.toLp 2 (fun _ => ρ), ?_⟩
  unfold s20Rad
  rw [WithLp.ofLp_toLp]
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [pi_norm_const, Real.norm_eq_abs, abs_of_nonneg hρ]

/-! ### The concrete geometry of SV-20.3 -/

/-- The routing region `{3/2 < r < 5/2}` (an open band). -/
abbrev s20cΩ (d : ℕ) : Set (Space d) := s08Band (3 / 2) (5 / 2)

theorem s20c_mem_Ω_iff {x : Space d} : x ∈ s20cΩ d ↔ 3 / 2 < s20Rad x ∧ s20Rad x < 5 / 2 := by
  constructor
  · rintro ⟨h1, i, hi⟩
    refine ⟨(s20ch_lt_rad_iff (by norm_num)).mpr ⟨i, hi⟩, (s20ch_rad_lt_iff (by norm_num)).mpr h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(s20ch_rad_lt_iff (by norm_num)).mp h2, (s20ch_lt_rad_iff (by norm_num)).mp h1⟩

/-- The trace buffer `K₂ = {5/4 ≤ r ≤ 11/4}`, where the cutoff is one. -/
abbrev s20cK₂ (d : ℕ) : Set (Space d) := s20cShell d (5 / 4) (11 / 4)

/-- The port band `{7/4 ≤ r ≤ 9/4}` around the middle sphere `{r = 2}`. -/
abbrev s20cKp (d : ℕ) : Set (Space d) := s20cShell d (7 / 4) (9 / 4)

/-- The occupation shell `{9/8 ≤ r ≤ 23/8}`, outside of which the cutoff vanishes. -/
abbrev s20cKocc (d : ℕ) : Set (Space d) := s20cShell d (9 / 8) (23 / 8)

/-- The cutoff `χ = (1 - 8 · dist(·, K₂))₊` on the collapsed annulus. -/
def s20cχ (d : ℕ) : C(CollapsedAnnulus d, ℝ) :=
  ⟨fun y => max 0 (1 - 8 * infDist y (annulusQuotient '' s20cK₂ d)), by
    exact continuous_const.max (continuous_const.sub
      (continuous_const.mul (continuous_infDist_pt _)))⟩

theorem s20cχ_eq_one {x : Space d} (hx : x ∈ s20cK₂ d) : s20cχ d (annulusQuotient x) = 1 := by
  change max 0 (1 - 8 * infDist (annulusQuotient x) (annulusQuotient '' s20cK₂ d)) = 1
  rw [infDist_zero_of_mem (mem_image_of_mem _ hx)]
  norm_num

theorem s20cχ_mem01 (y : CollapsedAnnulus d) : 0 ≤ s20cχ d y ∧ s20cχ d y ≤ 1 := by
  change 0 ≤ max 0 (1 - 8 * infDist y (annulusQuotient '' s20cK₂ d)) ∧
    max 0 (1 - 8 * infDist y (annulusQuotient '' s20cK₂ d)) ≤ 1
  refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
  have := infDist_nonneg (x := y) (s := annulusQuotient '' s20cK₂ d)
  linarith

theorem s20cχ_eq_zero (hd : 1 ≤ d) {x : Space d} (hx : x ∉ s20cKocc d) :
    s20cχ d (annulusQuotient x) = 0 := by
  change max 0 (1 - 8 * infDist (annulusQuotient x) (annulusQuotient '' s20cK₂ d)) = 0
  obtain ⟨z, hz⟩ := s20c_exists_rad hd (ρ := 2) (by norm_num)
  have hne : (annulusQuotient '' s20cK₂ d).Nonempty :=
    ⟨_, mem_image_of_mem _ (show z ∈ s20cK₂ d from ⟨by rw [hz]; norm_num, by rw [hz]; norm_num⟩)⟩
  have hge : (1 / 8 : ℝ) ≤ infDist (annulusQuotient x) (annulusQuotient '' s20cK₂ d) := by
    rw [le_infDist hne]
    rintro _ ⟨y, hy, rfl⟩
    rw [collapsed_annulus_dist_formula]
    refine le_min ?_ ?_
    · have hr := s20c_abs_rad_sub_le x y
      simp only [s20cKocc, s20cShell, mem_ofPred_eq, not_and_or, not_le] at hx
      rcases hx with hx | hx
      · have := (abs_le.mp hr).1; linarith [hy.1]
      · have := (abs_le.mp hr).2; linarith [hy.2]
    · have h1 := infDist_nonneg (x := x) (s := (s20Annulus d)ᶜ)
      have h2 : (1 / 4 : ℝ) ≤ infDist y (s20Annulus d)ᶜ :=
        s20c_le_infDist_compl (by linarith [hy.1]) (by linarith [hy.2])
      linarith
  refine max_eq_left ?_
  linarith

/-- The window half-width `h = min (min c₁ (c₂/2)) ((8 max M 1)⁻¹)^{1/α}`: below the crossing
bounds and with `2 max M 0 · h^α ≤ 1/4`. -/
def s20cH (c₁ c₂ M α : ℝ) : ℝ := min (min c₁ (c₂ / 2)) ((1 / (8 * max M 1)) ^ (1 / α))

/-- The class constant `max (2 max M 0) (max A 0 · 4^β)`. -/
def s20cMcls (A M β : ℝ) : ℝ := max (2 * max M 0) (max A 0 * 4 ^ β)

theorem s20cH_pos {c₁ c₂ M α : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) : 0 < s20cH c₁ c₂ M α :=
  lt_min (lt_min hc₁ (by linarith)) (Real.rpow_pos_of_pos (by positivity) _)

/-- **The data of SV-20.3's code frame** for the constants of the moduli event: span
`max A 0`, class constant `s20cMcls`, window half-width `s20cH`, separation `c₂`. -/
def s20cData (hd : 2 ≤ d) (A M α β c₁ c₂ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) : S20cCodeData d where
  A := max A 0
  M := s20cMcls A M β
  α := α
  β := β
  h := s20cH c₁ c₂ M α
  τ := c₂
  hA := le_max_right _ _
  χ := s20cχ d
  Kp := s20cKp d
  K₂ := s20cK₂ d
  Ω := s20cΩ d
  m := 1 / 8
  hKp := isCompact_s20cShell _ _
  hKpO := s20cShell_subset_annulus (by norm_num) (by norm_num)
  hK₂ := isCompact_s20cShell _ _
  hK₂O := s20cShell_subset_annulus (by norm_num) (by norm_num)
  hKpK₂ := fun _ hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  hKpΩ := fun _ hx => s20c_mem_Ω_iff.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  hΩ := isOpen_s08Band _ _
  hΩc := (isPathConnected_s08Band hd (by norm_num) (by norm_num)).isConnected
  hm := by norm_num
  hmargin := by
    rintro x ⟨z, hz, hxz⟩
    have hz' := s20c_mem_Ω_iff.mp hz
    have hr := abs_le.mp ((s20c_abs_rad_sub_le x z).trans hxz.le)
    refine ⟨fun y hy => ?_, s20c_le_infDist_compl (by linarith [hr.1]) (by linarith [hr.2])⟩
    have hr' := abs_le.mp ((s20c_abs_rad_sub_le y x).trans (mem_ball.mp hy).le)
    exact ⟨by linarith [hr'.1], by linarith [hr'.2]⟩
  hχ := fun _ hx => s20cχ_eq_one hx
  hα := hα
  hβ := hβ
  hh := s20cH_pos hc₁ hc₂
  hτ := hc₂.le

/-! ### Arclength parametrization of a geodesic span -/

/-- **Arclength parametrization** of a finite geodesic piece `J` on `[a, b]` (Euclidean-continuous
because the metric's points have Euclidean-continuous values, e.g. by bounded balls).
`σ u = len(J; [a, u])` is the arclength, `P (σ u) = J u`, and `P` has unit speed and is a
geodesic: `E(P s, P t) = |s - t|`. -/
theorem s20c_arclength (E : ExtMetric (Space d)) (hval : Continuous E.val)
    {J : ℝ → Space d} {a b Λ : ℝ} (hJ : E.IsCurve J a b) (hfin : E.len J a b ≠ ∞)
    (hΛ : (E.len J a b).toReal = Λ)
    (hgeo : ∀ u v, a ≤ u → u ≤ v → v ≤ b → E.len J u v = E (J u, J v)) :
    ∃ (P : ℝ → Space d) (σ : ℝ → ℝ), ContinuousOn P (Icc 0 Λ) ∧
      (∀ s ∈ Icc 0 Λ, ∀ t ∈ Icc 0 Λ, s ≤ t →
        E.IsCurve P s t ∧ E.len P s t = ENNReal.ofReal (t - s)) ∧
      (∀ s ∈ Icc 0 Λ, ∀ t ∈ Icc 0 Λ, E (P s, P t) = ENNReal.ofReal |s - t|) ∧
      (∀ s ∈ Icc 0 Λ, ∃ u ∈ Icc a b, σ u = s ∧ P s = J u) ∧
      (∀ u ∈ Icc a b, σ u ∈ Icc 0 Λ ∧ P (σ u) = J u) ∧
      MonotoneOn σ (Icc a b) ∧ σ a = 0 ∧ σ b = Λ := by
  subst hΛ
  have hab : a ≤ b := hJ.1
  let f : ℝ → E.Space := E.pt ∘ J
  have hL : curveLength f a b ≠ ∞ := hfin
  have hfc : ContinuousOn f (Icc a b) := hJ.2
  let Q : ℝ → E.Space := lengthParam f a b
  let σ : ℝ → ℝ := variationOnFromTo f (Icc a b) a
  have himg : σ '' Icc a b = Icc 0 (E.len J a b).toReal := variationOnFromTo_image_Icc hab hfc hL
  have hlip : LipschitzOnWith 1 Q (Icc 0 (E.len J a b).toReal) :=
    lipschitzOnWith_lengthParam hab hfc hL
  have hunit : HasUnitSpeedOn Q (Icc 0 (E.len J a b).toReal) :=
    hasUnitSpeedOn_lengthParam hab hfc hL
  have hbv : LocallyBoundedVariationOn f (Icc a b) :=
    (boundedVariationOn_of_curveLength_ne_top hL).locallyBoundedVariationOn
  have hmono : MonotoneOn σ (Icc a b) := variationOnFromTo.monotoneOn hbv ⟨le_rfl, hab⟩
  have hQσ : ∀ u ∈ Icc a b, Q (σ u) = f u := fun u hu => lengthParam_variationOnFromTo hL hu
  have hσlen : ∀ u ∈ Icc a b, σ u = (E.len J a u).toReal := by
    intro u hu
    change variationOnFromTo f (Icc a b) a u = (curveLength f a u).toReal
    rw [variationOnFromTo.eq_of_le _ _ hu.1, inter_eq_right.mpr (Icc_subset_Icc le_rfl hu.2)]
    rfl
  have hfinu : ∀ u ∈ Icc a b, E.len J a u ≠ ∞ := by
    intro u hu h
    have := E.len_add J hu.1 hu.2
    rw [h, top_add] at this
    exact hfin this.symm
  have hfinuv : ∀ u v, a ≤ u → u ≤ v → v ≤ b → E.len J u v ≠ ∞ := by
    intro u v hu huv hv h
    have := E.len_add J hu huv
    rw [h, add_top] at this
    exact hfinu v ⟨hu.trans huv, hv⟩ this.symm
  -- the geodesic property in arclength
  have hgeoσ : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v →
      E (J u, J v) = ENNReal.ofReal (σ v - σ u) := by
    intro u hu v hv huv
    rw [← hgeo u v hu.1 huv hv.2, hσlen u hu, hσlen v hv, ← E.len_add J hu.1 huv,
      ENNReal.toReal_add (hfinu u hu) (hfinuv u v hu.1 huv hv.2), add_sub_cancel_left,
      ENNReal.ofReal_toReal (hfinuv u v hu.1 huv hv.2)]
  have hpre : ∀ s ∈ Icc 0 (E.len J a b).toReal, ∃ u ∈ Icc a b, σ u = s ∧ E.val (Q s) = J u := by
    intro s hs
    rw [← himg] at hs
    obtain ⟨u, hu, rfl⟩ := hs
    exact ⟨u, hu, rfl, by rw [hQσ u hu]; rfl⟩
  refine ⟨E.val ∘ Q, σ, hval.comp_continuousOn hlip.continuousOn, ?_, ?_, hpre, ?_, hmono,
    variationOnFromTo.self f (Icc a b) a, hσlen b ⟨hab, le_rfl⟩⟩
  · intro s hs t ht hst
    refine ⟨⟨hst, hlip.continuousOn.mono (Icc_subset_Icc hs.1 ht.2)⟩, ?_⟩
    exact curveLength_of_hasUnitSpeedOn hunit hs ht
  · intro s hs t ht
    obtain ⟨u, hu, rfl, hPu⟩ := hpre s hs
    obtain ⟨v, hv, rfl, hPv⟩ := hpre t ht
    change E (E.val (Q (σ u)), E.val (Q (σ v))) = _
    rw [hPu, hPv]
    rcases le_total u v with huv | hvu
    · rw [hgeoσ u hu v hv huv, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hmono hu hv huv))]
    · rw [E.comm, hgeoσ v hv u hu hvu, abs_of_nonneg (sub_nonneg.mpr (hmono hv hu hvu))]
  · intro u hu
    refine ⟨himg ▸ mem_image_of_mem σ hu, ?_⟩
    change E.val (Q (σ u)) = J u
    rw [hQσ u hu]
    rfl

/-! ### Crossing times of the middle sphere -/

/-- The two crossing times (SV-20.3) for a unit-speed geodesic on `[0, L]` from the collector
sphere `{r = 3}` through `{r ≤ 3/2}` back to `{r = 3}`: the middle sphere `{r = 2}` is crossed at
`tm ≤ t ≤ tp` with `c₁ ≤ tm`, `tp + c₁ ≤ L`, `tm + c₂ ≤ t`, `t + c₂ ≤ tp`, where `c₁`, `c₂` are the
crossing lower bounds of the sphere pairs `(3, 2)` and `(2, 3/2)`. -/
theorem s20c_crossing_times {E : ExtMetric (Space d)} {P : ℝ → Space d} {L c₁ c₂ t : ℝ}
    (hPc : ContinuousOn P (Icc 0 L))
    (hspeedE : ∀ i ∈ Icc 0 L, ∀ j ∈ Icc 0 L, E (P i, P j) = ENNReal.ofReal |i - j|)
    (h0 : s20Rad (P 0) = 3) (hL : s20Rad (P L) = 3) (ht : t ∈ Icc 0 L)
    (hin : s20Rad (P t) ≤ 3 / 2)
    (hc₁ : ∀ x y, s20Rad x = 3 → s20Rad y = 2 → ENNReal.ofReal c₁ ≤ E (x, y))
    (hc₂ : ∀ x y, s20Rad x = 2 → s20Rad y = 3 / 2 → ENNReal.ofReal c₂ ≤ E (x, y)) :
    ∃ tm tp : ℝ, s20Rad (P tm) = 2 ∧ s20Rad (P tp) = 2 ∧ c₁ ≤ tm ∧ tp + c₁ ≤ L ∧
      tm + c₂ ≤ t ∧ t + c₂ ≤ tp := by
  have hg : ContinuousOn (fun s => s20Rad (P s)) (Icc 0 L) :=
    (continuous_s20Rad d).comp_continuousOn hPc
  have hgap : ∀ {a b : ℝ}, a ∈ Icc 0 L → b ∈ Icc 0 L → ∀ {c : ℝ},
      ENNReal.ofReal c ≤ E (P a, P b) → c ≤ |a - b| := fun ha hb c h => by
    rw [hspeedE _ ha _ hb] at h
    exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp h
  have hI : ∀ {x : ℝ}, 0 ≤ x → x ≤ L → x ∈ Icc 0 L := fun h1 h2 => ⟨h1, h2⟩
  obtain ⟨tm, htm, hgtm⟩ := intermediate_value_Icc' ht.1 (hg.mono (Icc_subset_Icc le_rfl ht.2))
    (show (2 : ℝ) ∈ Icc (s20Rad (P t)) (s20Rad (P 0)) from ⟨by linarith, by linarith⟩)
  simp only at hgtm
  obtain ⟨s', hs', hgs'⟩ := intermediate_value_Icc' htm.2
    (hg.mono (Icc_subset_Icc htm.1 ht.2))
    (show (3 / 2 : ℝ) ∈ Icc (s20Rad (P t)) (s20Rad (P tm)) from ⟨hin, by linarith⟩)
  simp only at hgs'
  obtain ⟨tp, htp, hgtp⟩ := intermediate_value_Icc ht.2 (hg.mono (Icc_subset_Icc ht.1 le_rfl))
    (show (2 : ℝ) ∈ Icc (s20Rad (P t)) (s20Rad (P L)) from ⟨by linarith, by linarith⟩)
  simp only at hgtp
  obtain ⟨s'', hs'', hgs''⟩ := intermediate_value_Icc htp.1
    (hg.mono (Icc_subset_Icc ht.1 htp.2))
    (show (3 / 2 : ℝ) ∈ Icc (s20Rad (P t)) (s20Rad (P tp)) from ⟨hin, by linarith⟩)
  simp only at hgs''
  have hL0 : 0 ≤ L := ht.1.trans ht.2
  have e1 := hgap (hI le_rfl hL0) (hI htm.1 (htm.2.trans ht.2)) (hc₁ _ _ h0 hgtm)
  have e2 := hgap (hI htm.1 (htm.2.trans ht.2)) (hI (htm.1.trans hs'.1) (hs'.2.trans ht.2))
    (hc₂ _ _ hgtm hgs')
  have e3 := hgap (hI hL0 le_rfl) (hI (ht.1.trans htp.1) htp.2) (hc₁ _ _ hL hgtp)
  have e4 := hgap (hI (ht.1.trans htp.1) htp.2) (hI (ht.1.trans hs''.1) (hs''.2.trans htp.2))
    (hc₂ _ _ hgtp hgs'')
  rw [abs_sub_comm, abs_of_nonneg (by linarith [htm.1])] at e1
  rw [abs_sub_comm, abs_of_nonneg (by linarith [hs'.1])] at e2
  rw [abs_of_nonneg (by linarith [htp.2])] at e3
  rw [abs_of_nonneg (by linarith [hs''.2])] at e4
  exact ⟨tm, tp, hgtm, hgtp, by linarith, by linarith, by linarith [hs'.2],
    by linarith [hs''.1]⟩

/-! ### The quotient code of a span lies in the class -/

/-- `s20_geoCode_mem_obstacleClass` for a span whose terminal point lies *inside* the annulus but
outside the occupation set `K₃` (where the cutoff vanishes), with the first modulus stated in the
collapsed annulus. -/
theorem s20c_code_mem_class {A T M M₁ M₂ a β h τ m : ℝ} (hA : 0 ≤ A) (hT : 0 ≤ T) (hTA : T ≤ A)
    (ha : 0 < a) (hβ : 0 < β) (hm : 0 < m) (hh : 0 ≤ h) (hτ : 0 ≤ τ)
    (hM₁0 : 0 ≤ M₁) (hM₁ : M₁ ≤ M) (hM₂ : M₂ ≤ M) (hM₂0 : 0 ≤ M₂) (hMA : A ≤ M * (2 * m) ^ β)
    {P : ℝ → Space d} (hP : ContinuousOn P (Icc 0 T)) {K₃ Kp : Set (Space d)}
    (hPT : P T ∉ K₃) (hmargin : ∀ x ∈ K₃, m ≤ infDist x (s20Annulus d)ᶜ)
    (χ : C(CollapsedAnnulus d, ℝ)) (hχ01 : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1)
    (hχsupp : ∀ x, x ∉ K₃ → χ (annulusQuotient x) = 0)
    (hhold : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      dist (annulusQuotient (P s)) (annulusQuotient (P t)) ≤ M₁ * |s - t| ^ a)
    (hspan : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, P s ∈ K₃ → P t ∈ K₃ →
      |s - t| ≤ M₂ * dist (P s) (P t) ^ β)
    {tm tp : ℝ} (htm : h ≤ tm) (htp : tp + h ≤ T) (hsep : tm + h + τ ≤ tp - h)
    (hwm : ∀ u ∈ Icc (-1 : ℝ) 1, P (tm + h * u) ∈ Kp)
    (hwp : ∀ u ∈ Icc (-1 : ℝ) 1, P (tp + h * u) ∈ Kp) :
    ((s20GeoCode (A := A) P hP hT, tm, tp) : ObstacleCode A (CollapsedAnnulus d)) ∈
      obstacleClass A M a β h τ hA χ (annulusPort Kp) := by
  have hM0 : 0 ≤ M := hM₂0.trans hM₂
  have hmin : ∀ s : Icc (0 : ℝ) A, min (s : ℝ) T ∈ Icc 0 T :=
    fun s => ⟨le_min s.2.1 hT, min_le_right _ _⟩
  have hminabs : ∀ s t : ℝ, |min s T - min t T| ≤ |s - t| := fun s t => by
    have := abs_min_sub_min_le_max s T t T
    rwa [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- the first modulus
    intro s t
    rw [s20GeoCode_apply, s20GeoCode_apply, Subtype.dist_eq, Real.dist_eq]
    calc dist (annulusQuotient (P (min (s : ℝ) T))) (annulusQuotient (P (min (t : ℝ) T)))
        ≤ M₁ * |min (s : ℝ) T - min (t : ℝ) T| ^ a := hhold _ (hmin s) _ (hmin t)
      _ ≤ M₁ * |(s : ℝ) - t| ^ a := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) (hminabs _ _) ha.le) hM₁0
      _ ≤ M * |(s : ℝ) - t| ^ a :=
          mul_le_mul_of_nonneg_right hM₁ (Real.rpow_nonneg (abs_nonneg _) _)
  · -- the second modulus
    intro s t
    rw [s20GeoCode_apply, s20GeoCode_apply, Subtype.dist_eq, Real.dist_eq]
    have hRHS : 0 ≤ M * dist (annulusQuotient (P (min (s : ℝ) T)))
        (annulusQuotient (P (min (t : ℝ) T))) ^ β :=
      mul_nonneg hM0 (Real.rpow_nonneg dist_nonneg _)
    by_cases hs : P (min (s : ℝ) T) ∈ K₃
    swap
    · rw [hχsupp _ hs, zero_mul, zero_mul]; exact hRHS
    by_cases ht : P (min (t : ℝ) T) ∈ K₃
    swap
    · rw [hχsupp _ ht, mul_zero, zero_mul]; exact hRHS
    have hsT : (s : ℝ) < T := by
      by_contra hge
      push Not at hge
      rw [min_eq_right hge] at hs
      exact hPT hs
    have htT : (t : ℝ) < T := by
      by_contra hge
      push Not at hge
      rw [min_eq_right hge] at ht
      exact hPT ht
    rw [min_eq_left hsT.le] at hs ⊢
    rw [min_eq_left htT.le] at ht ⊢
    have hχχ : χ (annulusQuotient (P s)) * χ (annulusQuotient (P t)) ≤ 1 := by
      have h1 := hχ01 (annulusQuotient (P s))
      have h2 := hχ01 (annulusQuotient (P t))
      nlinarith
    have hsI : (s : ℝ) ∈ Icc 0 T := ⟨s.2.1, hsT.le⟩
    have htI : (t : ℝ) ∈ Icc 0 T := ⟨t.2.1, htT.le⟩
    have hst : |(s : ℝ) - t| ≤ M * dist (annulusQuotient (P s)) (annulusQuotient (P t)) ^ β := by
      rw [collapsed_annulus_dist_formula]
      have hms := hmargin _ hs
      have hmt := hmargin _ ht
      rcases le_or_gt (dist (P s) (P t)) (2 * m) with hle | hgt
      · rw [min_eq_left (by linarith)]
        exact (hspan _ hsI _ htI hs ht).trans
          (mul_le_mul_of_nonneg_right hM₂ (Real.rpow_nonneg dist_nonneg _))
      · have hge : 2 * m ≤ min (dist (P s) (P t)) (infDist (P s) (s20Annulus d)ᶜ +
            infDist (P t) (s20Annulus d)ᶜ) := le_min hgt.le (by linarith)
        have hpow : (2 * m) ^ β ≤ (min (dist (P s) (P t)) (infDist (P s) (s20Annulus d)ᶜ +
            infDist (P t) (s20Annulus d)ᶜ)) ^ β :=
          Real.rpow_le_rpow (by positivity) hge hβ.le
        have habs : |(s : ℝ) - t| ≤ A := by
          rw [abs_le]
          constructor <;> linarith [s.2.1, s.2.2, t.2.1, t.2.2]
        calc |(s : ℝ) - t| ≤ A := habs
          _ ≤ M * (2 * m) ^ β := hMA
          _ ≤ _ := mul_le_mul_of_nonneg_left hpow hM0
    calc χ (annulusQuotient (P s)) * χ (annulusQuotient (P t)) * |(s : ℝ) - t|
        ≤ 1 * |(s : ℝ) - t| := mul_le_mul_of_nonneg_right hχχ (abs_nonneg _)
      _ = |(s : ℝ) - t| := one_mul _
      _ ≤ _ := hst
  · intro i
    cases i
    · simp only [obstacleCenter, Bool.false_eq_true, ↓reduceIte]
      exact ⟨htm, by linarith⟩
    · simp only [obstacleCenter, ↓reduceIte]
      exact ⟨by linarith, by linarith⟩
  · simp only [obstacleCenter, Bool.false_eq_true, ↓reduceIte]
    exact hsep
  · intro i u
    have hu := u.property
    have hlo := mul_le_mul_of_nonneg_left hu.1 hh
    have hhi := mul_le_mul_of_nonneg_left hu.2 hh
    simp only [mul_neg, mul_one] at hlo hhi
    have key : ∀ c : ℝ, h ≤ c → c + h ≤ T → (∀ u ∈ Icc (-1 : ℝ) 1, P (c + h * u) ∈ Kp) →
        IccExtend hA (s20GeoCode (A := A) P hP hT) (c + h * (u : ℝ)) ∈ annulusPort Kp := by
      intro c hc1 hc2 hw
      have hmem : c + h * (u : ℝ) ∈ Icc (0 : ℝ) A := ⟨by linarith, by linarith⟩
      rw [IccExtend_of_mem hA _ hmem, s20GeoCode_apply]
      simp only
      rw [min_eq_left (by linarith)]
      exact ⟨⟨P (c + h * (u : ℝ)), hw u u.property⟩, rfl⟩
    cases i
    · exact key tm htm (by linarith) hwm
    · exact key tp (by linarith) htp hwp

/-! ### Windows, lifts and port curves -/

/-- A point within quotient distance `1/4` of the middle sphere `{r = 2}` lies in the port band. -/
theorem s20c_mem_Kp_of_near {x y : Space d} (hy : s20Rad y = 2)
    (hxy : dist (annulusQuotient x) (annulusQuotient y) ≤ 1 / 4) : x ∈ s20cKp d := by
  rw [collapsed_annulus_dist_formula] at hxy
  have hiy : (1 : ℝ) ≤ infDist y (s20Annulus d)ᶜ :=
    s20c_le_infDist_compl (by rw [hy]; norm_num) (by rw [hy]; norm_num)
  have hix := infDist_nonneg (x := x) (s := (s20Annulus d)ᶜ)
  have hd : dist x y ≤ 1 / 4 := by
    rcases min_choice (dist x y) (infDist x (s20Annulus d)ᶜ + infDist y (s20Annulus d)ᶜ) with
      h | h
    · rw [h] at hxy; exact hxy
    · rw [h] at hxy; linarith
  have := abs_le.mp ((s20c_abs_rad_sub_le x y).trans hd)
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem s20c_portLift_eq {K : Set (Space d)} (hK : IsCompact K) (hKO : K ⊆ s20Annulus d)
    (y : annulusPort K) {z : Space d} (hz : z ∈ K)
    (hy : (y : CollapsedAnnulus d) = annulusQuotient z) :
    annulusPortLift hK hKO y = ⟨z, hKO hz⟩ := by
  have : y = ⟨annulusQuotient ((⟨z, hz⟩ : K) : Space d), ⟨⟨z, hz⟩, rfl⟩⟩ := Subtype.ext hy
  apply Subtype.ext
  rw [this, annulusPortLift_quotient]

/-- The window curve of a span code at affine time `s` is the quotient of the span at time
`center + h s`. -/
theorem s20c_portCurve_val {A T M a β h τ : ℝ} {hA : 0 ≤ A} {χ : C(CollapsedAnnulus d, ℝ)}
    {B : Set (CollapsedAnnulus d)} {P : ℝ → Space d} (hP : ContinuousOn P (Icc 0 T)) (hT : 0 ≤ T)
    {tm tp : ℝ}
    (hc : ((s20GeoCode (A := A) P hP hT, tm, tp) : ObstacleCode A (CollapsedAnnulus d)) ∈
      obstacleClass A M a β h τ hA χ B) (hh : 0 ≤ h) (i : Bool) (s : Icc (-1 : ℝ) 1)
    (hle : obstacleCenter ((s20GeoCode (A := A) P hP hT, tm, tp) :
      ObstacleCode A (CollapsedAnnulus d)) i + h ≤ T) :
    (obstaclePortCurve (A := A) (M := M) (a := a) (β := β) (h := h) (τ := τ) (hA := hA) (χ := χ)
      (B := B) ⟨_, hc⟩ i s : CollapsedAnnulus d) =
      annulusQuotient (P (obstacleCenter ((s20GeoCode (A := A) P hP hT, tm, tp) :
        ObstacleCode A (CollapsedAnnulus d)) i + h * s)) := by
  have hs := s.property
  have hhi := mul_le_mul_of_nonneg_left hs.2 hh
  simp only [mul_one] at hhi
  change obstacleWindowEval hA h ((s20GeoCode (A := A) P hP hT, tm, tp) :
    ObstacleCode A (CollapsedAnnulus d)) i ((projIcc (-1 : ℝ) 1 (by norm_num) (s : ℝ)) : ℝ) = _
  rw [projIcc_val, obstacleClass_windowEval_eq hc hh i s, s20GeoCode_apply]
  simp only
  rw [min_eq_left (by linarith)]

/-! ### The first modulus from the inverse Hölder bound -/

theorem s20c_mem_annulus_iff {x : Space d} : x ∈ s20Annulus d ↔ 1 < s20Rad x ∧ s20Rad x < 4 :=
  Iff.rfl

/-- A curve between a point of the annulus and a point outside it meets the closed annulus
`{1 ≤ r ≤ 4}` outside the annulus. -/
theorem s20c_exists_boundary {J : ℝ → Space d} {a b : ℝ} (hab : a ≤ b)
    (hJ : ContinuousOn J (Icc a b))
    (h : (J a ∈ s20Annulus d ∧ J b ∉ s20Annulus d) ∨ (J a ∉ s20Annulus d ∧ J b ∈ s20Annulus d)) :
    ∃ w ∈ Icc a b, J w ∈ s20cShell d 1 4 ∧ J w ∉ s20Annulus d := by
  have hf : ContinuousOn (fun u => s20Rad (J u)) (Icc a b) :=
    (continuous_s20Rad d).comp_continuousOn hJ
  have hout : ∀ w, s20Rad (J w) = 1 ∨ s20Rad (J w) = 4 →
      J w ∈ s20cShell d 1 4 ∧ J w ∉ s20Annulus d := by
    intro w hw
    rw [s20c_mem_annulus_iff]
    rcases hw with hw | hw <;> rw [hw] <;> norm_num [s20cShell, hw]
  simp only [s20c_mem_annulus_iff, not_and_or, not_lt] at h
  rcases h with ⟨⟨ha1, ha4⟩, hb | hb⟩ | ⟨ha | ha, ⟨hb1, hb4⟩⟩
  · obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc' hab hf
      (show (1 : ℝ) ∈ Icc (s20Rad (J b)) (s20Rad (J a)) from ⟨hb, ha1.le⟩)
    exact ⟨w, hw, hout w (Or.inl hfw)⟩
  · obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc hab hf
      (show (4 : ℝ) ∈ Icc (s20Rad (J a)) (s20Rad (J b)) from ⟨ha4.le, hb⟩)
    exact ⟨w, hw, hout w (Or.inr hfw)⟩
  · obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc hab hf
      (show (1 : ℝ) ∈ Icc (s20Rad (J a)) (s20Rad (J b)) from ⟨ha, hb1.le⟩)
    exact ⟨w, hw, hout w (Or.inl hfw)⟩
  · obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc' hab hf
      (show (4 : ℝ) ∈ Icc (s20Rad (J b)) (s20Rad (J a)) from ⟨hb4.le, ha⟩)
    exact ⟨w, hw, hout w (Or.inr hfw)⟩

/-- **The first modulus of (13.34) along a geodesic piece** from the inverse Hölder bound
`‖x - y‖ ≤ C E(x,y)^α` on the closed annulus `{1 ≤ r ≤ 4}` (SV-14.2 / SV-13.16 on a fixed
compact): in the collapsed annulus, `d_Y(J u, J v) ≤ 2 max(C, 0) E(J u, J v)^α`. If the piece
leaves the annulus between `u` and `v`, both points are within `C E^α` of the complement through
a boundary point of the piece (the piece is a geodesic, so its sub-distances are monotone). -/
theorem s20c_quotient_holder {E : ExtMetric (Space d)} {J : ℝ → Space d} {c e C α : ℝ}
    (hα : 0 < α) (hJc : ContinuousOn J (Icc c e))
    (hfin : ∀ u v, c ≤ u → u ≤ v → v ≤ e → E (J u, J v) ≠ ∞)
    (hmono : ∀ u w v, c ≤ u → u ≤ w → w ≤ v → v ≤ e →
      E (J u, J w) ≤ E (J u, J v) ∧ E (J w, J v) ≤ E (J u, J v))
    (hinv : ∀ x ∈ s20cShell d 1 4, ∀ y ∈ s20cShell d 1 4,
      ENNReal.ofReal ‖x - y‖ ≤ ENNReal.ofReal C * E (x, y) ^ α) :
    ∀ u ∈ Icc c e, ∀ v ∈ Icc c e,
      dist (annulusQuotient (J u)) (annulusQuotient (J v)) ≤
        2 * max C 0 * (E (J u, J v)).toReal ^ α := by
  have hC : ENNReal.ofReal C = ENNReal.ofReal (max C 0) := by
    rcases le_total C 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
    · rw [max_eq_left h]
  have hreal : ∀ x ∈ s20cShell d 1 4, ∀ y ∈ s20cShell d 1 4, E (x, y) ≠ ∞ →
      ‖x - y‖ ≤ max C 0 * (E (x, y)).toReal ^ α := by
    intro x hx y hy hne
    have h := hinv x hx y hy
    rw [← ENNReal.ofReal_toReal hne, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hα.le,
      hC, ← ENNReal.ofReal_mul (le_max_right _ _)] at h
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg ENNReal.toReal_nonneg _))).mp h
  have hshell : s20Annulus d ⊆ s20cShell d 1 4 := fun x hx => ⟨hx.1.le, hx.2.le⟩
  have hB0 : ∀ u v, 0 ≤ max C 0 * (E (J u, J v)).toReal ^ α := fun u v =>
    mul_nonneg (le_max_right _ _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  -- the ordered case
  have key : ∀ u v, c ≤ u → u ≤ v → v ≤ e →
      dist (annulusQuotient (J u)) (annulusQuotient (J v)) ≤
        2 * max C 0 * (E (J u, J v)).toReal ^ α := by
    intro u v hcu huv hve
    have hJuv : ContinuousOn J (Icc u v) := hJc.mono (Icc_subset_Icc hcu hve)
    have hmonoR : ∀ w ∈ Icc u v, (E (J u, J w)).toReal ≤ (E (J u, J v)).toReal ∧
        (E (J w, J v)).toReal ≤ (E (J u, J v)).toReal := by
      intro w hw
      obtain ⟨h1, h2⟩ := hmono u w v hcu hw.1 hw.2 hve
      exact ⟨ENNReal.toReal_mono (hfin u v hcu huv hve) h1,
        ENNReal.toReal_mono (hfin u v hcu huv hve) h2⟩
    rw [collapsed_annulus_dist_formula]
    by_cases hall : ∀ w ∈ Icc u v, J w ∈ s20Annulus d
    · -- the piece stays in the annulus
      have hx := hall u ⟨le_rfl, huv⟩
      have hy := hall v ⟨huv, le_rfl⟩
      refine (min_le_left _ _).trans ?_
      rw [dist_eq_norm]
      refine (hreal _ (hshell hx) _ (hshell hy) (hfin u v hcu huv hve)).trans ?_
      linarith [hB0 u v]
    · push Not at hall
      obtain ⟨w, hw, hJw⟩ := hall
      refine (min_le_right _ _).trans ?_
      have hxB : infDist (J u) (s20Annulus d)ᶜ ≤ max C 0 * (E (J u, J v)).toReal ^ α := by
        by_cases hx : J u ∈ s20Annulus d
        · obtain ⟨w', hw', hK, hnA⟩ := s20c_exists_boundary hw.1 (hJc.mono
            (Icc_subset_Icc hcu (hw.2.trans hve))) (Or.inl ⟨hx, hJw⟩)
          have hw'uv : w' ∈ Icc u v := ⟨hw'.1, hw'.2.trans hw.2⟩
          calc infDist (J u) (s20Annulus d)ᶜ ≤ dist (J u) (J w') := infDist_le_dist_of_mem hnA
            _ = ‖J u - J w'‖ := dist_eq_norm _ _
            _ ≤ max C 0 * (E (J u, J w')).toReal ^ α :=
                hreal _ (hshell hx) _ hK (hfin u w' hcu hw'uv.1 (hw'uv.2.trans hve))
            _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ENNReal.toReal_nonneg
                (hmonoR w' hw'uv).1 hα.le) (le_max_right _ _)
        · rw [infDist_zero_of_mem hx]; exact hB0 u v
      have hyB : infDist (J v) (s20Annulus d)ᶜ ≤ max C 0 * (E (J u, J v)).toReal ^ α := by
        by_cases hy : J v ∈ s20Annulus d
        · obtain ⟨w', hw', hK, hnA⟩ := s20c_exists_boundary hw.2 (hJc.mono
            (Icc_subset_Icc (hcu.trans hw.1) hve)) (Or.inr ⟨hJw, hy⟩)
          have hw'uv : w' ∈ Icc u v := ⟨hw.1.trans hw'.1, hw'.2⟩
          calc infDist (J v) (s20Annulus d)ᶜ ≤ dist (J v) (J w') := infDist_le_dist_of_mem hnA
            _ = ‖J w' - J v‖ := by rw [dist_comm, dist_eq_norm]
            _ ≤ max C 0 * (E (J w', J v)).toReal ^ α :=
                hreal _ hK _ (hshell hy) (hfin w' v (hcu.trans hw'uv.1) hw'uv.2 hve)
            _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ENNReal.toReal_nonneg
                (hmonoR w' hw'uv).2 hα.le) (le_max_right _ _)
        · rw [infDist_zero_of_mem hy]; exact hB0 u v
      linarith
  intro u hu v hv
  rcases le_total u v with huv | hvu
  · exact key u v hu.1 huv hv.2
  · rw [dist_comm, E.comm]
    exact key v u hv.1 hvu hu.2

/-! ### The moduli event and the cover -/

/-- **The moduli event on one sample** (SV-20.3, text 4729–4741): crossing lower bounds `c₁`,
`c₂` for the sphere pairs `(3, 2)`, `(2, 3/2)` ("local lower shell bounds"), and for every
the inverse Hölder bound `‖x - y‖ ≤ M E(x,y)^α` on the closed annulus `{1 ≤ r ≤ 4}` (it gives
the first modulus of (13.34), `s20c_quotient_holder`), and for every relevant geodesic piece `J`
the span cap `A` between collector visits (Lemma 13.37) and the second modulus of (13.34) on the
occupation shell. -/
def S20cModuliSample (E : ExtMetric (Space d)) (A M α β c₁ c₂ : ℝ) : Prop :=
  (∀ x y, s20Rad x = 3 → s20Rad y = 2 → ENNReal.ofReal c₁ ≤ E (x, y)) ∧
  (∀ x y, s20Rad x = 2 → s20Rad y = 3 / 2 → ENNReal.ofReal c₂ ≤ E (x, y)) ∧
  (∀ x ∈ s20cShell d 1 4, ∀ y ∈ s20cShell d 1 4,
    ENNReal.ofReal ‖x - y‖ ≤ ENNReal.ofReal M * E (x, y) ^ α) ∧
  ∀ J c e t, S20cRelevant E J c e t →
    (∀ u ∈ Icc c e, ∀ v ∈ Icc c e, s20Rad (J u) ≤ 3 → s20Rad (J v) ≤ 3 →
      E (J u, J v) ≤ ENNReal.ofReal A) ∧
    (∀ u ∈ Icc c e, ∀ v ∈ Icc c e, J u ∈ s20cKocc d → J v ∈ s20cKocc d →
      (E (J u, J v)).toReal ≤ M * dist (J u) (J v) ^ β)

/-- **SV-20.3's construction on one sample.** Under the moduli event, every relevant geodesic
piece has a code in the window fibre of `s20cData` that covers it. -/
theorem s20c_cover_of_moduliSample (hd : 2 ≤ d) {A M α β c₁ c₂ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (E : ExtMetric (Space d)) (hval : Continuous E.val)
    (hmod : S20cModuliSample E A M α β c₁ c₂) {J : ℝ → Space d} {c e t : ℝ}
    (hrel : S20cRelevant E J c e t) :
    ∃ o ∈ s20Fiber E (isCompact_s20cShell (d := d) (7 / 4) (9 / 4))
        (s20cShell_subset_annulus (by norm_num) (by norm_num)) (max A 0) (s20cMcls A M β) α β
        (s20cH c₁ c₂ M α) c₂ (le_max_right A 0) (s20cχ d) (s20cH_pos hc₁ hc₂).le,
      S20cCovers (s20cΩ d) (s20CodeTrace (s20cK₂ d) o)
        (s20CodeWindow (max A 0) (s20cH c₁ c₂ M α) (s20cK₂ d) o false)
        (s20CodeWindow (max A 0) (s20cH c₁ c₂ M α) (s20cK₂ d) o true) J c e t := by
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  obtain ⟨hc1, hc2, hinv, hrest⟩ := hmod
  obtain ⟨hcap, hocc⟩ := hrest J c e t hrel
  obtain ⟨⟨-, hcurve, hJc, -, hlenfin, hgeo⟩, ⟨htc, hte⟩, hJt, hJc4, hJe4⟩ := hrel
  -- the first modulus along the piece
  have hlen_le : ∀ u v, c ≤ u → u ≤ v → v ≤ e → E.len J u v ≤ E.len J c e := by
    intro u v hcu huv hve
    rw [← E.len_add J hcu (huv.trans hve), ← E.len_add J huv hve]
    exact le_add_left le_self_add
  have hhold : ∀ u ∈ Icc c e, ∀ v ∈ Icc c e,
      dist (annulusQuotient (J u)) (annulusQuotient (J v)) ≤
        2 * max M 0 * (E (J u, J v)).toReal ^ α := by
    refine s20c_quotient_holder hα hJc (fun u v hcu huv hve => ?_) (fun u w v hcu huw hwv hve => ?_)
      hinv
    · rw [← hgeo u v hcu huv hve]
      exact ne_top_of_le_ne_top hlenfin (hlen_le u v hcu huv hve)
    · rw [← hgeo u w hcu huw (hwv.trans hve), ← hgeo u v hcu (huw.trans hwv) hve,
        ← hgeo w v (hcu.trans huw) hwv hve, ← E.len_add J huw hwv]
      exact ⟨le_self_add, le_add_self⟩
  -- radii at the ends and at `t`
  have hrt : s20Rad (J t) < 1 := by
    have := (s20_mem_obox_iff (w := (0 : Space d)) one_pos).mp hJt
    rwa [sub_zero] at this
  have hrc : 4 ≤ s20Rad (J c) := by
    have := mt (s20_mem_obox_iff (w := (0 : Space d)) (z := J c) (r := 4 * 1) (by norm_num)).mpr
      hJc4
    rwa [sub_zero, not_lt, mul_one] at this
  have hre : 4 ≤ s20Rad (J e) := by
    have := mt (s20_mem_obox_iff (w := (0 : Space d)) (z := J e) (r := 4 * 1) (by norm_num)).mpr
      hJe4
    rwa [sub_zero, not_lt, mul_one] at this
  -- the collector span `[σ₁, σ₂]`: first and last visits to `{r ≤ 3}`
  have hfc : ContinuousOn (fun u => s20Rad (J u)) (Icc c e) :=
    (continuous_s20Rad d).comp_continuousOn hJc
  let S : Set ℝ := Icc c e ∩ (fun u => s20Rad (J u)) ⁻¹' Iic 3
  have hSc : IsClosed S := hfc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hmemS : ∀ u, u ∈ Icc c e → s20Rad (J u) ≤ 3 → u ∈ S := fun u hu hr => ⟨hu, hr⟩
  have htS : t ∈ S := hmemS t ⟨htc.le, hte.le⟩ (by linarith)
  have hSbb : BddBelow S := ⟨c, fun u hu => hu.1.1⟩
  have hSba : BddAbove S := ⟨e, fun u hu => hu.1.2⟩
  have hσ₁S : sInf S ∈ S := hSc.csInf_mem ⟨t, htS⟩ hSbb
  have hσ₂S : sSup S ∈ S := hSc.csSup_mem ⟨t, htS⟩ hSba
  set σ₁ := sInf S with hσ₁def
  set σ₂ := sSup S with hσ₂def
  have hσ₁u : ∀ u ∈ S, σ₁ ≤ u := fun u hu => csInf_le hSbb hu
  have huσ₂ : ∀ u ∈ S, u ≤ σ₂ := fun u hu => le_csSup hSba hu
  have hσ₁t : σ₁ ≤ t := hσ₁u t htS
  have htσ₂ : t ≤ σ₂ := huσ₂ t htS
  have hσ₁₂ : σ₁ ≤ σ₂ := hσ₁t.trans htσ₂
  have hcσ₁ : c ≤ σ₁ := hσ₁S.1.1
  have hσ₂e : σ₂ ≤ e := hσ₂S.1.2
  have hσ₁r : s20Rad (J σ₁) = 3 := by
    obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc' hcσ₁ (hfc.mono (Icc_subset_Icc le_rfl hσ₁S.1.2))
      (show (3 : ℝ) ∈ Icc (s20Rad (J σ₁)) (s20Rad (J c)) from ⟨hσ₁S.2, by linarith⟩)
    have huS : u ∈ S := hmemS u ⟨hu.1, hu.2.trans hσ₁S.1.2⟩ (le_of_eq hfu)
    have := le_antisymm hu.2 (hσ₁u u huS)
    rw [← this]; exact hfu
  have hσ₂r : s20Rad (J σ₂) = 3 := by
    obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc hσ₂e (hfc.mono (Icc_subset_Icc hσ₂S.1.1 le_rfl))
      (show (3 : ℝ) ∈ Icc (s20Rad (J σ₂)) (s20Rad (J e)) from ⟨hσ₂S.2, by linarith⟩)
    have huS : u ∈ S := hmemS u ⟨hσ₂S.1.1.trans hu.1, hu.2⟩ (le_of_eq hfu)
    have := le_antisymm (huσ₂ u huS) hu.1
    rw [← this]; exact hfu
  -- span cap and arclength
  have hlen : E.len J σ₁ σ₂ = E (J σ₁, J σ₂) := hgeo σ₁ σ₂ hcσ₁ hσ₁₂ hσ₂e
  have hcapσ : E (J σ₁, J σ₂) ≤ ENNReal.ofReal (max A 0) :=
    (hcap σ₁ hσ₁S.1 σ₂ hσ₂S.1 hσ₁S.2 hσ₂S.2).trans
      (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hfin : E.len J σ₁ σ₂ ≠ ∞ := by
    rw [hlen]; exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcapσ
  set Λ := (E.len J σ₁ σ₂).toReal with hΛ
  have hΛA : Λ ≤ max A 0 := by
    rw [hΛ, hlen]; exact ENNReal.toReal_le_of_le_ofReal (le_max_right _ _) hcapσ
  have hΛ0 : 0 ≤ Λ := ENNReal.toReal_nonneg
  obtain ⟨P, σ, hPc, hPlen, hPspeed, hPpre, hPσ, hσmono, hσ0, hσΛ⟩ := s20c_arclength E hval
    (J := J) (a := σ₁) (b := σ₂) ⟨hσ₁₂, hcurve.2.mono (Icc_subset_Icc hcσ₁ hσ₂e)⟩ hfin hΛ.symm
    (fun u v hu huv hv => hgeo u v (hcσ₁.trans hu) huv (hv.trans hσ₂e))
  have hP0 : P 0 = J σ₁ := by
    have := (hPσ σ₁ ⟨le_rfl, hσ₁₂⟩).2; rwa [hσ0] at this
  have hPΛ : P Λ = J σ₂ := by
    have := (hPσ σ₂ ⟨hσ₁₂, le_rfl⟩).2; rwa [hσΛ] at this
  have htI : t ∈ Icc σ₁ σ₂ := ⟨hσ₁t, htσ₂⟩
  have htsI : σ t ∈ Icc 0 Λ := (hPσ t htI).1
  have hPts : P (σ t) = J t := (hPσ t htI).2
  have hspanI : Icc σ₁ σ₂ ⊆ Icc c e := Icc_subset_Icc hcσ₁ hσ₂e
  -- crossing times
  obtain ⟨tm, tp, hrm, hrp, htm1, htp1, htm2, htp2⟩ := s20c_crossing_times (E := E) hPc hPspeed
    (by rw [hP0]; exact hσ₁r) (by rw [hPΛ]; exact hσ₂r) htsI (by rw [hPts]; linarith) hc1 hc2
  -- the window size
  set h := s20cH c₁ c₂ M α with hhdef
  have hM1 : 0 < max M 1 := lt_max_of_lt_right one_pos
  have hh0 : 0 < h := s20cH_pos hc₁ hc₂
  have hhc₁ : h ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hhc₂ : h ≤ c₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hhα : 2 * max M 0 * h ^ α ≤ 1 / 4 := by
    have h1 : h ^ α ≤ 1 / (8 * max M 1) := by
      calc h ^ α ≤ ((1 / (8 * max M 1)) ^ (1 / α)) ^ α :=
            Real.rpow_le_rpow hh0.le (min_le_right _ _) hα.le
        _ = 1 / (8 * max M 1) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
    calc 2 * max M 0 * h ^ α ≤ 2 * max M 1 * (1 / (8 * max M 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (max_le_max le_rfl zero_le_one) (by norm_num)) h1
            (Real.rpow_nonneg hh0.le _) (by positivity)
      _ = 1 / 4 := by field_simp; norm_num
  -- the moduli along the arclength parametrization
  have hpre' : ∀ s ∈ Icc 0 Λ, ∃ u ∈ Icc c e, P s = J u := fun s hs => by
    obtain ⟨u, hu, -, hPu⟩ := hPpre s hs
    exact ⟨u, hspanI hu, hPu⟩
  have hspeedR : ∀ s ∈ Icc 0 Λ, ∀ s' ∈ Icc 0 Λ, (E (P s, P s')).toReal = |s - s'| := by
    intro s hs s' hs'
    rw [hPspeed s hs s' hs', ENNReal.toReal_ofReal (abs_nonneg _)]
  have hholdP : ∀ s ∈ Icc 0 Λ, ∀ s' ∈ Icc 0 Λ,
      dist (annulusQuotient (P s)) (annulusQuotient (P s')) ≤ 2 * max M 0 * |s - s'| ^ α := by
    intro s hs s' hs'
    obtain ⟨u, hu, hPu⟩ := hpre' s hs
    obtain ⟨v, hv, hPv⟩ := hpre' s' hs'
    have := hhold u hu v hv
    rw [← hPu, ← hPv, hspeedR s hs s' hs'] at this
    exact this
  have hspanP : ∀ s ∈ Icc 0 Λ, ∀ s' ∈ Icc 0 Λ, P s ∈ s20cKocc d → P s' ∈ s20cKocc d →
      |s - s'| ≤ max M 0 * dist (P s) (P s') ^ β := by
    intro s hs s' hs' h1 h2
    obtain ⟨u, hu, hPu⟩ := hpre' s hs
    obtain ⟨v, hv, hPv⟩ := hpre' s' hs'
    rw [hPu] at h1; rw [hPv] at h2
    have := hocc u hu v hv h1 h2
    rw [← hPu, ← hPv, hspeedR s hs s' hs'] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg dist_nonneg _))
  -- the windows lie in the port band
  have hwin : ∀ ctr, s20Rad (P ctr) = 2 → h ≤ ctr → ctr + h ≤ Λ → ∀ w, |w - ctr| ≤ h →
      w ∈ Icc 0 Λ ∧ P w ∈ s20cKp d := by
    intro ctr hr h1 h2 w hw
    have hw' := abs_le.mp hw
    have hwI : w ∈ Icc 0 Λ := ⟨by linarith, by linarith⟩
    have hcI : ctr ∈ Icc 0 Λ := ⟨by linarith, by linarith⟩
    refine ⟨hwI, s20c_mem_Kp_of_near hr ?_⟩
    calc dist (annulusQuotient (P w)) (annulusQuotient (P ctr))
        ≤ 2 * max M 0 * |w - ctr| ^ α := hholdP w hwI ctr hcI
      _ ≤ 2 * max M 0 * h ^ α := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) hw hα.le) (by positivity)
      _ ≤ 1 / 4 := hhα
  have htmh : h ≤ tm := hhc₁.trans htm1
  have htmΛ : tm + h ≤ Λ := by linarith [htsI.2]
  have htph : h ≤ tp := by linarith [htsI.1]
  have htpΛ : tp + h ≤ Λ := by linarith
  have hwm := hwin tm hrm htmh htmΛ
  have hwp := hwin tp hrp htph htpΛ
  have haff : ∀ ctr u : ℝ, u ∈ Icc (-1 : ℝ) 1 → |ctr + h * u - ctr| ≤ h := by
    intro ctr u hu
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hh0]
    exact mul_le_of_le_one_right hh0.le (abs_le.mpr ⟨hu.1, hu.2⟩)
  have hwm' : ∀ u ∈ Icc (-1 : ℝ) 1, P (tm + h * u) ∈ s20cKp d := fun u hu =>
    (hwm _ (haff tm u hu)).2
  have hwp' : ∀ u ∈ Icc (-1 : ℝ) 1, P (tp + h * u) ∈ s20cKp d := fun u hu =>
    (hwp _ (haff tp u hu)).2
  -- the code lies in the class
  have hMA : max A 0 ≤ s20cMcls A M β * (2 * (1 / 8)) ^ β := by
    have h4 : (0 : ℝ) < 4 ^ β := Real.rpow_pos_of_pos (by norm_num) _
    have heq : (2 * (1 / 8) : ℝ) ^ β = (4 ^ β)⁻¹ := by
      rw [show (2 * (1 / 8) : ℝ) = 4⁻¹ by norm_num, Real.inv_rpow (by norm_num)]
    rw [heq]
    calc max A 0 = max A 0 * 4 ^ β * (4 ^ β)⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr h4.le)
  have hclass := s20c_code_mem_class (A := max A 0) (T := Λ)
    (M := s20cMcls A M β) (M₁ := 2 * max M 0) (M₂ := max M 0) (a := α) (β := β)
    (h := h) (τ := c₂) (m := 1 / 8) (le_max_right _ _) hΛ0 hΛA hα hβ (by norm_num) hh0.le hc₂.le
    (by positivity) (le_max_left _ _)
    ((le_mul_of_one_le_left (le_max_right _ _) (by norm_num)).trans (le_max_left _ _))
    (le_max_right _ _) hMA hPc
    (K₃ := s20cKocc d) (Kp := s20cKp d)
    (by rw [hPΛ]; intro h; have := h.2; rw [hσ₂r] at this; norm_num at this)
    (fun x hx => s20c_le_infDist_compl (by linarith [hx.1]) (by linarith [hx.2]))
    (s20cχ d) s20cχ_mem01 (fun x hx => s20cχ_eq_zero hd1 hx) hholdP hspanP htmh htpΛ
    (by linarith) hwm' hwp'
  -- the code is in the window fibre: the windows are traversed at unit speed inside the annulus
  let o : ObstacleCode (max A 0) (CollapsedAnnulus d) := (s20GeoCode P hPc hΛ0, tm, tp)
  have hwinI : ∀ i, (∀ w, |w - obstacleCenter o i| ≤ h → w ∈ Icc 0 Λ ∧ P w ∈ s20cKp d) ∧
      obstacleCenter o i + h ≤ Λ := by
    intro i
    cases i
    · exact ⟨hwm, htmΛ⟩
    · exact ⟨hwp, htpΛ⟩
  refine ⟨o, ⟨⟨o, hclass⟩, ?_, rfl⟩, ?_, ?_, ?_⟩
  · rw [obstacleWindowFiber_iff_affine_speed]
    intro i s s'
    obtain ⟨hw, hle⟩ := hwinI i
    have hmemw : ∀ s : Icc (-1 : ℝ) 1, |obstacleCenter o i + h * s - obstacleCenter o i| ≤ h :=
      fun s => haff _ s s.2
    unfold obstaclePortInternal
    rw [s20c_portLift_eq _ _ _ (hw _ (hmemw s)).2
        (s20c_portCurve_val hPc hΛ0 hclass hh0.le i s hle),
      s20c_portLift_eq _ _ _ (hw _ (hmemw s')).2
        (s20c_portCurve_val hPc hΛ0 hclass hh0.le i s' hle)]
    -- along the span between the two window times
    have key : ∀ a b : ℝ, a ≤ b → |a - obstacleCenter o i| ≤ h → |b - obstacleCenter o i| ≤ h →
        ∀ (ha : P a ∈ s20Annulus d) (hb : P b ∈ s20Annulus d),
          E.internal (s20Annulus d) (⟨P a, ha⟩, ⟨P b, hb⟩) ≤ ENNReal.ofReal (dist a b) := by
      intro a b hab ha' hb' ha hb
      have haI := (hw a ha').1
      have hbI := (hw b hb').1
      obtain ⟨hcurveP, hlenP⟩ := hPlen a haI b hbI hab
      have hmaps : MapsTo P (Icc a b) (s20Annulus d) := by
        intro w hw'
        refine s20cShell_subset_annulus (by norm_num) (by norm_num) (hw w ?_).2
        rw [abs_le] at ha' hb' ⊢
        constructor <;> linarith [hw'.1, hw'.2]
      have := E.internal_le_len (s20Annulus d) hcurveP hmaps
      rw [hlenP] at this
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
      exact this
    rcases le_total (obstacleCenter o i + h * s) (obstacleCenter o i + h * s') with hle' | hle'
    · exact key _ _ hle' (hmemw s) (hmemw s') _ _
    · rw [ExtMetric.internal_comm, dist_comm]
      exact key _ _ hle' (hmemw s') (hmemw s) _ _
  · -- the trace in the routing region is covered by the code
    rintro x ⟨⟨u, hu, rfl⟩, hxΩ⟩
    have hxΩ' := s20c_mem_Ω_iff.mp hxΩ
    have huspan := (⟨hσ₁u u (hmemS u hu (by linarith [hxΩ'.2])),
      huσ₂ u (hmemS u hu (by linarith [hxΩ'.2]))⟩ : u ∈ Icc σ₁ σ₂)
    refine ⟨⟨by linarith [hxΩ'.1], by linarith [hxΩ'.2]⟩, ?_⟩
    have hσu := hPσ u huspan
    refine ⟨⟨σ u, hσu.1.1, hσu.1.2.trans hΛA⟩, ?_⟩
    change s20GeoCode (A := max A 0) P hPc hΛ0 _ = _
    rw [s20GeoCode_apply]
    simp only
    rw [min_eq_left hσu.1.2, hσu.2]
  · -- the incoming window lies before `t`
    rintro x ⟨hxK, s, hs, hsx⟩
    change tm - h < (s : ℝ) ∧ (s : ℝ) < tm + h at hs
    have hsw := hwm s (by rw [abs_le]; constructor <;> linarith [hs.1, hs.2])
    change s20GeoCode (A := max A 0) P hPc hΛ0 s = _ at hsx
    rw [s20GeoCode_apply, min_eq_left hsw.1.2] at hsx
    have hx := (s20c_quotient_injOn
      (s20cShell_subset_annulus (by norm_num) (by norm_num) hsw.2) hsx).symm
    obtain ⟨u, hu, hσu, hPu⟩ := hPpre s hsw.1
    refine ⟨u, ⟨hcσ₁.trans hu.1, ?_⟩, by rw [hx, hPu]⟩
    by_contra htu
    push Not at htu
    have := hσmono htI hu htu
    linarith [hs.2]
  · -- the outgoing window lies after `t`
    rintro x ⟨hxK, s, hs, hsx⟩
    change tp - h < (s : ℝ) ∧ (s : ℝ) < tp + h at hs
    have hsw := hwp s (by rw [abs_le]; constructor <;> linarith [hs.1, hs.2])
    change s20GeoCode (A := max A 0) P hPc hΛ0 s = _ at hsx
    rw [s20GeoCode_apply, min_eq_left hsw.1.2] at hsx
    have hx := (s20c_quotient_injOn
      (s20cShell_subset_annulus (by norm_num) (by norm_num) hsw.2) hsx).symm
    obtain ⟨u, hu, hσu, hPu⟩ := hPpre s hsw.1
    refine ⟨u, ⟨?_, hu.2.trans hσ₂e⟩, by rw [hx, hPu]⟩
    by_contra htu
    push Not at htu
    have := hσmono hu htI htu
    linarith [hs.1]

/-! ### The reduction to the moduli event -/

/-- **The moduli event (named hypothesis of S20c-Obstacle).** SV-20.3, text 4729–4741: "Local
lower shell bounds and occupation give deterministic `M, a, β > 0`, outside an arbitrarily small
additional probability", together with Lemma 13.37's span cap `A` and positive crossing bounds.
For every canonical strong normalized rule there is an annulus `ann 0 a b ⊇ s20Annulus` such that
for every `ε > 0` there are deterministic constants `A, M, α, β, c₁, c₂` (the last four positive)
and a completed-local event `G` at `ann 0 a b` of probability `≥ 1-ε` on which
`S20cModuliSample` holds almost surely. -/
def S20cModuliEventInput (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧ s20Annulus p.d ⊆ ann 0 a b ∧ ∀ ε : ℝ, 0 < ε →
      ∃ A M α β c₁ c₂ : ℝ, 0 < α ∧ 0 < β ∧ 0 < c₁ ∧ 0 < c₂ ∧
        ∃ G : Set (Distribution p.d), S20cCL p a b G ∧ (normLGFLaw p.d).real Gᶜ ≤ ε ∧
          ∀ᵐ g ∂normLGFLaw p.d, g ∈ G →
            S20cModuliSample (Ecan g).toExtMetric A M α β c₁ c₂

/-- The code event from the moduli event: on the moduli event, PR-SV-20's window fibre of
`s20cData` covers every relevant geodesic piece. -/
theorem s20cCodeEventInput_of_moduli (p : Parameters) (h : S20cModuliEventInput p) :
    S20cCodeEventInput p := by
  intro Ecan hcan hE hN
  obtain ⟨a, b, ha, ha1, hb1, hab, hev⟩ := h Ecan hcan hE hN
  refine ⟨a, b, ha, ha1, hb1, hab, fun ε hε => ?_⟩
  obtain ⟨A, M, α, β, c₁, c₂, hα, hβ, hc₁, hc₂, G, hG, hGε, hmod⟩ := hev ε hε
  have hd : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  refine ⟨s20cData hd A M α β c₁ c₂ hα hβ hc₁ hc₂, G, hG, hGε, ?_⟩
  filter_upwards [hmod, S20cCodeData.ae_sampleGood hcan hE.1] with g hg hgd hgG J c e t hrel
  have hval : Continuous (Ecan g).toExtMetric.val :=
    LSCMetric.continuous_val_of_bounded_balls (Ecan g) fun x =>
      (hgd.2 x 1 ENNReal.one_lt_top).subset fun y hy => by
        change (Ecan g).toExtMetric (x, y) ≤ 1
        rw [ExtMetric.comm]
        exact hy
  exact s20c_cover_of_moduliSample hd hα hβ hc₁ hc₂ _ hval (hg hgG) hrel

/-- **Lemma 13.39, core input 1, from the moduli event.** -/
theorem s20cObstacleClassInput_of_moduli (p : Parameters) (h : S20cModuliEventInput p) :
    S20cObstacleClassInput p :=
  s20cObstacleClassInput_of_codeEvent p (s20cCodeEventInput_of_moduli p h)

#print axioms s20c_arclength
#print axioms s20c_crossing_times
#print axioms s20c_code_mem_class
#print axioms s20c_cover_of_moduliSample
#print axioms s20cCodeEventInput_of_moduli
#print axioms s20cObstacleClassInput_of_moduli

end PositiveQMetric
