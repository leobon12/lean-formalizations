import PositiveQMetric.S20.S20cObstacleCover
import PositiveQMetric.S20.S20CoreAssembly
import PositiveQMetric.S20.S20L1339AMarks
import PositiveQMetric.S20.Baseline
import PositiveQMetric.S14.InverseHolder
import PositiveQMetric.S13.Unconditional
import PositiveQMetric.S13.CrossingLaw
import PositiveQMetric.S13.StrongGeometry
import PositiveQMetric.Field.AnnularBounded

/-!
# S20c-Moduli (1/4): the fixed annulus, the good set, and local crossing events

Packet S20c-Moduli (`planning/reports/S20c-Moduli.md`), target `S20cModuliEventInput`
(`S20/S20cObstacleCover.lean`). Paper: Lemma 13.39's proof, text 4729–4741 ("local lower shell
bounds and occupation give deterministic `M, a, β > 0` outside an arbitrarily small additional
probability").

Every local event of the packet lives on the fixed Euclidean annulus `ann 0 (1/4) (8d)`
(`s20modV`), which contains the sup-norm shell `{1/2 ≤ |x|_∞ ≤ 5}` and the averaging sphere. The
events are built in three ways:

* fixed cubical crossings `S13.cross` are measurable for a Borel rule, and on an a.s. set they
  equal crossings in the internal metric of a closed shell (`S13.cross_eq_internalCross`), hence
  agree for two fields with the same restriction to the annulus (`s20mod_cross_eq`); Lemma A.8
  (`e24_localVersion_of_fiber`) then gives a `restrictionSigma` version;
* events already in `restrictionSigma` of a sub-annulus (Lemma 12.9's local shells) are moved up
  by `restrictionSigma_mono`;
* the span cap's cost (fourth file).

This file proves clauses (i) and (ii) of `S20cModuliSample`: positive crossing bounds of the
sphere pairs `(3, 2)`, `(2, 3/2)` (quantiles of positive measurable crossings), and the inverse
Hölder bound on `{1 ≤ |x|_∞ ≤ 4}` with a deterministic constant. For (ii), Lemma 13.2's union
bound over the dyadic grid (`S13.ae_dyadic_crossing_lower`) is run on the grid points near the shell
only, from a deterministic depth `N` on; the deterministic step (`s20mod_invHolder_det`) replaces
the random compact-separation constant of `S13.compact_inverseHolder_of_dyadic_crossings` by the
crossing at depth `N` itself, so the constant is `16 (√d + 1) 2^N`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal
open LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (obox cbox latPt)
open HigherDimLQGMetric.DGZ (lsph linfDist)

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

variable {d : ℕ}

/-! ### Radii and the fixed annulus -/

theorem s20mod_rad_le_norm (x : Space d) : s20Rad x ≤ ‖x‖ := by
  unfold s20Rad
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  exact HigherDimLQGMetric.abs_apply_le_norm x i

theorem s20mod_abs_le_rad (x : Space d) (i : Fin d) : |x i| ≤ s20Rad x := by
  have h := norm_le_pi_norm (WithLp.ofLp x) i
  rw [Real.norm_eq_abs] at h
  exact h

theorem s20mod_norm_le_rad (x : Space d) : ‖x‖ ≤ Real.sqrt d * s20Rad x := by
  have h := HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le (x := x) (y := 0)
    (s := s20Rad x) (fun i => by simpa using s20mod_abs_le_rad x i)
  simpa using h

theorem s20mod_abs_rad_sub_le (x z : Space d) : |s20Rad x - s20Rad z| ≤ s20Rad (x - z) := by
  unfold s20Rad
  rw [WithLp.ofLp_sub]
  exact abs_norm_sub_norm_le _ _

theorem s20mod_linfDist_eq (z x : Space d) : linfDist z x = s20Rad (x - z) := rfl

theorem s20mod_sqrt_le (hd : 1 ≤ d) : Real.sqrt d ≤ d := by
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith

/-- The fixed annulus of every local event of the packet. -/
def s20modV (d : ℕ) : TopologicalSpace.Opens (Space d) :=
  ⟨ann 0 (1 / 4) (8 * d), isOpen_ann 0 _ _⟩

theorem s20mod_mem_V (hd : 1 ≤ d) {x : Space d} (h1 : 1 / 2 ≤ s20Rad x) (h2 : s20Rad x ≤ 5) :
    x ∈ (s20modV d : Set (Space d)) := by
  change 1 / 4 < ‖x - 0‖ ∧ ‖x - 0‖ < 8 * d
  rw [sub_zero]
  have hn := s20mod_rad_le_norm x
  have hs := s20mod_norm_le_rad x
  have hsq := s20mod_sqrt_le hd
  have h1d : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  constructor
  · linarith
  · nlinarith

theorem s20mod_annulus_sub (hd : 1 ≤ d) : s20Annulus d ⊆ ann 0 (1 / 4) (8 * d) := fun x hx =>
  s20mod_mem_V hd (by have := hx.1; change 1 / 2 ≤ s20Rad x; unfold s20Rad; linarith)
    (by have := hx.2; change s20Rad x ≤ 5; unfold s20Rad; linarith)

theorem s20mod_sphere_sub (hd : 1 ≤ d) :
    Metric.sphere (0 : Space d) 1 ⊆ (s20modV d : Set (Space d)) := by
  intro y hy
  have hy1 : ‖y‖ = 1 := by simpa using hy
  change 1 / 4 < ‖y - 0‖ ∧ ‖y - 0‖ < 8 * d
  have h1d : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [sub_zero, hy1]
  constructor <;> linarith

/-- A closed sup-box about a point lies in the sup-shell `[r(z) - ρ, r(z) + ρ]`. -/
theorem s20mod_rad_of_mem_cbox {z x : Space d} {ρ : ℝ} (hρ : 0 ≤ ρ) (hx : x ∈ cbox z ρ) :
    s20Rad z - ρ ≤ s20Rad x ∧ s20Rad x ≤ s20Rad z + ρ := by
  have h1 := (s20_mem_cbox_iff hρ).mp hx
  have h2 := s20mod_abs_rad_sub_le x z
  rw [abs_le] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem s20mod_cbox_sub_V (hd : 1 ≤ d) {z : Space d} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h1 : 1 / 2 ≤ s20Rad z - ρ) (h2 : s20Rad z + ρ ≤ 5) :
    cbox z ρ ⊆ (s20modV d : Set (Space d)) := fun x hx => by
  have := s20mod_rad_of_mem_cbox hρ hx
  exact s20mod_mem_V hd (by linarith) (by linarith)

/-! ### The almost sure good set and same internal metrics -/

/-- The a.s. good set of the packet: vanishing unit sphere average, the locality identity of the
rule on the fixed annulus, the length property, and Euclidean continuity of finite curves. -/
def S20modGood (p : Parameters) (E : Rule p)
    (FE : DistOn (s20modV p.d) → ((s20modV p.d) × (s20modV p.d) → ℝ≥0∞))
    (h : Distribution p.d) : Prop :=
  sphereAvg h 1 0 = 0 ∧
    (∀ z : (s20modV p.d) × (s20modV p.d),
      internal (E h) (s20modV p.d) z.1 z.2 = FE (restrictTo (s20modV p.d) h) z) ∧
    (E h).toExtMetric.IsLength ∧
    ∀ (P : ℝ → Space p.d) (a b : ℝ), (E h).toExtMetric.IsCurve P a b →
      (E h).toExtMetric.len P a b < ⊤ → ContinuousOn P (Icc a b)

theorem s20mod_ae_good (p : Parameters) {E : Rule p} (hE : Strong p E) :
    ∃ FE : DistOn (s20modV p.d) → ((s20modV p.d) × (s20modV p.d) → ℝ≥0∞),
      ∀ᵐ h ∂normLGFLaw p.d, S20modGood p E FE h := by
  have hid := i11_isNormalizedLGF_id p
  obtain ⟨FE, -, hFE⟩ := hE.2.1.locality (i11Law p) id hid.1.isLGFPlusCont (s20modV p.d)
  have hcov : ∀ r : Scale, ∀ᵐ h ∂normLGFLaw p.d, ∀ x y : Space p.d,
      E h (r.1 • x, r.1 • y) = E (addConst (affineComp r.1 0 h) (Q p * Real.log r.1)) (x, y) :=
    fun r => (hE.2.2 (normLGFLaw p.d) id hid.1.isLGFPlusCont r 0).mono fun h hh x y => by
      simpa using hh x y
  have hgeo := S13.ae_strong_geometry p E hE.2.1 hE.1 hcov
  have hlen := hE.2.1.length (normLGFLaw p.d) id hid.1.isLGFPlusCont
  refine ⟨FE, ?_⟩
  filter_upwards [hid.2, hFE, hgeo, hlen] with h h0 h1 h2 h3
  exact ⟨h0, h1, h3, fun P a b hP hl => (h2.1 P a b hP hl).2⟩

theorem s20mod_sameInternal {p : Parameters} {E : Rule p}
    {FE : DistOn (s20modV p.d) → ((s20modV p.d) × (s20modV p.d) → ℝ≥0∞)}
    {h h' : Distribution p.d} (hg : S20modGood p E FE h) (hg' : S20modGood p E FE h')
    (hrec : e24Recentered (s20modV p.d) 0 1 h = e24Recentered (s20modV p.d) 0 1 h') :
    E24SameInternal (E h).toExtMetric (E h').toExtMetric (s20modV p.d) := by
  have hres : restrictTo (s20modV p.d) h = restrictTo (s20modV p.d) h' := by
    have h0 := hrec
    simp only [e24Recentered, hg.1, hg'.1, neg_zero, addConst_zero] at h0
    exact h0
  exact s20l_sameInternal p E (s20modV p.d) FE hg.2.1 hg'.2.1 hres

/-- **Lemma A.8 on the fixed annulus.** A null-measurable event that is constant across good
fields whose metrics have the same internal metric on the annulus has a `restrictionSigma`
version on `ann 0 (1/4) (8d)`. -/
theorem s20mod_localVersion (p : Parameters) {E : Rule p}
    {FE : DistOn (s20modV p.d) → ((s20modV p.d) × (s20modV p.d) → ℝ≥0∞)}
    (hgood : ∀ᵐ h ∂normLGFLaw p.d, S20modGood p E FE h) (Ev : Set (Distribution p.d))
    (hEv : NullMeasurableSet Ev (normLGFLaw p.d))
    (hfib : ∀ h h', S20modGood p E FE h → S20modGood p E FE h' →
      E24SameInternal (E h).toExtMetric (E h').toExtMetric (s20modV p.d) → (h ∈ Ev ↔ h' ∈ Ev)) :
    ∃ F : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
        (ann 0 (1 / 4) (8 * p.d))] F ∧ Ev =ᵐ[normLGFLaw p.d] F := by
  have hd1 : 1 ≤ p.d := le_trans (by norm_num) p.dimension
  exact e24_localVersion_of_fiber p (J := s20modV p.d) (V := s20modV p.d) le_rfl 0 one_pos
    (s20mod_sphere_sub hd1) Ev hEv (S20modGood p E FE) hgood
    (fun h h' hg hg' hrec => hfib h h' hg hg' (s20mod_sameInternal hg hg' hrec))

/-! ### Crossings of closed shells in the annulus are local -/

/-- Two length metrics with Euclidean-continuous finite curves and the same internal metric on
a set containing a closed cubical shell have the same crossing of that shell. -/
theorem s20mod_cross_eq {E E' : LSCMetric (Space d)} (hL : E.toExtMetric.IsLength)
    (hL' : E'.toExtMetric.IsLength)
    (hc : ∀ (P : ℝ → Space d) (a b : ℝ), E.toExtMetric.IsCurve P a b →
      E.toExtMetric.len P a b < ⊤ → ContinuousOn P (Icc a b))
    (hc' : ∀ (P : ℝ → Space d) (a b : ℝ), E'.toExtMetric.IsCurve P a b →
      E'.toExtMetric.len P a b < ⊤ → ContinuousOn P (Icc a b))
    {V : Set (Space d)} (hS : E24SameInternal E.toExtMetric E'.toExtMetric V) (z : Space d)
    {a b : ℝ} (hab : a < b) (hV : cbox z b \ obox z a ⊆ V) :
    S13.cross E.toExtMetric z a b = S13.cross E'.toExtMetric z a b := by
  rw [S13.cross_eq_internalCross E hL (fun hP hl => hc _ 0 1 hP hl) z hab V hV,
    S13.cross_eq_internalCross E' hL' (fun hP hl => hc' _ 0 1 hP hl) z hab V hV]
  simp only [S13.internalCross, ExtMetric.internalSetDist, ExtMetric.internal,
    e24_internal_eq_of_sameInternal (subset_refl V) hS]

theorem s20mod_cross_eq_good {p : Parameters} {E : Rule p}
    {FE : DistOn (s20modV p.d) → ((s20modV p.d) × (s20modV p.d) → ℝ≥0∞)}
    {h h' : Distribution p.d} (hg : S20modGood p E FE h) (hg' : S20modGood p E FE h')
    (hS : E24SameInternal (E h).toExtMetric (E h').toExtMetric (s20modV p.d)) (z : Space p.d)
    {a b : ℝ} (hab : a < b) (hV : cbox z b \ obox z a ⊆ (s20modV p.d : Set (Space p.d))) :
    S13.cross (E h).toExtMetric z a b = S13.cross (E h').toExtMetric z a b :=
  s20mod_cross_eq hg.2.2.1 hg'.2.2.1 hg.2.2.2 hg'.2.2.2 hS z hab hV

/-- The closed shell `{a ≤ r ≤ b}` about a point `z` lies in the annulus when it stays in
`{1/2 ≤ |x|_∞ ≤ 5}`. -/
theorem s20mod_shell_sub_V (hd : 1 ≤ d) {z : Space d} {a b : ℝ} (hb : 0 ≤ b)
    (h1 : 1 / 2 ≤ s20Rad z - b) (h2 : s20Rad z + b ≤ 5) :
    cbox z b \ obox z a ⊆ (s20modV d : Set (Space d)) :=
  sdiff_subset.trans (s20mod_cbox_sub_V hd hb h1 h2)

/-- The level sets of the sup radius about the origin are the cubical spheres. -/
theorem s20mod_mem_lsph {x : Space d} {r : ℝ} (hr : 0 < r) (hx : s20Rad x = r) :
    x ∈ lsph (0 : Space d) r := by
  rw [← S13.level_linfDist_eq_lsph 0 hr]
  change linfDist 0 x = r
  rw [s20mod_linfDist_eq, sub_zero, hx]

theorem s20mod_le_of_cross {E : ExtMetric (Space d)} {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂)
    {x y : Space d} (hx : s20Rad x = r₂) (hy : s20Rad y = r₁) :
    S13.cross E 0 r₁ r₂ ≤ E (x, y) := by
  rw [E.comm]
  exact (iInf₂_le_of_le y (s20mod_mem_lsph h₁ hy)
    (iInf₂_le_of_le x (s20mod_mem_lsph h₂ hx) le_rfl))

/-! ### The deterministic inverse Hölder step with an explicit constant -/

/-- The grid points of depth `n` used for the shell `{1 ≤ r ≤ 4}`. -/
def S20modSite (d n : ℕ) (v : Fin d → ℤ) : Prop :=
  v ∈ S13.dyadicGrid d 4 n ∧ latPt ((2 : ℝ)⁻¹ ^ n / 4) v ∈ s20cShell d (3 / 4) (17 / 4)

/-- **Inverse Hölder from local dyadic crossings, deterministic constant.** If from depth `N` on
every grid crossing near the shell is at least `r^β`, then `‖x - y‖ ≤ 16(√d+1) 2^N D(x,y)^{1/β}` on
`{1 ≤ |x|_∞ ≤ 4}`: pairs at distance `≍ 2^{-n}` with `n ≥ N` pay the depth-`n` crossing, and
farther pairs pay the depth-`N` crossing. -/
theorem s20mod_invHolder_det (D : LSCMetric (Space d)) (hL : D.toExtMetric.IsLength)
    (hcont : ∀ {P : ℝ → Space d}, D.toExtMetric.IsCurve P 0 1 →
      D.toExtMetric.len P 0 1 < ⊤ → ContinuousOn P (Icc 0 1))
    {β : ℝ} (hβ : 0 < β) {N : ℕ}
    (hgood : ∀ n : ℕ, N ≤ n → ∀ v : Fin d → ℤ, S20modSite d n v →
      ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n) ^ β) ≤
        S13.cross D.toExtMetric (latPt ((2 : ℝ)⁻¹ ^ n / 4) v) ((2 : ℝ)⁻¹ ^ n)
          (2 * (2 : ℝ)⁻¹ ^ n)) :
    ∀ x ∈ s20cShell d 1 4, ∀ y ∈ s20cShell d 1 4,
      ENNReal.ofReal ‖x - y‖ ≤
        ENNReal.ofReal (16 * (Real.sqrt d + 1) * 2 ^ N) * D.toExtMetric (x, y) ^ β⁻¹ := by
  intro x hx y hy
  by_cases heq : x = y
  · simp [heq]
  set C₀ : ℝ := 16 * (Real.sqrt d + 1) with hC₀def
  have hs0 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hC₀ : 0 < C₀ := by positivity
  have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  have hxy8 : ‖x - y‖ ≤ Real.sqrt d * 8 := by
    apply HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le
    intro i
    have h1 := s20mod_abs_le_rad x i
    have h2 := s20mod_abs_le_rad y i
    have := abs_sub (x i) (y i)
    linarith [hx.2, hy.2]
  have hle1 : ‖x - y‖ / C₀ ≤ 1 := by
    rw [div_le_one hC₀]; nlinarith
  obtain ⟨n₀, hnlo, hnhi⟩ := exists_nat_pow_near_of_lt_one (div_pos hnorm hC₀) hle1
    (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
  set n := max n₀ N with hn
  have hr : 0 < (2 : ℝ)⁻¹ ^ n := by positivity
  have hpn : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ n₀ :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)
  have hlarge : 8 * (Real.sqrt d + 1) * ((2 : ℝ)⁻¹ ^ n) < ‖x - y‖ := by
    rw [pow_succ] at hnlo
    have ht := (lt_div_iff₀ hC₀).mp hnlo
    rw [hC₀def] at ht
    nlinarith
  have hnearScale : ‖x - y‖ ≤ C₀ * ((2 : ℝ)⁻¹ ^ n₀) :=
    (div_le_iff₀ hC₀).mp hnhi |>.trans_eq (mul_comm _ _)
  have hx4 : x ∈ cbox (0 : Space d) ((4 : ℕ) : ℝ) := by
    rw [s20_mem_cbox_iff (by norm_num), sub_zero]
    exact_mod_cast hx.2
  obtain ⟨v, hv, hvnear⟩ := S13.exists_dyadicGrid_near hx4 (n := n)
  set z := latPt ((2 : ℝ)⁻¹ ^ n / 4) v with hz
  have hr4 : (2 : ℝ)⁻¹ ^ n / 4 ≤ 1 / 4 := by
    have : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hzx : |s20Rad x - s20Rad z| ≤ (2 : ℝ)⁻¹ ^ n / 4 := by
    have h1 := s20mod_abs_rad_sub_le x z
    rw [s20mod_linfDist_eq] at hvnear
    linarith
  have hzshell : z ∈ s20cShell d (3 / 4) (17 / 4) := by
    rw [abs_le] at hzx
    exact ⟨by linarith [hx.1, hzx.2], by linarith [hx.2, hzx.1]⟩
  have hxrad : linfDist z x ≤ (2 : ℝ)⁻¹ ^ n := by linarith
  have hyrad : 2 * ((2 : ℝ)⁻¹ ^ n) ≤ linfDist z y := by
    by_contra hcon
    have hybox := (HigherDimLQGMetric.DGZ.linfDist_lt_iff (by positivity :
      0 < 2 * ((2 : ℝ)⁻¹ ^ n))).mp (lt_of_not_ge hcon)
    have hxbox := (HigherDimLQGMetric.DGZ.linfDist_lt_iff (by positivity :
      0 < (2 : ℝ)⁻¹ ^ n / 4)).mp hvnear
    have hnormle : ‖x - y‖ ≤ Real.sqrt d * (3 * ((2 : ℝ)⁻¹ ^ n)) := by
      apply HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le
      intro i
      have hxi := hxbox i
      change |x i - z i| < (2 : ℝ)⁻¹ ^ n / 4 at hxi
      have hyi := hybox i
      have htri : |x i - y i| ≤ |x i - z i| + |y i - z i| := by
        simpa only [abs_sub_comm (z i) (y i)] using abs_sub_le (x i) (z i) (y i)
      linarith
    nlinarith
  have hcost := (hgood n (le_max_right _ _) v ⟨hv, hzshell⟩).trans
    (S13.cross_le_dist_of_inside_outside D hL hcont z hr hxrad hyrad)
  have hroot : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) ≤ D.toExtMetric (x, y) ^ β⁻¹ := by
    have hh := ENNReal.rpow_le_rpow hcost (inv_pos.mpr hβ).le
    rw [← ENNReal.ofReal_rpow_of_pos hr, ENNReal.rpow_rpow_inv hβ.ne'] at hh
    exact hh
  have hshift : (2 : ℝ)⁻¹ ^ n₀ ≤ 2 ^ N * (2 : ℝ)⁻¹ ^ n := by
    have hle : n ≤ n₀ + N := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    have h1 : (2 : ℝ)⁻¹ ^ (n₀ + N) ≤ (2 : ℝ)⁻¹ ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
    have h2 : (2 : ℝ)⁻¹ ^ n₀ = 2 ^ N * (2 : ℝ)⁻¹ ^ (n₀ + N) := by
      rw [pow_add, ← mul_assoc, mul_comm ((2 : ℝ) ^ N), mul_assoc, ← mul_pow]
      norm_num
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  calc ENNReal.ofReal ‖x - y‖ ≤ ENNReal.ofReal (C₀ * 2 ^ N * ((2 : ℝ)⁻¹ ^ n)) := by
        apply ENNReal.ofReal_le_ofReal
        calc ‖x - y‖ ≤ C₀ * ((2 : ℝ)⁻¹ ^ n₀) := hnearScale
          _ ≤ C₀ * (2 ^ N * (2 : ℝ)⁻¹ ^ n) := mul_le_mul_of_nonneg_left hshift hC₀.le
          _ = C₀ * 2 ^ N * ((2 : ℝ)⁻¹ ^ n) := by ring
    _ = ENNReal.ofReal (C₀ * 2 ^ N) * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) :=
        ENNReal.ofReal_mul (by positivity)
    _ ≤ _ := mul_le_mul' le_rfl hroot

end PositiveQMetric
