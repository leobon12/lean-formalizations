import PositiveQMetric.Prelim.E24LocalVersion
import PositiveQMetric.Prelim.E24InternalTransfer
import PositiveQMetric.S18.B2_22

/-!
# E-24 round 4: locality of Lemma 13.29's capped-witness event (ASM-5 field 6)

For canonical `PreStrong` rules `D, E` and any profile `c`, the capped-witness event at
`(z, 64^j)` in the raw unit is a.e. equal to an event of the field restricted to the Euclidean
annulus `ann z (64^j/8) ((4√d+1) 64^j)` modulo constants, once it is null-measurable.

* `e24_cappedEvent_iff_recentered`: by the constant-shift Weyl identity
  (`s18b2_addConst_eq_scale`) and the scaling of capped witnesses
  (`s18_cappedWitness_translate`), the event is the capped witness of the recentred field
  `g = h - h_R(z)` in the unit `c_R`.
* PreStrong locality makes the internal metrics of `D g`, `E g` on the annulus functions of the
  recentred restriction; `e24_cappedWitness_of_sameInternal` makes the witness a function of
  those internal metrics; `e24_localVersion_of_fiber` (Lemma A.8 selection) gives the local
  version.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces

/-- The determining annulus at radius `R`: `ann z (R/8) ((4√d+1) R)` (Euclidean). -/
def e24Ann (d : ℕ) (z : Space d) (R : ℝ) : TopologicalSpace.Opens (Space d) :=
  ⟨HigherDimLQGMetric.ann z ((1 / 8 : ℝ) * R) ((4 * Real.sqrt d + 1) * R), by
    have hc : Continuous fun x : Space d => ‖x - z‖ := continuous_norm.comp
      (continuous_id.sub continuous_const)
    exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)⟩

theorem e24_capped_subset_ann {d : ℕ} (z : Space d) {R : ℝ} (hR : 0 < R) :
    cappedConstraint z R ⊆ (e24Ann d z R : Set (Space d)) := by
  intro x hx
  obtain ⟨h1, h2⟩ := hx
  have hn1 := cubicalRadius_le_norm (x - z)
  have hn2 := norm_le_sqrt_mul_cubicalRadius (x - z)
  have hs : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  refine ⟨by linarith, ?_⟩
  calc ‖x - z‖ ≤ Real.sqrt d * cubicalRadius (x - z) := hn2
    _ ≤ Real.sqrt d * (4 * R) := mul_le_mul_of_nonneg_left h2 hs
    _ < (4 * Real.sqrt d + 1) * R := by nlinarith

theorem e24_sphere_subset_ann {d : ℕ} (hd : 1 ≤ d) (z : Space d) {R : ℝ} (hR : 0 < R) :
    Metric.sphere z R ⊆ (e24Ann d z R : Set (Space d)) := by
  intro x hx
  rw [Metric.mem_sphere, dist_eq_norm] at hx
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd)
  exact ⟨by rw [hx]; linarith, by rw [hx]; nlinarith⟩

/-- **The capped event in terms of the recentred field.** -/
theorem e24_cappedEvent_iff_recentered (p : Parameters) (D E : Rule p) (c : ℝ → ℝ)
    (z : Space p.d) (R cc AH : ℝ) (h : Distribution p.d)
    (hDs : ∀ κ : ℝ, (D (HigherDimLQGMetric.addConst h κ)).toExtMetric =
      (D h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _))
    (hEs : ∀ κ : ℝ, (E (HigherDimLQGMetric.addConst h κ)).toExtMetric =
      (E h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _)) :
    h ∈ s18CappedEvent p D E c z R cc AH ↔
      CappedWitness
        (i11Metric D (HigherDimLQGMetric.addConst h (-HigherDimLQGMetric.sphereAvg h R z)))
        (i11Metric E (HigherDimLQGMetric.addConst h (-HigherDimLQGMetric.sphereAvg h R z)))
        z R cc (c R) AH := by
  set κ := HigherDimLQGMetric.sphereAvg h R z with hκ
  set g := HigherDimLQGMetric.addConst h (-κ) with hg
  set l := Real.exp (p.ξ.1 * κ) with hl
  have hl0 : 0 < l := Real.exp_pos _
  have hinv : l⁻¹ = Real.exp (p.ξ.1 * -κ) := by rw [hl, ← Real.exp_neg]; ring_nf
  have hprod : ∀ t : ℝ≥0∞, ENNReal.ofReal l * (ENNReal.ofReal l⁻¹ * t) = t := by
    intro t
    rw [← mul_assoc, ← ENNReal.ofReal_mul hl0.le, mul_inv_cancel₀ hl0.ne', ENNReal.ofReal_one,
      one_mul]
  -- `D h = l · D g`
  have hA : ∀ (M : Rule p), (∀ κ : ℝ, (M (HigherDimLQGMetric.addConst h κ)).toExtMetric =
      (M h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _)) →
      (∀ x y, i11Metric M h (x + 0, y + 0) = ENNReal.ofReal l * i11Metric M g (x, y)) ∧
      (∀ x y, i11Metric M g (x + 0, y + 0) = ENNReal.ofReal l⁻¹ * i11Metric M h (x, y)) := by
    intro M hM
    have he : ∀ x y, i11Metric M g (x, y) = ENNReal.ofReal l⁻¹ * i11Metric M h (x, y) := by
      intro x y
      have := congrArg (fun e : ExtMetric (Space p.d) => e (x, y)) (hM (-κ))
      simp only [ExtMetric.scale_apply] at this
      rw [hinv]
      exact this
    refine ⟨fun x y => ?_, fun x y => ?_⟩
    · rw [add_zero, add_zero, he, hprod]
    · rw [add_zero, add_zero, he]
  obtain ⟨hDf, hDb⟩ := hA D hDs
  obtain ⟨hEf, hEb⟩ := hA E hEs
  have hunit : i11RawUnit p c R z h = l * c R := by
    simp only [i11RawUnit, hl, hκ]; ring
  constructor
  · intro hW
    change CappedWitness (i11Metric D h) (i11Metric E h) z R cc (i11RawUnit p c R z h) AH at hW
    rw [hunit, show z = z + 0 by rw [add_zero]] at hW
    exact s18_cappedWitness_translate _ _ _ _ 0 z hl0 hDf hEf hW
  · intro hW
    change CappedWitness (i11Metric D h) (i11Metric E h) z R cc (i11RawUnit p c R z h) AH
    rw [hunit]
    have hW' : CappedWitness (i11Metric D g) (i11Metric E g) (z + 0) R cc
        (l⁻¹ * (l * c R)) AH := by
      rw [add_zero, ← mul_assoc, inv_mul_cancel₀ hl0.ne', one_mul]; exact hW
    exact s18_cappedWitness_translate _ _ _ _ 0 z (inv_pos.2 hl0) hDb hEb hW'

/-- **Locality of the capped-witness event, given its null-measurability.** -/
theorem e24_cappedEventLocal_of_meas (p : Parameters) {D E : Rule p} (hDpre : PreStrong p D)
    (hEpre : PreStrong p E) (c : ℝ → ℝ)
    (hmeas : ∀ (cc AH : ℝ) (z : Space p.d) (j : ℤ),
      NullMeasurableSet (s18CappedEvent p D E c z ((64 : ℝ) ^ j) cc AH) (i11Law p)) :
    E24CappedEventLocalInput p D E c (1 / 8) (4 * Real.sqrt p.d + 1) := by
  intro cc AH z j
  set R : ℝ := (64 : ℝ) ^ j with hRdef
  have hR : 0 < R := zpow_pos (by norm_num) j
  set J := e24Ann p.d z R with hJ
  let gf : Distribution p.d → Distribution p.d := fun ω =>
    HigherDimLQGMetric.addConst ω (-HigherDimLQGMetric.sphereAvg ω R z)
  have hid := (i11_isNormalizedLGF_id p).1
  have hgf : HigherDimLQGMetric.IsWholeSpaceLGF gf (i11Law p) :=
    hid.addConst (HigherDimLQGMetric.measurable_sphereAvg_left R z).neg
  obtain ⟨FD, -, hFD⟩ := hDpre.locality (i11Law p) gf hgf.isLGFPlusCont J
  obtain ⟨FE, -, hFE⟩ := hEpre.locality (i11Law p) gf hgf.isLGFPlusCont J
  have hscale : ∀ M : Rule p, PreStrong p M → ∀ᵐ h ∂i11Law p, ∀ κ : ℝ,
      (M (HigherDimLQGMetric.addConst h κ)).toExtMetric =
        (M h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _) := by
    intro M hM
    filter_upwards [hM.weyl (i11Law p) id hid.isLGFPlusCont,
      hM.length (i11Law p) id hid.isLGFPlusCont] with h hW hL κ
    exact s18b2_addConst_eq_scale (fun g => (M g).toExtMetric) h (fun f x y => hW f x y) hL κ
  let Good : Distribution p.d → Prop := fun h =>
    (∀ κ : ℝ, (D (HigherDimLQGMetric.addConst h κ)).toExtMetric =
        (D h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _)) ∧
    (∀ κ : ℝ, (E (HigherDimLQGMetric.addConst h κ)).toExtMetric =
        (E h).toExtMetric.scale (Real.exp (p.ξ.1 * κ)) (Real.exp_pos _)) ∧
    (∀ q : J × J, internal (D (gf h)) J q.1 q.2 = FD (HigherDimLQGMetric.restrictTo J (gf h)) q) ∧
    (∀ q : J × J, internal (E (gf h)) J q.1 q.2 = FE (HigherDimLQGMetric.restrictTo J (gf h)) q)
  have hGood : ∀ᵐ h ∂i11Law p, Good h := by
    filter_upwards [hscale D hDpre, hscale E hEpre, hFD, hFE] with h h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hsame : ∀ (M : Rule p) (F : HigherDimLQGMetric.DistOn J → (J × J → ℝ≥0∞)) (h h' : Distribution p.d),
      (∀ q : J × J, internal (M (gf h)) J q.1 q.2 = F (HigherDimLQGMetric.restrictTo J (gf h)) q) →
      (∀ q : J × J, internal (M (gf h')) J q.1 q.2 =
        F (HigherDimLQGMetric.restrictTo J (gf h')) q) →
      e24Recentered J z R h = e24Recentered J z R h' →
      E24SameInternal (M (gf h)).toExtMetric (M (gf h')).toExtMetric (J : Set (Space p.d)) := by
    intro M F h h' hh hh' hrec x hx y hy
    have e1 := hh (⟨x, hx⟩, ⟨y, hy⟩)
    have e2 := hh' (⟨x, hx⟩, ⟨y, hy⟩)
    have hrec' : HigherDimLQGMetric.restrictTo J (gf h) = HigherDimLQGMetric.restrictTo J (gf h') :=
      hrec
    rw [hrec'] at e1
    exact e1.trans e2.symm
  refine e24_localVersion_of_fiber p (V := J) le_rfl z hR (e24_sphere_subset_ann (by have := p.dimension; omega) z hR) _
    (hmeas cc AH z j) Good hGood ?_
  intro h h' hg hg' hrec
  rw [e24_cappedEvent_iff_recentered p D E c z R cc AH h hg.1 hg.2.1,
    e24_cappedEvent_iff_recentered p D E c z R cc AH h' hg'.1 hg'.2.1]
  have hDs := hsame D FD h h' hg.2.2.1 hg'.2.2.1 hrec
  have hEs := hsame E FE h h' hg.2.2.2 hg'.2.2.2 hrec
  constructor
  · exact e24_cappedWitness_of_sameInternal (e24_capped_subset_ann z hR) hDs hEs
  · exact e24_cappedWitness_of_sameInternal (e24_capped_subset_ann z hR) hDs.symm hEs.symm

end PositiveQMetric
