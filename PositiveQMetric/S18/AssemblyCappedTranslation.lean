import PositiveQMetric.Interfaces.TranslationLaw
import PositiveQMetric.S18.AssemblyTrial
import PositiveQMetric.Interfaces.I11CanonicalRigidity

/-!
# The translation law for capped-witness events of canonical pairs (XR-F04's `hlaw`)

TRANS-1 (`Interfaces/TranslationLaw*.lean`) proves the translation law for
**buffered**-witness events. `capped_levels_transport` (AssemblyTrial, XR-F04)
needs it for the **capped** witnesses of Lemma 13.29 at the trial centres
(`hlaw`). This file runs TRANS-1's argument for `CappedWitness`:

* `s18_cappedWitness_translate` (deterministic): if `A(x+v,y+v) = l A'(x,y)` and
  `B(x+v,y+v) = l B'(x,y)` with `l > 0`, a capped witness of `(A,B)` at centre
  `z+v` with unit `l s` gives a capped witness of `(A',B')` at centre `z` with
  unit `s` (time rescaled by `l⁻¹`; translation preserves the cubical radius);
* `s18_cappedEvent_le`, `s18_cappedEvent_translate_eq`: for canonical `D, E`, every
  raw profile `c` and radius `R > 0`, the capped-witness event at centre `z` with
  unit `c_R e^{ξ h_R(z)}` has the probability of the centred one, i.e. of
  PR-SV-18-B's `S18CappedProbability` (`s18_cappedEvent_eq_cappedProbability`).

With it, `hlaw` of `capped_levels_transport` holds with equality for the trial
copies of the capped event (`hlaw_canonical`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces

/-- **Translation of a capped witness.** -/
theorem s18_cappedWitness_translate {d : ℕ} (A B A' B' : ExtMetric (Space d)) (v z : Space d)
    {r l : ℝ} (hl : 0 < l)
    (hA : ∀ x y, A (x + v, y + v) = ENNReal.ofReal l * A' (x, y))
    (hB : ∀ x y, B (x + v, y + v) = ENNReal.ofReal l * B' (x, y))
    {c s AH : ℝ} (hW : CappedWitness A B (z + v) r c (l * s) AH) :
    CappedWitness A' B' z r c s AH := by
  set e : Space d ≃ Space d := Equiv.addRight v with he
  have hAe : ∀ x y, A (e x, e y) = ENNReal.ofReal l * A' (x, y) := fun x y => hA x y
  have hBe : ∀ x y, B (e x, e y) = ENNReal.ofReal l * B' (x, y) := fun x y => hB x y
  have hK : cappedConstraint (z + v) r = e '' cappedConstraint z r :=
    (tl_addRight_image_cappedConstraint v z r).symm
  unfold CappedWitness at hW
  rw [hK] at hW
  obtain ⟨a, b, P, u, w, hab, ⟨hcurve, hgeo⟩, hunit, hcont, hlenAH, hPa, hPb, hau, huw, hwb,
    hPu, hPw, hmid, hwit⟩ := hW
  set f : ℝ → Space d := fun t => (P t : Space d) with hf
  have hL : ∀ τ : ℝ, l * (τ / l) = τ := fun τ => by field_simp
  have hmem : ∀ τ : ℝ, e.symm (f (l * τ)) ∈ cappedConstraint z r := fun τ => by
    have h : f (l * τ) ∈ e '' cappedConstraint z r := (P (l * τ)).2
    rw [Equiv.image_eq_preimage_symm] at h
    exact h
  let P' : ℝ → cappedConstraint z r := fun τ => ⟨e.symm (f (l * τ)), hmem τ⟩
  have hP'val : (fun τ => (P' τ : Space d)) = fun τ => e.symm (f (l * τ)) := rfl
  have hrad : ∀ x : Space d, cubicalRadius (e.symm x - z) = cubicalRadius (x - (z + v)) := by
    intro x
    congr 1
    simp only [he, Equiv.addRight_symm_apply]
    abel
  have hP'rad : ∀ τ : ℝ, cubicalRadius ((P' τ : Space d) - z) =
      cubicalRadius ((P (l * τ) : Space d) - (z + v)) := fun τ => hrad _
  have hinv : ENNReal.ofReal l⁻¹ * ENNReal.ofReal l = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hl.le), inv_mul_cancel₀ hl.ne', ENNReal.ofReal_one]
  have hint : ∀ (M M' : ExtMetric (Space d)),
      (∀ x y, M (e x, e y) = ENNReal.ofReal l * M' (x, y)) → ∀ τ₁ τ₂ : ℝ,
      M.internal (e '' cappedConstraint z r) (P (l * τ₁), P (l * τ₂)) =
        ENNReal.ofReal l * M'.internal (cappedConstraint z r) (P' τ₁, P' τ₂) := by
    intro M M' hM τ₁ τ₂
    unfold ExtMetric.internal
    have h := tl_internal_equiv M M' e hl hM (cappedConstraint z r)
      (e.symm (f (l * τ₁))) (e.symm (f (l * τ₂)))
    rw [e.apply_symm_apply, e.apply_symm_apply] at h
    exact h
  have hdivle : ∀ {x y : ℝ}, x ≤ y → x / l ≤ y / l := fun h => div_le_div_of_nonneg_right h hl.le
  have hab' : a / l ≤ b / l := hdivle hab
  refine ⟨a / l, b / l, P', u / l, w / l, hab', ⟨⟨hab', ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_, hdivle hau,
    div_lt_div_of_pos_right huw hl, hdivle hwb, ?_, ?_, ?_, ?_⟩
  · -- metric continuity
    rw [hP'val]
    apply tl_continuousOn_equiv A A' e hl hAe f
    rw [hL, hL]
    exact hcurve.2
  · -- geodesic length
    rw [hP'val, tl_len_equiv A A' e hl hAe f hab', hL, hL, hgeo]
    have h := hint A A' hAe (a / l) (b / l)
    rw [hL, hL] at h
    rw [h, ← mul_assoc, hinv, one_mul]
  · -- unit speed
    rw [hasUnitSpeedOn_Icc_iff'] at hunit ⊢
    intro x y hx hxy hy
    have hx' : a ≤ l * x := by
      have := mul_le_mul_of_nonneg_left hx hl.le; rwa [hL] at this
    have hy' : l * y ≤ b := by
      have := mul_le_mul_of_nonneg_left hy hl.le; rwa [hL] at this
    have hlxy : l * x ≤ l * y := mul_le_mul_of_nonneg_left hxy hl.le
    have h := tl_len_equiv A A' e hl hAe f hxy
    unfold ExtMetric.len at h
    rw [hP'val, h, hunit (l * x) (l * y) hx' hlxy hy', ← ENNReal.ofReal_mul (inv_nonneg.2 hl.le)]
    congr 1
    field_simp
  · -- Euclidean continuity
    rw [hP'val]
    have hdist : ∀ a b : Space d, dist (e.symm a) (e.symm b) = dist a b := fun a b => by
      simp only [he, Equiv.addRight_symm_apply, ← sub_eq_add_neg, dist_sub_right]
    have hecont : Continuous (e.symm : Space d → Space d) :=
      (Isometry.of_dist_eq hdist).continuous
    have hmaps : MapsTo (fun τ : ℝ => l * τ) (Icc (a / l) (b / l)) (Icc a b) := fun τ hτ => by
      constructor
      · have := mul_le_mul_of_nonneg_left hτ.1 hl.le; rwa [hL] at this
      · have := mul_le_mul_of_nonneg_left hτ.2 hl.le; rwa [hL] at this
    exact hecont.comp_continuousOn
      (hcont.comp (show Continuous fun τ : ℝ => l * τ from
        continuous_const.mul continuous_id).continuousOn hmaps)
  · -- length bound
    rw [div_sub_div_same, div_le_iff₀ hl]
    nlinarith [hlenAH]
  · rw [hP'rad, hL]; exact hPa
  · rw [hP'rad, hL]; exact hPb
  · rw [hP'rad, hL]; exact hPu
  · rw [hP'rad, hL]; exact hPw
  · intro t ht
    rw [hP'rad]
    apply hmid
    constructor
    · have := mul_le_mul_of_nonneg_left ht.1 hl.le; rwa [hL] at this
    · have := mul_le_mul_of_nonneg_left ht.2 hl.le; rwa [hL] at this
  · -- the witness inequality
    have huw' : u / l ≤ w / l := hdivle huw.le
    have hlen := tl_len_equiv A A' e hl hAe f huw'
    rw [hL, hL] at hlen
    have h := hint B B' hBe (u / l) (w / l)
    rw [hL, hL] at h
    change ENNReal.ofReal c * A'.len (fun τ => (P' τ : Space d)) (u / l) (w / l) <
      B'.internal (cappedConstraint z r) (P' (u / l), P' (w / l))
    rw [hP'val, hlen]
    change ENNReal.ofReal c * A.len f u w < B.internal (e '' cappedConstraint z r) (P u, P w) at hwit
    rw [h] at hwit
    have hl0 : ENNReal.ofReal l⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 hl)).ne'
    have hlt := ENNReal.mul_lt_mul_left hl0 ENNReal.ofReal_ne_top hwit
    calc ENNReal.ofReal c * (ENNReal.ofReal l⁻¹ * A.len f u w)
        = (ENNReal.ofReal c * A.len f u w) * ENNReal.ofReal l⁻¹ := by ring
      _ < (ENNReal.ofReal l * B'.internal (cappedConstraint z r) (P' (u / l), P' (w / l))) *
            ENNReal.ofReal l⁻¹ :=
          hlt
      _ = B'.internal (cappedConstraint z r) (P' (u / l), P' (w / l)) := by
          rw [mul_comm, ← mul_assoc, hinv, one_mul]

/-- The capped-witness event of `(D,E)` at centre `w`, radius `R`, threshold `cc`,
with the raw unit `c_R e^{ξ h_R(w)}`. -/
def s18CappedEvent (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (w : Space p.d)
    (R cc AH : ℝ) : Set (Distribution p.d) :=
  {h | CappedWitness (i11Metric D h) (i11Metric E h) w R cc (i11RawUnit p c R w h) AH}

/-- **One translation step for capped events** (canonical pairs, `R > 0`). -/
theorem s18_cappedEvent_le (p : Parameters) {D E : Rule p} (hD : Canonical p D)
    (hE : Canonical p E) (c : ℝ → ℝ) {w w' v : Space p.d} (hw : w' + v = w) {R : ℝ}
    (hR : 0 < R) (cc AH : ℝ) :
    i11Law p (s18CappedEvent p D E c w R cc AH) ≤ i11Law p (s18CappedEvent p D E c w' R cc AH) := by
  have hsub : ∀ᵐ h ∂i11Law p, h ∈ s18CappedEvent p D E c w R cc AH →
      h ∈ tlShift v ⁻¹' s18CappedEvent p D E c w' R cc AH := by
    filter_upwards [tl_canonical_shift p hD v, tl_canonical_shift p hE v,
      tl_ae_sphereAvg_shift p v w hR] with h hDh hEh hu hW
    have hw' : w - v = w' := by rw [← hw, add_sub_cancel_right]
    have hunit : i11RawUnit p c R w h =
        Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h 1 v) *
          i11RawUnit p c R w' (tlShift v h) := by
      unfold i11RawUnit
      rw [hu, hw', mul_add, Real.exp_add]
      ring
    change CappedWitness (i11Metric D h) (i11Metric E h) w R cc (i11RawUnit p c R w h) AH at hW
    rw [hunit, ← hw] at hW
    exact s18_cappedWitness_translate (i11Metric D h) (i11Metric E h)
      (i11Metric D (tlShift v h)) (i11Metric E (tlShift v h)) v w' (Real.exp_pos _)
      (fun x y => hDh x y) (fun x y => hEh x y) hW
  calc i11Law p (s18CappedEvent p D E c w R cc AH)
      ≤ i11Law p (tlShift v ⁻¹' s18CappedEvent p D E c w' R cc AH) := measure_mono_ae hsub
    _ ≤ (i11Law p).map (tlShift v) (s18CappedEvent p D E c w' R cc AH) :=
        Measure.le_map_apply (tl_measurable_shift v).aemeasurable _
    _ = i11Law p (s18CappedEvent p D E c w' R cc AH) := by rw [tl_map_shift p v]

/-- **The translation law for capped events at every centre.** -/
theorem s18_cappedEvent_translate_eq (p : Parameters) {D E : Rule p} (hD : Canonical p D)
    (hE : Canonical p E) (c : ℝ → ℝ) (z : Space p.d) {R : ℝ} (hR : 0 < R) (cc AH : ℝ) :
    i11Law p (s18CappedEvent p D E c z R cc AH) = i11Law p (s18CappedEvent p D E c 0 R cc AH) :=
  le_antisymm (s18_cappedEvent_le p hD hE c (zero_add z) hR cc AH)
    (s18_cappedEvent_le p hD hE c (add_neg_cancel z) hR cc AH)

/-- The capped event at any centre has PR-SV-18-B's centred capped probability. -/
theorem s18_cappedEvent_eq_cappedProbability (p : Parameters) {D E : Rule p}
    (hD : Canonical p D) (hE : Canonical p E) (c : ℝ → ℝ) (z : Space p.d) {R : ℝ} (hR : 0 < R)
    (cc AH : ℝ) :
    i11Law p (s18CappedEvent p D E c z R cc AH) =
      S18CappedProbability (i11Law p) (i11Metric D) (i11Metric E)
        (fun R h => i11RawUnit p c R 0 h) AH cc R :=
  s18_cappedEvent_translate_eq p hD hE c z hR cc AH

/-- **XR-F04's `hlaw` for canonical pairs**: trial copies of the capped event at
arbitrary trial centres `zc j b i`, radius `64^j`, satisfy the law hypothesis of
`capped_levels_transport` (with equality). -/
theorem hlaw_canonical (p : Parameters) {D E : Rule p} (hD : Canonical p D)
    (hE : Canonical p E) (c : ℝ → ℝ) {κ : Type*} {n : ℕ} (Bx : Finset κ)
    (zc : ℤ → κ → Fin n → Space p.d) (cc AH : ℝ) :
    ∀ j : ℤ, ∀ b ∈ Bx, ∀ i,
      S18CappedProbability (i11Law p) (i11Metric D) (i11Metric E)
          (fun R h => i11RawUnit p c R 0 h) AH cc ((64 : ℝ) ^ j) ≤
        i11Law p (s18CappedEvent p D E c (zc j b i) ((64 : ℝ) ^ j) cc AH) := by
  intro j b _ i
  rw [s18_cappedEvent_eq_cappedProbability p hD hE c (zc j b i)
    (zpow_pos (by norm_num) j) cc AH]

/-- **XR-F04 for canonical pairs**: PR-SV-18-B's transport field at the capped
good levels, with the trial copies of the capped event taken at the trial
centres `zc j b i` (radius `64^j`, reverse order `(E,D)`, threshold `b₂`) and the
law hypothesis discharged by the capped translation law. The remaining
hypotheses are the strict-witness, Weyl-transfer, fine-independence and
restoration inclusions at the trial radius. -/
theorem capped_levels_transport_canonical (p : Parameters) {D E : Rule p}
    (hD : Canonical p D) (hE : Canonical p E) (c : ℝ → ℝ) {ARev pRev b₂ : ℝ}
    (hp : 0 < pRev) (hp1 : pRev ≤ 1) (σ : ℤ) {κ : Type*} (Bx : Finset κ) (hBx : Bx.Nonempty)
    {n : ℕ} (hn : 0 < n) {ζ : ℝ} (hζ : 0 < ζ) (zc : ℤ → κ → Fin n → Space p.d)
    (B₁ B₂ : ℤ → κ → Fin n → Set (Distribution p.d))
    (Wfull Wfine O O' M : ℤ → κ → Fin n → Set (Distribution p.d))
    (Mark : ℤ → κ → Set (Distribution p.d))
    (hB₁ : ∀ j ∈ S18CappedGoodLevels (i11Law p) (i11Metric E) (i11Metric D)
      (fun R h => i11RawUnit p c R 0 h) ARev pRev b₂, ∀ b ∈ Bx, ∀ i,
      i11Law p (B₁ j b i) ≤ ENNReal.ofReal (pRev / 8))
    (hB₂ : ∀ j ∈ S18CappedGoodLevels (i11Law p) (i11Metric E) (i11Metric D)
      (fun R h => i11RawUnit p c R 0 h) ARev pRev b₂, ∀ b ∈ Bx, ∀ i,
      i11Law p (B₂ j b i) ≤ ENNReal.ofReal (pRev / 8))
    (h1330 : ∀ j ∈ S18CappedGoodLevels (i11Law p) (i11Metric E) (i11Metric D)
      (fun R h => i11RawUnit p c R 0 h) ARev pRev b₂, ∀ b ∈ Bx, ∀ i,
      s18CappedEvent p E D c (zc j b i) ((64 : ℝ) ^ j) b₂ ARev ⊆
        Wfull j b i ∪ B₁ j b i ∪ B₂ j b i)
    (hO' : ∀ j ∈ S18CappedGoodLevels (i11Law p) (i11Metric E) (i11Metric D)
      (fun R h => i11RawUnit p c R 0 h) ARev pRev b₂, ∀ b ∈ Bx, ∀ i,
      i11Law p (O' j b i)ᶜ ≤ ENNReal.ofReal (3 * pRev / 4 / 2))
    (hweyl : ∀ j ∈ S18CappedGoodLevels (i11Law p) (i11Metric E) (i11Metric D)
      (fun R h => i11RawUnit p c R 0 h) ARev pRev b₂, ∀ b ∈ Bx, ∀ i,
      Wfull j b i ∩ O' j b i ⊆ Wfine j b i)
    (hmeas : ∀ j b i, MeasurableSet (Wfine j b i))
    (hind : ∀ j ∈ S18CappedGoodLevels (i11Law p) (i11Metric E) (i11Metric D)
      (fun R h => i11RawUnit p c R 0 h) ARev pRev b₂, ∀ b ∈ Bx,
      ProbabilityTheory.iIndepSet (Wfine j b) (i11Law p))
    (hO : ∀ j ∈ S18CappedGoodLevels (i11Law p) (i11Metric E) (i11Metric D)
      (fun R h => i11RawUnit p c R 0 h) ARev pRev b₂, ∀ b ∈ Bx, ∀ i,
      i11Law p (O j b i)ᶜ ≤ ENNReal.ofReal (ζ / Bx.card / (4 * n)))
    (hrestore : ∀ j ∈ S18CappedGoodLevels (i11Law p) (i11Metric E) (i11Metric D)
      (fun R h => i11RawUnit p c R 0 h) ARev pRev b₂, ∀ b ∈ Bx, ∀ i,
      Wfine j b i ∩ O j b i ⊆ M j b i)
    (hMark : ∀ j ∈ S18CappedGoodLevels (i11Law p) (i11Metric E) (i11Metric D)
      (fun R h => i11RawUnit p c R 0 h) ARev pRev b₂, ∀ b ∈ Bx, ∀ i, M j b i ⊆ Mark (j + σ) b)
    (htrials : (1 - 3 * pRev / 8) ^ n ≤ ζ / Bx.card / 4) :
    ∀ j ∈ S18CappedGoodLevels (i11Law p) (i11Metric E) (i11Metric D)
      (fun R h => i11RawUnit p c R 0 h) ARev pRev b₂,
      j + σ ∈ {J : ℤ | i11Law p (⋃ b ∈ Bx, (Mark J b)ᶜ) ≤ ENNReal.ofReal (ζ / 2)} :=
  capped_levels_transport (i11Law p) (i11Metric E) (i11Metric D)
    (fun R h => i11RawUnit p c R 0 h) hp hp1 σ Bx hBx hn hζ
    (fun j b i => s18CappedEvent p E D c (zc j b i) ((64 : ℝ) ^ j) b₂ ARev) B₁ B₂ Wfull Wfine
    O O' M Mark (hlaw_canonical p hE hD c Bx zc b₂ ARev) hB₁ hB₂ h1330 hO' hweyl hmeas hind hO
    hrestore hMark htrials

end PositiveQMetric

#print axioms PositiveQMetric.s18_cappedWitness_translate
#print axioms PositiveQMetric.s18_cappedEvent_le
#print axioms PositiveQMetric.s18_cappedEvent_translate_eq
#print axioms PositiveQMetric.s18_cappedEvent_eq_cappedProbability
#print axioms PositiveQMetric.hlaw_canonical
#print axioms PositiveQMetric.capped_levels_transport_canonical
