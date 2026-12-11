import PositiveQMetric.S18.O1Place
import PositiveQMetric.S18.O1LimCoupling
import PositiveQMetric.S18.C7ProfBridge
import PositiveQMetric.Interfaces.TranslationLawCanonical

/-!
# O1-Place, part 4: the placement input of the coupling (`O1LimPlacementInput` for `o1cfgAt`)

O1-Lim's §N4.4 (`o1lim_coupling`, `S18/O1LimCoupling.lean`) runs over a placement map with the named input
`O1LimPlacementInput p cfgAt R`. This file proves it for N4.1's placement map `o1cfgAt p D E c ann E0 a C₀ H`, at
every set `R` of positive levels and every centre, from one named input about the bits.

* **Metric coordinates** (`o1cfg_placed_identity`): for a canonical rule `E` with the centre-0 rescaling identity
  `E_h(r x, r y) = c(r) e^{ξ h_r(0)} E'(N_r h)(x, y)` (`I11RescalingProfile`), almost surely
  `E_h(w + r x, w + r y) = s_r(w) · E'(N_r(T_w h))(x, y)` with the raw unit `s_r(w) = c(r) e^{ξ h_r(w)}`, where
  `T_w h = h(· + w) − h_1(w)` (`tlShift`). Ingredients: the translation identity of canonical rules
  (`tl_canonical_shift`), the law of `T_w` (`tl_map_shift`), and the sphere-average shift
  (`tl_ae_sphereAvg_shift`). Hence `B = E'(T h)` and `A = θ · D'(T h)` a.s., `T = N_r ∘ T_w` law-preserving,
  `θ = c_D(r)/c(r) ∈ [Kc⁻¹, Kc]` (`c7r_profileBridge_holds`).
* **Bits** (`o1cfgAt_bit_iff_placed`): bit `i` of the configuration is EXACTLY the success of the placed annulus
  `(w + r x_i, r ρ_i)` for `E_h` at its own raw unit, with the placed anchors — by the affine covariance of
  successful annuli (`o1cfg_annSucc_map_iff`: crossings, lengths and routes are carried by `x ↦ w + r x`, which
  multiplies distances by the unit). The bits are a.e.-measurable as soon as these placed events are
  null-measurable: the named input `O1AnnSuccNullMeasInput`.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces

/-! ## §1. Affine covariance of a successful annulus -/

section AnnSucc

variable {d : ℕ}

/-- **Successful annuli are carried by a similarity.** If `φ` multiplies cubical radii by `r > 0` and
`M(φ x, φ y) = l · N(x, y)` (`l > 0`), a successful annulus of `N` at `(x₀, ρ)` with anchors `Anc` and unit `s` is a
successful annulus of `M` at `(φ x₀, r ρ)` with anchors `φ(Anc)` and unit `l s`. -/
theorem o1cfg_annSucc_map {M N : ExtMetric (Space d)} (φ : Space d ≃ Space d) {r l : ℝ} (hr : 0 < r)
    (hl : 0 < l) (hcr : ∀ a b, cubicalRadius (φ a - φ b) = r * cubicalRadius (a - b))
    (hMN : ∀ x y, M (φ x, φ y) = ENNReal.ofReal l * N (x, y))
    {x₀ : Space d} {ρ : ℝ} {Anc : Set (Space d)} {s a C₀ H : ℝ}
    (h : O1AnnSucc N x₀ ρ Anc s a C₀ H) :
    O1AnnSucc M (φ x₀) (r * ρ) (φ '' Anc) (l * s) a C₀ H := by
  obtain ⟨h1, h2, h3⟩ := h
  have hwork : φ '' o1Work x₀ ρ ⊆ o1Work (φ x₀) (r * ρ) := by
    rintro _ ⟨v, ⟨hv1, hv2⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hcr]
      nlinarith
    · rw [hcr]
      nlinarith
  have hroute : ∀ {S S' : Set (Space d)} {q q' : Space d} {L : ℝ≥0∞}, φ '' S ⊆ S' →
      O1Route N S q q' L → O1Route M S' (φ q) (φ q') (ENNReal.ofReal l * L) := by
    rintro S S' q q' L hS ⟨γ, hγS, hγL⟩
    refine ⟨o1plPath hMN γ, fun t => ?_, ?_⟩
    · rw [o1plPath_apply]
      exact hS (mem_image_of_mem φ (hγS t))
    · rw [o1pl_pathLength_map]
      gcongr
  have hlen : ∀ (P : ℝ → Space d) (a' b' : ℝ),
      M.len P a' b' = ENNReal.ofReal l * N.len (φ.symm ∘ P) a' b' := fun P a' b' =>
    o1pl_len_symm hMN P a' b'
  have hcross : ∀ {P : ℝ → Space d} {a' b' : ℝ}, O1Crosses M (φ x₀) (r * ρ) P a' b' →
      O1Crosses N x₀ ρ (φ.symm ∘ P) a' b' := by
    intro P a' b' hP
    obtain ⟨hc, hfin, hmaps, hend⟩ := hP
    have hcr' : ∀ v, cubicalRadius (P v - φ x₀) = r * cubicalRadius (φ.symm (P v) - x₀) := fun v => by
      rw [← hcr, φ.apply_symm_apply]
    refine ⟨o1pl_isCurve_symm hl hMN hc, ?_, ?_, ?_⟩
    · rw [hlen] at hfin
      exact o1cfg_ofReal_mul_lt_top hl hfin
    · intro t ht
      obtain ⟨hb1, hb2⟩ := hmaps ht
      rw [hcr'] at hb1 hb2
      show ρ ≤ cubicalRadius (φ.symm (P t) - x₀) ∧ cubicalRadius (φ.symm (P t) - x₀) ≤ 2 * ρ
      constructor
      · nlinarith
      · nlinarith
    · simp only [Function.comp_apply]
      rcases hend with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [hcr'] at e1 e2
        refine Or.inl ⟨mul_left_cancel₀ hr.ne' e1, mul_left_cancel₀ hr.ne' ?_⟩
        rw [e2]
        ring
      · rw [hcr'] at e1 e2
        refine Or.inr ⟨mul_left_cancel₀ hr.ne' e1, mul_left_cancel₀ hr.ne' ?_⟩
        rw [e2]
        ring
  refine ⟨fun P a' b' hP => ?_, fun q hq q' hq' => ?_, fun P a' b' hP q hq => ?_⟩
  · rw [hlen, show a * (l * s) = l * (a * s) by ring, ENNReal.ofReal_mul hl.le]
    gcongr
    exact h1 _ _ _ (hcross hP)
  · obtain ⟨q₁, hq₁, rfl⟩ := hq
    obtain ⟨q₂, hq₂, rfl⟩ := hq'
    have := hroute hwork (h2 q₁ hq₁ q₂ hq₂)
    rwa [← ENNReal.ofReal_mul hl.le, show l * (H * s) = H * (l * s) by ring] at this
  · obtain ⟨q₁, hq₁, rfl⟩ := hq
    obtain ⟨t, ht, hR⟩ := h3 _ _ _ (hcross hP) q₁ hq₁
    refine ⟨t, ht, ?_⟩
    have := hroute hwork hR
    rw [Function.comp_apply, φ.apply_symm_apply] at this
    convert this using 1
    rw [hlen, show H * (l * s) = l * (H * s) by ring, ENNReal.ofReal_mul hl.le]
    ring

/-- **Affine covariance of successful annuli** (both directions). -/
theorem o1cfg_annSucc_map_iff {M N : ExtMetric (Space d)} (φ : Space d ≃ Space d) {r l : ℝ} (hr : 0 < r)
    (hl : 0 < l) (hcr : ∀ a b, cubicalRadius (φ a - φ b) = r * cubicalRadius (a - b))
    (hMN : ∀ x y, M (φ x, φ y) = ENNReal.ofReal l * N (x, y))
    (x₀ : Space d) (ρ : ℝ) (Anc : Set (Space d)) (s a C₀ H : ℝ) :
    O1AnnSucc N x₀ ρ Anc s a C₀ H ↔ O1AnnSucc M (φ x₀) (r * ρ) (φ '' Anc) (l * s) a C₀ H := by
  refine ⟨o1cfg_annSucc_map φ hr hl hcr hMN, fun h => ?_⟩
  have hcr' : ∀ a b, cubicalRadius (φ.symm a - φ.symm b) = r⁻¹ * cubicalRadius (a - b) := by
    intro a b
    have e := hcr (φ.symm a) (φ.symm b)
    rw [φ.apply_symm_apply, φ.apply_symm_apply] at e
    rw [e, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  have hNM : ∀ x y, N (φ.symm x, φ.symm y) = ENNReal.ofReal l⁻¹ * M (x, y) := by
    intro x y
    rw [o1pl_dist_symm hMN x y, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hl.le),
      inv_mul_cancel₀ hl.ne', ENNReal.ofReal_one, one_mul]
  have := o1cfg_annSucc_map φ.symm (inv_pos.2 hr) (inv_pos.2 hl) hcr' hNM h
  rwa [φ.symm_apply_apply, inv_mul_cancel_left₀ hr.ne', φ.symm_image_image,
    inv_mul_cancel_left₀ hl.ne'] at this

end AnnSucc

/-! ## §2. The bits are the placed success events -/

/-- **Bit `i` of the configuration is the success of the placed annulus** `(w + r x_i, r ρ_i)` for `E_h`, with the
placed anchors and the annulus' own raw unit (the success clause of `o1DensEvent`), whenever the raw unit at
`(w, r)` is positive. -/
theorem o1cfgAt_bit_iff_placed (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (ann : ℕ → Space p.d × ℝ)
    (E0 : Finset (Space p.d)) (a C₀ H : ℝ) {r : ℝ} (hr : 0 < r) (w : Space p.d) (h : Distribution p.d)
    (hs : 0 < i11RawUnit p c r w h) (i : ℕ) :
    (o1cfgAt p D E c ann E0 a C₀ H r w h).bit i = true ↔
      O1AnnSucc (i11Metric E h) (t18o1Pt w r (ann i).1) (r * (ann i).2)
        ((fun e => t18o1Pt w r ((ann i).1 + (ann i).2 • e)) '' (E0 : Set (Space p.d)))
        (i11RawUnit p c (r * (ann i).2) (t18o1Pt w r (ann i).1) h) a C₀ H := by
  rw [o1cfgAt_bit]
  have hB := o1cfgAt_relB p D E c ann E0 a C₀ H hr.ne' w h hs
  have hcr : ∀ a b, cubicalRadius ((t18o1Aff w hr.ne').toEquiv a - (t18o1Aff w hr.ne').toEquiv b) =
      r * cubicalRadius (a - b) := fun a b => o1cfg_cr_pt w hr a b
  have hMN : ∀ x y, (E h).toExtMetric ((t18o1Aff w hr.ne').toEquiv x, (t18o1Aff w hr.ne').toEquiv y) =
      ENNReal.ofReal (i11RawUnit p c r w h) *
        (o1cfgAt p D E c ann E0 a C₀ H r w h).B.toExtMetric (x, y) := hB
  rw [o1cfg_annSucc_map_iff (t18o1Aff w hr.ne').toEquiv hr hs hcr hMN]
  have e1 : i11RawUnit p c r w h *
      (i11RawUnit p c (r * (ann i).2) (t18o1Pt w r (ann i).1) h / o1cfgPos (i11RawUnit p c r w h)) =
      i11RawUnit p c (r * (ann i).2) (t18o1Pt w r (ann i).1) h := by
    rw [o1cfgPos_of_pos hs]
    field_simp
  have e2 : (t18o1Aff w hr.ne').toEquiv '' ((fun e => (ann i).1 + (ann i).2 • e) '' (E0 : Set (Space p.d))) =
      (fun e => t18o1Pt w r ((ann i).1 + (ann i).2 • e)) '' (E0 : Set (Space p.d)) := by
    rw [image_image]
    rfl
  rw [e1, e2]
  rfl

/-- A `Bool`-valued map whose `true` set is null-measurable is a.e.-measurable. -/
theorem o1cfg_aemeasurable_bool {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → Bool) (S : Set α)
    (hS : NullMeasurableSet S μ) (hf : ∀ x, f x = true ↔ x ∈ S) : AEMeasurable f μ := by
  classical
  obtain ⟨t, -, ht, hteq⟩ := hS.exists_measurable_superset_ae_eq
  refine ⟨fun x => decide (x ∈ t), measurable_to_bool ?_, ?_⟩
  · have e : (fun x => decide (x ∈ t)) ⁻¹' {true} = t := by
      ext x
      simp
    rw [e]
    exact ht
  · filter_upwards [hteq.mem_iff] with x hx
    rw [Bool.eq_iff_iff, hf x, decide_eq_true_iff, hx]

/-- **The named input (bits)**: the success event of one annulus of positive radius, for `E_h` at the annulus' own
raw unit `s_ρ(x₀)` and with finitely many anchors, is null-measurable for the law of the field (the event of
`o1DensEvent`'s success clause; Lemma 13.22(3)'s "success events are measurable", which the paper does not prove;
O1-Meas's `O1MeasCodedInput` covers the certificate events, not these). -/
def O1AnnSuccNullMeasInput (p : Parameters) (E : Rule p) (c : ℝ → ℝ) (a C₀ H : ℝ) : Prop :=
  ∀ (x₀ : Space p.d) (ρ : ℝ) (Anc : Set (Space p.d)), 0 < ρ → Anc.Finite →
    NullMeasurableSet
      {h | O1AnnSucc (i11Metric E h) x₀ ρ Anc (i11RawUnit p c ρ x₀ h) a C₀ H} (i11Law p)

/-- **The bits of the configuration are a.e.-measurable**, from the named input. -/
theorem o1cfgAt_bit_aemeasurable (p : Parameters) (D E : Rule p) {c : ℝ → ℝ} (ann : ℕ → Space p.d × ℝ)
    (hann : ∀ i, 0 < (ann i).2) (E0 : Finset (Space p.d)) (a C₀ H : ℝ) {r : ℝ} (hr : 0 < r)
    (hcr : 0 < c r) (w : Space p.d) (hmeas : O1AnnSuccNullMeasInput p E c a C₀ H) :
    AEMeasurable (fun h => (o1cfgAt p D E c ann E0 a C₀ H r w h).bit) (i11Law p) := by
  refine AEMeasurable.of_eval fun i => ?_
  refine o1cfg_aemeasurable_bool _ _
    (hmeas (t18o1Pt w r (ann i).1) (r * (ann i).2)
      ((fun e => t18o1Pt w r ((ann i).1 + (ann i).2 • e)) '' (E0 : Set (Space p.d)))
      (mul_pos hr (hann i)) ((E0.finite_toSet).image _)) fun h => ?_
  exact o1cfgAt_bit_iff_placed p D E c ann E0 a C₀ H hr w h (mul_pos hcr (Real.exp_pos _)) i

/-! ## §3. The metric coordinates at a general centre -/

/-- **The rescaling identity at a general centre**: from the centre-0 identity of a canonical rule `E` at scale `r`
(rule `E'`, profile `c`), almost surely
`E_h(w + r x, w + r y) = s_r(w) · E'(N_r(T_w h))(x, y)` at every pair, `s_r(w) = c(r) e^{ξ h_r(w)}`. -/
theorem o1cfg_placed_identity (p : Parameters) {E : Rule p} (hE : Canonical p E) {c : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hcr : 0 < c r) {E' : Rule p}
    (hE' : ∀ᵐ h ∂i11Law p, ∀ x y : Space p.d,
      E h (r • x, r • y) = ENNReal.ofReal (c r) *
        (ENNReal.ofReal (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r 0)) *
          E' (s19NormalizedDilation p r h) (x, y)))
    (w : Space p.d) :
    ∀ᵐ h ∂i11Law p, ∀ x y : Space p.d,
      E h (t18o1Pt w r x, t18o1Pt w r y) =
        ENNReal.ofReal (i11RawUnit p c r w h) * E' (s19NormalizedDilation p r (tlShift w h)) (x, y) := by
  have h1 := tl_canonical_shift p hE w
  have h2 : ∀ᵐ h ∂i11Law p, ∀ x y : Space p.d,
      E (tlShift w h) (r • x, r • y) = ENNReal.ofReal (c r) *
        (ENNReal.ofReal (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (tlShift w h) r 0)) *
          E' (s19NormalizedDilation p r (tlShift w h)) (x, y)) := by
    have hmap : ∀ᵐ g ∂(i11Law p).map (tlShift w), ∀ x y : Space p.d,
        E g (r • x, r • y) = ENNReal.ofReal (c r) *
          (ENNReal.ofReal (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg g r 0)) *
            E' (s19NormalizedDilation p r g) (x, y)) := by
      rw [tl_map_shift p w]
      exact hE'
    exact ae_of_ae_map (tl_measurable_shift w).aemeasurable hmap
  have h3 := tl_ae_sphereAvg_shift p w w hr
  filter_upwards [h1, h2, h3] with h e1 e2 e3 x y
  rw [sub_self] at e3
  have hx : t18o1Pt w r x = r • x + w := by rw [t18o1Pt, add_comm]
  have hy : t18o1Pt w r y = r • y + w := by rw [t18o1Pt, add_comm]
  rw [hx, hy, e1, e2, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le hcr.le)]
  congr 2
  unfold i11RawUnit
  rw [e3, mul_add, Real.exp_add]
  ring

/-- `T_{r,w} = N_r ∘ T_w` preserves the law of the field. -/
theorem o1cfg_map_placeField (p : Parameters) {r : ℝ} (hr : 0 < r) (w : Space p.d) :
    (i11Law p).map (s19NormalizedDilation p r ∘ tlShift w) = i11Law p := by
  rw [← Measure.map_map (s19_measurable_normalizedDilation p r) (tl_measurable_shift w)]
  rw [tl_map_shift p w]
  exact s19_map_normalizedDilation p hr

/-- **`B` is the rescaled canonical rule at the placed field**, almost surely. -/
theorem o1cfgAt_B_ae (p : Parameters) (D : Rule p) {E : Rule p} (hE : Canonical p E) {c : ℝ → ℝ}
    (ann : ℕ → Space p.d × ℝ) (E0 : Finset (Space p.d)) (a C₀ H : ℝ) {r : ℝ} (hr : 0 < r) (hcr : 0 < c r)
    {E' : Rule p}
    (hE' : ∀ᵐ h ∂i11Law p, ∀ x y : Space p.d,
      E h (r • x, r • y) = ENNReal.ofReal (c r) *
        (ENNReal.ofReal (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r 0)) *
          E' (s19NormalizedDilation p r h) (x, y)))
    (w : Space p.d) :
    ∀ᵐ h ∂i11Law p, (o1cfgAt p D E c ann E0 a C₀ H r w h).B =
      E' ((s19NormalizedDilation p r ∘ tlShift w) h) := by
  filter_upwards [o1cfg_placed_identity p hE hr hcr hE' w] with h hh
  have hs : 0 < i11RawUnit p c r w h := mul_pos hcr (Real.exp_pos _)
  apply Subtype.ext
  funext q
  obtain ⟨x, y⟩ := q
  show ENNReal.ofReal (o1cfgPos (i11RawUnit p c r w h))⁻¹ * E h (o1cfgAff w r x, o1cfgAff w r y) =
    E' (s19NormalizedDilation p r (tlShift w h)) (x, y)
  rw [o1cfgAff_coe w hr.ne', o1cfgPos_of_pos hs, hh x y, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hs.le), inv_mul_cancel₀ hs.ne', ENNReal.ofReal_one, one_mul]

/-- **`A` is `θ` times the rescaled canonical rule at the placed field**, almost surely, `θ = c_D(r)/c(r)`. -/
theorem o1cfgAt_A_ae (p : Parameters) {D : Rule p} (hD : Canonical p D) (E : Rule p) {c cD : ℝ → ℝ}
    (ann : ℕ → Space p.d × ℝ) (E0 : Finset (Space p.d)) (a C₀ H : ℝ) {r : ℝ} (hr : 0 < r) (hcr : 0 < c r)
    (hcDr : 0 < cD r) {D' : Rule p}
    (hD' : ∀ᵐ h ∂i11Law p, ∀ x y : Space p.d,
      D h (r • x, r • y) = ENNReal.ofReal (cD r) *
        (ENNReal.ofReal (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r 0)) *
          D' (s19NormalizedDilation p r h) (x, y)))
    (w : Space p.d) :
    ∀ᵐ h ∂i11Law p, (o1cfgAt p D E c ann E0 a C₀ H r w h).A =
      o1limSmul (cD r / c r) (D' ((s19NormalizedDilation p r ∘ tlShift w) h)) := by
  filter_upwards [o1cfg_placed_identity p hD hr hcDr hD' w] with h hh
  have hs : 0 < i11RawUnit p c r w h := mul_pos hcr (Real.exp_pos _)
  apply Subtype.ext
  funext q
  obtain ⟨x, y⟩ := q
  show ENNReal.ofReal (o1cfgPos (i11RawUnit p c r w h))⁻¹ * D h (o1cfgAff w r x, o1cfgAff w r y) =
    o1limSmul (cD r / c r) (D' (s19NormalizedDilation p r (tlShift w h))) (x, y)
  rw [o1limSmul_apply (div_pos hcDr hcr), o1cfgAff_coe w hr.ne', o1cfgPos_of_pos hs, hh x y, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hs.le)]
  congr 2
  unfold i11RawUnit
  have he := Real.exp_pos (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r w)
  field_simp

/-! ## §4. `O1LimPlacementInput` for `o1cfgAt` -/

/-- **N4.1's content for N4.4**: for canonical `PreStrong` rules `D`, `E` (`0 < Q p`) and a rescaling profile `c` of
`E`, the placement map `o1cfgAt p D E c ann E0 a C₀ H` satisfies O1-Lim's placement input on every set `R` of
positive levels, at every centre, given the named input on annulus success (bits) and a menu of positive radii.
`T = N_r ∘ T_w` (`s19NormalizedDilation`, `tlShift`), `D'`, `E'` the profiles' rules at scale `r`,
`θ = c_D(r)/c(r) ∈ [Kc⁻¹, Kc]`. -/
theorem o1cfg_placementInput (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) (ann : ℕ → Space p.d × ℝ) (hann : ∀ i, 0 < (ann i).2)
    (E0 : Finset (Space p.d)) (a C₀ H : ℝ) (R : Set ℝ) (hR : ∀ r ∈ R, 0 < r)
    (hmeas : O1AnnSuccNullMeasInput p E c a C₀ H) :
    O1LimPlacementInput p (o1cfgAt p D E c ann E0 a C₀ H) R := by
  obtain ⟨cD, hcD, Kc, hKc, hbd⟩ := c7r_profileBridge_holds p hQ hD hDpre hE hEpre c hc
  have hKc0 : 0 < Kc := lt_of_lt_of_le one_pos hKc
  refine ⟨Kc⁻¹, Kc, inv_pos.2 hKc0, fun r hr w => ?_⟩
  have hr0 := hR r hr
  obtain ⟨hcr, E', hE'c, -, hE'⟩ := hc r hr0
  obtain ⟨hcDr, D', hD'c, -, hD'⟩ := hcD r hr0
  obtain ⟨hb1, hb2⟩ := hbd r hr0
  refine ⟨s19NormalizedDilation p r ∘ tlShift w, D', E', cD r / c r,
    (s19_measurable_normalizedDilation p r).comp (tl_measurable_shift w), o1cfg_map_placeField p hr0 w,
    hD'c, hE'c, ?_, ?_, o1cfgAt_bit_aemeasurable p D E ann hann E0 a C₀ H hr0 hcr w hmeas,
    o1cfgAt_A_ae p hD E ann E0 a C₀ H hr0 hcr hcDr hD' w, o1cfgAt_B_ae p D hE ann E0 a C₀ H hr0 hcr hE' w⟩
  · rw [le_div_iff₀ hcr]
    calc Kc⁻¹ * c r ≤ Kc⁻¹ * (Kc * cD r) := mul_le_mul_of_nonneg_left hb2 (inv_nonneg.2 hKc0.le)
      _ = cD r := by field_simp
  · rw [div_le_iff₀ hcr]
    exact hb1

/-- **§N's N4.4 for N4.1's placement map** (`o1lim_coupling` with `cfgAt := o1cfgAt p D E c ann E0 a C₀ H`), from the
named input on annulus success. -/
theorem o1cfg_coupling (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) (ann : ℕ → Space p.d × ℝ) (hann : ∀ i, 0 < (ann i).2)
    (E0 : Finset (Space p.d)) (a C₀ H : ℝ) (hmeas : O1AnnSuccNullMeasInput p E c a C₀ H)
    (σ : ℤ) (v : ℤ → Space p.d) (js : ℕ → ℤ) (zs : ℕ → Space p.d) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Dinf Einf : Rule p, Canonical p Dinf ∧ PreStrong p Dinf ∧
      Canonical p Einf ∧ PreStrong p Einf ∧
      ∃ (Ω : Type) (mΩ : MeasurableSpace Ω), letI := mΩ; ∃ P : Measure Ω, IsProbabilityMeasure P ∧
      ∃ (X : ℕ → Ω → Distribution p.d) (g : Ω → Distribution p.d) (Y : Ω → O1Cfg p.d) (θ : ℝ),
        (∀ k, Measurable (X k)) ∧ (∀ k, P.map (X k) = i11Law p) ∧ P.map g = i11Law p ∧ 0 < θ ∧
        ∀ᵐ ω ∂P, (Y ω).A = o1limSmul θ (Dinf (g ω)) ∧ (Y ω).B = Einf (g ω) ∧
          O1CfgConv (fun k => o1cfgAt p D E c ann E0 a C₀ H ((64 : ℝ) ^ (js (φ k) + σ))
            (zs (φ k) + v (js (φ k) + σ)) (X k ω)) (Y ω) :=
  o1lim_coupling p hQ (o1cfgAt p D E c ann E0 a C₀ H) {r | 0 < r}
    (o1cfg_placementInput p hQ hD hDpre hE hEpre hc ann hann E0 a C₀ H {r | 0 < r} (fun _ hr => hr) hmeas)
    σ v js zs (fun k => show (0 : ℝ) < (64 : ℝ) ^ (js k + σ) from zpow_pos (by norm_num) _)

end PositiveQMetric

#print axioms PositiveQMetric.o1cfg_annSucc_map_iff
#print axioms PositiveQMetric.o1cfgAt_bit_iff_placed
#print axioms PositiveQMetric.o1cfgAt_bit_aemeasurable
#print axioms PositiveQMetric.o1cfg_placed_identity
#print axioms PositiveQMetric.o1cfgAt_A_ae
#print axioms PositiveQMetric.o1cfgAt_B_ae
#print axioms PositiveQMetric.o1cfg_placementInput
#print axioms PositiveQMetric.o1cfg_coupling
