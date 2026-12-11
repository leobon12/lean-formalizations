import PositiveQMetric.S18.O1AnnGeom

/-!
# O1-Ann, part 2: translation covariance of the annular event

If `A(x + v, y + v) = l · B(x, y)` (`l > 0`), a successful annulus of `B` at `(x₀, ρ)` with anchors `Anc` and
unit `s` is a successful annulus of `A` at `(x₀ + v, ρ)` with anchors `Anc + v` and unit `l s`
(`o1ann_succ_shift`): arms, lengths and routes are carried by the two maps `x ↦ x ∓ v`, which multiply
distances by `l^{∓1}` (`curveLength_comp_of_edist_eq`, `pathLength_map_of_edist_eq`).

Consequence (`o1ann_dens_shift_le`): for a canonical rule, the failure probability of the annular event
`o1DensEvent` at `(J, w)` is at most the one at `(J, w − v)`, for every `v` (translation identity
`tl_canonical_shift`, sphere-average shift `tl_ae_sphereAvg_shift`, invariance of the law `tl_map_shift`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces

variable {d : ℕ}

theorem o1ann_work_shift {x₀ v : Space d} {ρ : ℝ} {y : Space d} (h : y ∈ o1Work x₀ ρ) :
    y + v ∈ o1Work (x₀ + v) ρ := by
  have e : y + v - (x₀ + v) = y - x₀ := by abel
  simpa only [o1Work, Set.mem_ofPred_eq, e] using h

theorem o1ann_band_shift_iff {x₀ v y : Space d} :
    y - v - x₀ = y - (x₀ + v) := by abel

/-- **Translation covariance of a successful annulus.** -/
theorem o1ann_succ_shift (A B : ExtMetric (Space d)) {l : ℝ} (hl : 0 < l) (v : Space d)
    (hAB : ∀ x y : Space d, A (x + v, y + v) = ENNReal.ofReal l * B (x, y))
    {x₀ : Space d} {ρ : ℝ} {Anc : Set (Space d)} {s a C₀ H : ℝ}
    (h : O1AnnSucc B x₀ ρ Anc s a C₀ H) :
    O1AnnSucc A (x₀ + v) ρ ((fun e => e + v) '' Anc) (l * s) a C₀ H := by
  -- the two maps
  set f : A.Space → B.Space := fun x => B.pt (A.val x - v) with hf
  set g : B.Space → A.Space := fun y => A.pt (B.val y + v) with hg
  have hl0 : (ENNReal.ofReal l) ≠ 0 := by simpa using hl
  have hAB' : ∀ x y : Space d, B (x - v, y - v) = ENNReal.ofReal l⁻¹ * A (x, y) := by
    intro x y
    have := hAB (x - v) (y - v)
    rw [sub_add_cancel, sub_add_cancel] at this
    rw [this, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hl.le), inv_mul_cancel₀ hl.ne',
      ENNReal.ofReal_one, one_mul]
  have hfd : ∀ x y, edist (f x) (f y) = ENNReal.ofReal l⁻¹ * edist x y := fun x y => hAB' x y
  have hgd : ∀ x y, edist (g x) (g y) = ENNReal.ofReal l * edist x y := fun x y => hAB x y
  have hfL : LipschitzWith (Real.toNNReal l⁻¹) f := fun x y => (hfd x y).le
  have hgL : LipschitzWith (Real.toNNReal l) g := fun x y => (hgd x y).le
  have hfc : Continuous f := hfL.continuous
  have hgc : Continuous g := hgL.continuous
  have hlenB : ∀ (P : ℝ → Space d) (a' b' : ℝ),
      B.len (fun t => P t - v) a' b' = ENNReal.ofReal l⁻¹ * A.len P a' b' := fun P a' b' =>
    LQGMetric.MetricGeometry.curveLength_comp_of_edist_eq hfd (A.pt ∘ P) a' b'
  have hl1 : ENNReal.ofReal l * ENNReal.ofReal l⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hl.le, mul_inv_cancel₀ hl.ne', ENNReal.ofReal_one]
  have hlenA : ∀ (P : ℝ → Space d) (a' b' : ℝ),
      A.len P a' b' = ENNReal.ofReal l * B.len (fun t => P t - v) a' b' := by
    intro P a' b'
    rw [hlenB, ← mul_assoc, hl1, one_mul]
  -- arms of `A` give arms of `B`
  have harm : ∀ (P : ℝ → Space d) (a' b' : ℝ), O1Crosses A (x₀ + v) ρ P a' b' →
      O1Crosses B x₀ ρ (fun t => P t - v) a' b' := by
    rintro P a' b' ⟨hcur, hfin, hmaps, hends⟩
    refine ⟨⟨hcur.1, hfc.comp_continuousOn hcur.2⟩, ?_, ?_, ?_⟩
    · rw [hlenB]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
    · intro t ht
      have := hmaps ht
      simpa only [Set.mem_ofPred_eq, o1ann_band_shift_iff] using this
    · simpa only [o1ann_band_shift_iff] using hends
  -- routes of `B` give routes of `A`
  have hroute : ∀ (x y : Space d) (L : ℝ≥0∞), O1Route B (o1Work x₀ ρ) x y L →
      O1Route A (o1Work (x₀ + v) ρ) (x + v) (y + v) (ENNReal.ofReal l * L) := by
    rintro x y L ⟨γ, hγS, hγL⟩
    refine ⟨γ.map hgc, fun t => ?_, ?_⟩
    · exact o1ann_work_shift (hγS t)
    · have hm := LQGMetric.MetricGeometry.pathLength_map_of_edist_eq hgd hgc γ
      refine le_trans (le_of_eq hm) ?_
      gcongr
  have hHs : ∀ H' : ℝ, ENNReal.ofReal (H' * (l * s)) = ENNReal.ofReal l * ENNReal.ofReal (H' * s) := by
    intro H'
    rw [show H' * (l * s) = l * (H' * s) by ring, ENNReal.ofReal_mul hl.le]
  refine ⟨?_, ?_, ?_⟩
  · intro P a' b' hP
    have h1 := h.1 _ _ _ (harm P a' b' hP)
    rw [hlenA, hHs a]
    gcongr
  · rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩
    have := hroute q q' _ (h.2.1 q hq q' hq')
    rwa [hHs H]
  · rintro P a' b' hP _ ⟨q, hq, rfl⟩
    obtain ⟨t, ht, hr⟩ := h.2.2 _ _ _ (harm P a' b' hP) q hq
    refine ⟨t, ht, ?_⟩
    have := hroute _ _ _ hr
    rw [sub_add_cancel] at this
    convert this using 1
    rw [hlenA, hHs H, mul_add]
    ring

/-- **Translation of the annular event**: its failure probability at centre `w` is at most the one at `w − v`. -/
theorem o1ann_dens_shift_le (p : Parameters) {E : Rule p} (hE : Canonical p E) (c : ℝ → ℝ)
    (a C₀ H : ℝ) (n : ℕ) (menu : Fin n → Space p.d × ℝ) (hmenu : ∀ i, 0 < (menu i).2)
    (E0 : Finset (Space p.d)) (N : ℕ) (Rw : ℝ) (J : ℤ) (w v : Space p.d) :
    i11Law p (o1DensEvent p E c a C₀ H n menu E0 N Rw J w)ᶜ ≤
      i11Law p (o1DensEvent p E c a C₀ H n menu E0 N Rw J (w - v))ᶜ := by
  have hRJ : 0 < (64 : ℝ) ^ J := zpow_pos (by norm_num) J
  have hu : ∀ᵐ h ∂i11Law p, ∀ i : Fin n,
      HigherDimLQGMetric.sphereAvg h ((64 : ℝ) ^ J * (menu i).2) (t18o1Pt w ((64 : ℝ) ^ J) (menu i).1) =
        HigherDimLQGMetric.sphereAvg (tlShift v h) ((64 : ℝ) ^ J * (menu i).2)
          (t18o1Pt w ((64 : ℝ) ^ J) (menu i).1 - v) + HigherDimLQGMetric.sphereAvg h 1 v :=
    ae_all_iff.2 fun i => tl_ae_sphereAvg_shift p v _ (mul_pos hRJ (hmenu i))
  have hsub : ∀ᵐ h ∂i11Law p, h ∈ (o1DensEvent p E c a C₀ H n menu E0 N Rw J w)ᶜ →
      h ∈ tlShift v ⁻¹' (o1DensEvent p E c a C₀ H n menu E0 N Rw J (w - v))ᶜ := by
    filter_upwards [tl_canonical_shift p hE v, hu] with h hEh hu
    set l := Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h 1 v) with hl
    have hl0 : 0 < l := Real.exp_pos _
    intro hbad hgood
    apply hbad
    intro x hx
    obtain ⟨ann, hhole, hdisj, hsucc⟩ := hgood x hx
    refine ⟨ann, hhole, hdisj, fun i => ?_⟩
    have hs := o1ann_succ_shift (i11Metric E h) (i11Metric E (tlShift v h)) hl0 v
      (fun x y => hEh x y) (hsucc i)
    have e1 : t18o1Pt (w - v) ((64 : ℝ) ^ J) (menu (ann i)).1 + v =
        t18o1Pt w ((64 : ℝ) ^ J) (menu (ann i)).1 := by
      unfold t18o1Pt; abel
    have e2 : (fun e => e + v) '' ((fun e => t18o1Pt (w - v) ((64 : ℝ) ^ J)
          ((menu (ann i)).1 + (menu (ann i)).2 • e)) '' (E0 : Set (Space p.d))) =
        (fun e => t18o1Pt w ((64 : ℝ) ^ J) ((menu (ann i)).1 + (menu (ann i)).2 • e)) ''
          (E0 : Set (Space p.d)) := by
      rw [Set.image_image]
      refine Set.image_congr fun e _ => ?_
      unfold t18o1Pt; abel
    have e3 : l * i11RawUnit p c ((64 : ℝ) ^ J * (menu (ann i)).2)
          (t18o1Pt (w - v) ((64 : ℝ) ^ J) (menu (ann i)).1) (tlShift v h) =
        i11RawUnit p c ((64 : ℝ) ^ J * (menu (ann i)).2)
          (t18o1Pt w ((64 : ℝ) ^ J) (menu (ann i)).1) h := by
      have hui := hu (ann i)
      have e4 : t18o1Pt w ((64 : ℝ) ^ J) (menu (ann i)).1 - v =
          t18o1Pt (w - v) ((64 : ℝ) ^ J) (menu (ann i)).1 := by
        unfold t18o1Pt; abel
      rw [e4] at hui
      unfold i11RawUnit
      rw [hui, hl, mul_add, Real.exp_add]
      ring
    rw [e1, e2, e3] at hs
    exact hs
  calc i11Law p (o1DensEvent p E c a C₀ H n menu E0 N Rw J w)ᶜ
      ≤ i11Law p (tlShift v ⁻¹' (o1DensEvent p E c a C₀ H n menu E0 N Rw J (w - v))ᶜ) :=
        measure_mono_ae hsub
    _ ≤ (i11Law p).map (tlShift v) (o1DensEvent p E c a C₀ H n menu E0 N Rw J (w - v))ᶜ :=
        Measure.le_map_apply (tl_measurable_shift v).aemeasurable _
    _ = i11Law p (o1DensEvent p E c a C₀ H n menu E0 N Rw J (w - v))ᶜ := by
        rw [tl_map_shift p v]

end PositiveQMetric

#print axioms PositiveQMetric.o1ann_succ_shift
#print axioms PositiveQMetric.o1ann_dens_shift_le
