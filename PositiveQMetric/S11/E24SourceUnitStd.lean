import PositiveQMetric.S11.E24SourceUnitFine

/-!
# Proposition 11.2 on a standard unit template

Packet PR-SV-11 round 8. All template data of `S11UnitProp112PaperFine` are fixed and checked:
* radii `1 < 2 < 3 < 6`: arms cross `2 ≤ |·|_∞ ≤ 3`, and the working set `1 ≤ |·|_∞ ≤ 6` contains
  PR-SV-10's `annularBuffer` of the annulus `(0, 2, 3)`, which is `1 < |·|_∞ < 6`;
* the one-point covariant menu `z + 2^{-m}·(2, …, 2)`;
* labels `ℝ≥0` with `C0 = id`, and cutoff range `s₀ = 1`.

What remains is one proposition, `S11StdProp112Fine p γ`: Proposition 11.2 at unit scale for the
source model's fine field below `γ`, in SV-10.16's cutoff form, on this template.
`s11Prop112A_of_std` gives `S11Prop112A` along every cutoff sequence.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
open HigherDimLFPP (Rd ratPt)

namespace PositiveQMetric.S11

open Assembly

/-- Standard radii `1 < 2 < 3 < 6`. -/
def stdA1 : {r : ℚ // 0 < r} := ⟨1, by norm_num⟩
def stdA0 : {r : ℚ // 0 < r} := ⟨2, by norm_num⟩
def stdB0 : {r : ℚ // 0 < r} := ⟨3, by norm_num⟩
def stdB1 : {r : ℚ // 0 < r} := ⟨6, by norm_num⟩

/-- The standard covariant one-point menu `z + 2^{-m}·(2, …, 2)`. -/
def stdMenu (d : ℕ) (z : Fin d → ℚ) (m : ℕ) : Finset (Fin d → ℚ) :=
  {fun i => z i + (1 / 2 : ℚ) ^ m * 2}

/-- **Proposition 11.2 at unit scale on the standard template**, for the source model's fine
field below `γ`, in SV-10.16's cutoff form: for every failure level `q > 0` there are a constant
`C` and a threshold `s₁ > 0` such that, at every cutoff `s ≤ s₁`, S11's attachment and connector
events (arms crossing `2 ≤ |·|_∞ ≤ 3`, working set `1 ≤ |·|_∞ ≤ 6`, menu `(2, …, 2)`) fail with
probability at most `q`. Owner: PR-SV-10. -/
def S11StdProp112Fine (p : Parameters) (γ : Scale) : Prop :=
  ∀ qq : ℝ, 0 < qq → ∃ C : ℝ≥0, ∃ s₁ : ℝ, 0 < s₁ ∧ ∀ s : Scale, s.1 ≤ s₁ →
    srcP.real {ω | ¬ S11EventsAt p s (srcFineAt p.d (e24SplitScale γ ⟨1, one_pos⟩) ω)
      (s11AnnularInner stdA0 (s11DyadicAnnulus 0 0)) (s11AnnularOuter stdB0 (s11DyadicAnnulus 0 0))
      (B_band (s11AnnularInner stdA1 (s11DyadicAnnulus 0 0))
        (s11AnnularOuter stdB1 (s11DyadicAnnulus 0 0))) (stdMenu p.d 0 0) C} ≤ qq

theorem stdMenu_close (d : ℕ) (z : Fin d → ℚ) (m : ℕ) :
    ∀ v ∈ stdMenu d z m, dist (ratPt v) (ratPt z) ≤ (2 * Real.sqrt d) * (1 / 2 : ℝ) ^ m := by
  intro v hv
  rw [stdMenu, Finset.mem_singleton] at hv
  subst hv
  rw [EuclideanSpace.dist_eq]
  have hc : ∀ i : Fin d, dist (ratPt (fun i => z i + (1 / 2 : ℚ) ^ m * 2) i) (ratPt z i) =
      (1 / 2 : ℝ) ^ m * 2 := by
    intro i
    simp only [ratPt, Real.dist_eq]
    push_cast
    rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
  simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]
  apply le_of_eq
  ring

theorem stdMenu_covariant (d : ℕ) (q : Fin d → ℚ) (m : ℕ) :
    ∀ v ∈ stdMenu d 0 0, ∃ w ∈ stdMenu d q m, (dyScale m).1 • ratPt v + ratPt q = ratPt w := by
  intro v hv
  rw [stdMenu, Finset.mem_singleton] at hv
  subst hv
  refine ⟨_, Finset.mem_singleton_self _, ?_⟩
  ext i
  simp only [ratPt, dyScale, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Pi.zero_apply]
  push_cast
  ring

theorem stdMenu_meets (d : ℕ) (hd : 0 < d) :
    ∃ q ∈ stdMenu d 0 0, ratPt q ∈ B_band (s11AnnularInner stdA1 (s11DyadicAnnulus 0 0))
      (s11AnnularOuter stdB1 (s11DyadicAnnulus 0 0)) := by
  refine ⟨_, Finset.mem_singleton_self _, mem_unit_band.2 ⟨fun k => ?_, ⟨0, hd⟩, ?_⟩⟩
  · simp only [ratPt, Pi.zero_apply, stdB1]
    norm_num
  · simp only [ratPt, Pi.zero_apply, stdA1]
    norm_num

/-- The standard template as `S11UnitProp112PaperFine`. -/
def S11StdProp112Fine.toPaperFine {p : Parameters} {γ : Scale} (h : S11StdProp112Fine p γ) :
    S11UnitProp112PaperFine p where
  a1 := stdA1
  a0 := stdA0
  b0 := stdB0
  b1 := stdB1
  lt10 := by norm_num [stdA1, stdA0]
  lt00 := by norm_num [stdA0, stdB0]
  lt01 := by norm_num [stdB0, stdB1]
  menu := stdMenu p.d
  Θ₀ := ℝ≥0
  C0 := id
  s₀ := 1
  hs₀ := one_pos
  menuSize := 1
  menu_card := fun z m => by simp [stdMenu]
  menuRadius := 2 * Real.sqrt p.d
  menu_close := stdMenu_close p.d
  menu_covariant := stdMenu_covariant p.d
  menu_meets := stdMenu_meets p.d (by linarith [p.dimension])
  γ := γ
  paper_fine := h

/-- **`S11Prop112A` along every cutoff sequence** from Proposition 11.2 at unit scale on the
standard template, for the fine field. -/
theorem s11Prop112A_of_std {p : Parameters} {γ : Scale} (h : S11StdProp112Fine p γ)
    {ε : ℕ → Scale} (hε : Tendsto ε atTop smallScales) : Nonempty (S11Prop112A p ε) :=
  h.toPaperFine.s11Prop112A_of_unitPaperFine hε

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.stdMenu_close
#print axioms PositiveQMetric.S11.stdMenu_covariant
#print axioms PositiveQMetric.S11.stdMenu_meets
#print axioms PositiveQMetric.S11.S11StdProp112Fine.toPaperFine
#print axioms PositiveQMetric.S11.s11Prop112A_of_std
