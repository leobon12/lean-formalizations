import PositiveQMetric.S09.BridgedOrthReduction

/-!
# Uniform constants over finitely many templates and all orthants (bridged, item 3)

SV-08.11: "uniform changed constants for each of the finitely many signed orthants". For a finite family
of templates `t ↦ (r₀ t, r₁ t, η t)` (the `d + 1` stages of `face_reduction`) and all clipped orthants
(`clipped`, signs `sgOf sb`), one set of constants `L₀ C c` and one core variable `Y` (the pointwise
maximum of the finitely many `Y`'s) serve every pair:

* `s08_reference_net_orth_unif`: Proposition 8.2 (orthant form, no named input) on the reference space;
* `s08_cell_nets_orth_unif`: the same at the cells of the copy space (`cell_net_copy_budget_in`), a.s.
  simultaneously for all pairs and countably many centres;
* `conv_active_increment_s08_face_unif`: SV-09.19 at every active cell near an ambient face, all templates
  and orthants with one set of constants (the face theorem of `BridgedOrthFace` made uniform).
-/

noncomputable section

open Set MeasureTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-- The sign vector of a Boolean choice. -/
def sgOf (sb : Fin d → Bool) : Fin d → ℤ := fun i => if sb i then 1 else -1

theorem isSignVec_sgOf (clipped : Finset (Fin d)) (sb : Fin d → Bool) :
    IsSignVec clipped (sgOf sb) := fun i _ => by
  unfold sgOf; split_ifs <;> simp

theorem sgOf_decide {clipped : Finset (Fin d)} {sg : Fin d → ℤ} (hsg : IsSignVec clipped sg)
    {i : Fin d} (hi : i ∈ clipped) : sgOf (fun j => decide (sg j = 1)) i = sg i := by
  unfold sgOf
  rcases hsg i hi with h | h <;> simp [h]

theorem s08Orthant_sgOf {clipped : Finset (Fin d)} {sg : Fin d → ℤ} (hsg : IsSignVec clipped sg) :
    s08Orthant clipped (sgOf (fun j => decide (sg j = 1))) = s08Orthant clipped sg := by
  ext x
  refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
  · have := h i hi; rwa [sgOf_decide hsg hi] at this
  · rw [sgOf_decide hsg hi]; exact h i hi

theorem s08OrthantInt_sgOf {clipped : Finset (Fin d)} {sg : Fin d → ℤ} (hsg : IsSignVec clipped sg) :
    s08OrthantInt clipped (sgOf (fun j => decide (sg j = 1))) = s08OrthantInt clipped sg := by
  ext x
  refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
  · have := h i hi; rwa [sgOf_decide hsg hi] at this
  · rw [sgOf_decide hsg hi]; exact h i hi

theorem NetAttachesIn.mono_coef {O : Set (Space d)} {w : Space d → ℝ≥0∞} {v : Space d}
    {r₀ r₁ : ℝ} {A : Set (Space d)} {K : PolygonalTrace (Space d)} {coef coef' B : ℝ≥0∞}
    (h : NetAttachesIn O w v r₀ r₁ A K coef B) (hc : coef ≤ coef') :
    NetAttachesIn O w v r₀ r₁ A K coef' B := by
  refine ⟨h.1, h.2.1, fun k P hP hPO => ?_⟩
  obtain ⟨N, h1, h2, h3, h4, h5⟩ := h.2.2 k P hP hPO
  exact ⟨N, h1, h2, h3, h4, h5.trans (add_le_add (mul_le_mul' hc le_rfl) le_rfl)⟩

/-- The coefficient `3 C R 2^{-cL}` is monotone in `C` and antitone in `c`. -/
theorem coef_mono {C C' c c' R : ℝ} {L : ℕ} (hC : C ≤ C') (hc : c' ≤ c) (hC0 : 0 ≤ C) :
    ENNReal.ofReal (3 * C * R * Real.exp (-(c * Real.log 2) * L)) ≤
      ENNReal.ofReal (3 * C' * R * Real.exp (-(c' * Real.log 2) * L)) := by
  by_cases hR : R ≤ 0
  · rw [ENNReal.ofReal_of_nonpos]
    · exact bot_le
    · have : 0 ≤ 3 * C * Real.exp (-(c * Real.log 2) * L) := by positivity
      nlinarith
  · push Not at hR
    apply ENNReal.ofReal_le_ofReal
    have he : Real.exp (-(c * Real.log 2) * L) ≤ Real.exp (-(c' * Real.log 2) * L) := by
      apply Real.exp_le_exp.mpr
      have hl : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
      nlinarith [mul_le_mul_of_nonneg_right hc hl]
    have h1 : 3 * C * R ≤ 3 * C' * R := by nlinarith
    calc 3 * C * R * Real.exp (-(c * Real.log 2) * L)
        ≤ 3 * C' * R * Real.exp (-(c * Real.log 2) * L) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ 3 * C' * R * Real.exp (-(c' * Real.log 2) * L) :=
          mul_le_mul_of_nonneg_left he (by nlinarith)

variable [NeZero d]

/-- **Proposition 8.2 for all orthants and finitely many templates, uniform constants (reference
space).** -/
theorem s08_reference_net_orth_unif (hd : 3 ≤ d) (Kn : NoiseKernel d) (ρ : Mollifier d)
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → Kn.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    {p : ℝ} (hp : 0 < p) (hp8 : p < 1 / 8) (hpξ : 2 * p * ξ ^ 2 < ξ * annularQ Kn ξ)
    {R : ℕ} (hR : 0 < R) {η₇ : ℝ} (hη₇ : 0 < η₇) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {θ : ℝ≥0∞} (hθ1 : θ ≤ 1) (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hpSmall : (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤
      θ ^ ((⌈2 * (5 * (R : ℝ) + RK + (Rρ + 1)) / (R : ℝ)⌉₊ + 1) ^ d))
    (hsmall : ENNReal.ofReal p₀ ≤ θ ^ ((⌈2 * (2 * (R : ℝ) + (RK + (Rρ + 1)))⌉₊ + 1) ^ d))
    {ιT : Type} [Fintype ιT] [Nonempty ιT] (r₀ r₁ η : ιT → ℝ) (hr₀ : ∀ t, 0 < r₀ t)
    (hr : ∀ t, r₀ t < r₁ t) (hη : ∀ t, 0 < η t) (hηr : ∀ t, η t ≤ r₀ t) :
    ∃ (L₀ : ℕ) (C c : ℝ), 1 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧
    ∃ (core : ιT → Finset (Fin d) → (Fin d → Bool) → ℕ → ℕ → Coord → PolygonalTrace (Space d))
      (Y : ℕ → ℕ → Coord → ℝ≥0∞),
      (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ N L : ℕ, L₀ ≤ L →
        ∫⁻ y, Y N L y ^ q ∂stdP ≤ ENNReal.ofReal (Real.exp (Cq * L))) ∧
      ∀ t clipped sb N L y, L₀ ≤ L →
        (core t clipped sb N L y).mass
            (fun x => ENNReal.ofReal (Real.exp (ξ * srcX ρ (refFine Kn) N y x))) ≤
          ENNReal.ofReal (refB Kn ρ ξ p R η₇ p₀ N) * Y N L y ∧
        NetAttachesIn (s08Orthant clipped (sgOf sb))
          (fun x => ENNReal.ofReal (Real.exp (ξ * srcX ρ (refFine Kn) N y x)))
          (0 : Space d) (r₀ t) (r₁ t)
          (s08Band (r₀ t - η t) (r₁ t + η t) ∩ s08Orthant clipped (sgOf sb)) (core t clipped sb N L y)
          (ENNReal.ofReal (3 * C * refRR Kn ρ ξ p R η₇ p₀ N * Real.exp (-(c * Real.log 2) * L)))
          (ENNReal.ofReal (refB Kn ρ ξ p R η₇ p₀ N) * Y N L y) := by
  classical
  have H := fun o : ιT × Finset (Fin d) × (Fin d → Bool) =>
    s08_reference_net_orth hd Kn ρ hK hRK hRρ hρ hξ hp hp8 hpξ hR hη₇ hp₀ hp₁ hθ1 hθ hpSmall hsmall
      (hr₀ o.1) (hr o.1) (hη o.1) (hηr o.1) (isSignVec_sgOf o.2.1 o.2.2)
  choose L₀f Cf cf hL₀f hCf hcf coref Yf hYmf hmomf hωf using H
  obtain ⟨o₀⟩ : Nonempty (ιT × Finset (Fin d) × (Fin d → Bool)) := inferInstance
  set L₀ := Finset.univ.sup L₀f with hL₀def
  have hL₀le : ∀ o, L₀f o ≤ L₀ := fun o => Finset.le_sup (Finset.mem_univ o)
  set C := ∑ o, Cf o with hCdef
  have hCle : ∀ o, Cf o ≤ C := fun o =>
    Finset.single_le_sum (fun o _ => (hCf o).le) (Finset.mem_univ o)
  set c := Finset.univ.inf' Finset.univ_nonempty cf with hcdef
  have hcle : ∀ o, c ≤ cf o := fun o => Finset.inf'_le _ (Finset.mem_univ o)
  have hcpos : 0 < c := (Finset.lt_inf'_iff _).2 fun o _ => hcf o
  refine ⟨L₀, C, c, (hL₀f o₀).trans (hL₀le o₀), lt_of_lt_of_le (hCf o₀) (hCle o₀), hcpos,
    fun t clipped sb => coref (t, clipped, sb), fun N L y => ⨆ o, Yf o N L y,
    fun N L => Measurable.iSup fun o => hYmf o N L, ?_, ?_⟩
  · -- moments of the maximum
    intro q hq
    choose Cqf hCqf hbound using fun o => hmomf o q hq
    set S := ∑ o, Cqf o
    have hSle : ∀ o, Cqf o ≤ S := fun o =>
      Finset.single_le_sum (fun o _ => (hCqf o).le) (Finset.mem_univ o)
    have hcard : (0 : ℝ) < Fintype.card (ιT × Finset (Fin d) × (Fin d → Bool)) := by exact_mod_cast Fintype.card_pos
    have hlog : 0 ≤ Real.log (Fintype.card (ιT × Finset (Fin d) × (Fin d → Bool))) := Real.log_nonneg (by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero)
    refine ⟨S + Real.log (Fintype.card (ιT × Finset (Fin d) × (Fin d → Bool))),
      by linarith [lt_of_lt_of_le (hCqf o₀) (hSle o₀)], fun N L hL => ?_⟩
    have hpt : ∀ y, (⨆ o, Yf o N L y) ^ q ≤ ∑ o, Yf o N L y ^ q := by
      intro y
      obtain ⟨o', ho'⟩ := Finite.exists_max (fun o => Yf o N L y)
      have : (⨆ o, Yf o N L y) = Yf o' N L y := le_antisymm (iSup_le ho') (le_iSup (fun o => Yf o N L y) o')
      rw [this]
      exact Finset.single_le_sum (f := fun o => Yf o N L y ^ q) (fun _ _ => bot_le)
        (Finset.mem_univ o')
    have hL1 : (1 : ℝ) ≤ L := by
      have := (hL₀f o₀).trans ((hL₀le o₀).trans hL)
      exact_mod_cast this
    calc ∫⁻ y, (⨆ o, Yf o N L y) ^ q ∂stdP
        ≤ ∫⁻ y, ∑ o, Yf o N L y ^ q ∂stdP := lintegral_mono hpt
      _ = ∑ o, ∫⁻ y, Yf o N L y ^ q ∂stdP :=
          lintegral_finsetSum _ fun o _ => (hYmf o N L).pow_const q
      _ ≤ ∑ _o : (ιT × Finset (Fin d) × (Fin d → Bool)), ENNReal.ofReal (Real.exp (S * L)) := by
          refine Finset.sum_le_sum fun o _ => (hbound o N L ((hL₀le o).trans hL)).trans ?_
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_right (hSle o) (by positivity)
      _ = ENNReal.ofReal (Fintype.card (ιT × Finset (Fin d) × (Fin d → Bool)) * Real.exp (S * L)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (Real.exp ((S + Real.log (Fintype.card (ιT × Finset (Fin d) × (Fin d → Bool)))) * L)) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : (Fintype.card (ιT × Finset (Fin d) × (Fin d → Bool)) : ℝ) * Real.exp (S * L) =
              Real.exp (Real.log (Fintype.card (ιT × Finset (Fin d) × (Fin d → Bool))) + S * L) := by
            rw [Real.exp_add, Real.exp_log hcard]
          rw [h1]
          apply Real.exp_le_exp.mpr
          nlinarith [mul_nonneg hlog (sub_nonneg.2 hL1)]
  · intro t clipped sb N L y hL
    obtain ⟨hm, hnet⟩ := hωf (t, clipped, sb) N L y ((hL₀le _).trans hL)
    have hY : ENNReal.ofReal (refB Kn ρ ξ p R η₇ p₀ N) * Yf (t, clipped, sb) N L y ≤
        ENNReal.ofReal (refB Kn ρ ξ p R η₇ p₀ N) * ⨆ o, Yf o N L y :=
      mul_le_mul_right (le_iSup (fun o => Yf o N L y) (t, clipped, sb)) _
    exact ⟨hm.trans hY, (NetAttachesIn.mono_budget hnet hY).mono_coef
      (coef_mono (hCle _) (hcle _) (hCf _).le)⟩

/-- **§8's orthant nets at the cells, uniform over finitely many templates and all orthants.** -/
theorem s08_cell_nets_orth_unif (hd : 3 ≤ d) (Kn : NoiseKernel d) (ρ : Mollifier d)
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → Kn.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    {p : ℝ} (hp : 0 < p) (hp8 : p < 1 / 8) (hpξ : 2 * p * ξ ^ 2 < ξ * annularQ Kn ξ)
    {R : ℕ} (hR : 0 < R) {η₇ : ℝ} (hη₇ : 0 < η₇) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {θ : ℝ≥0∞} (hθ1 : θ ≤ 1) (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hpSmall : (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤
      θ ^ ((⌈2 * (5 * (R : ℝ) + RK + (Rρ + 1)) / (R : ℝ)⌉₊ + 1) ^ d))
    (hsmall : ENNReal.ofReal p₀ ≤ θ ^ ((⌈2 * (2 * (R : ℝ) + (RK + (Rρ + 1)))⌉₊ + 1) ^ d))
    {ιT : Type} [Fintype ιT] [Nonempty ιT] (r₀ r₁ η : ιT → ℝ) (hr₀ : ∀ t, 0 < r₀ t)
    (hr : ∀ t, r₀ t < r₁ t) (hη : ∀ t, 0 < η t) (hηr : ∀ t, η t ≤ r₀ t) :
    ∃ (L₀ : ℕ) (C c : ℝ), 1 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧
    ∃ Y : ℕ → ℕ → Coord → ℝ≥0∞, (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 1 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ (K Mb N L : ℕ) (z : Space d), L₀ ≤ L →
        ∫⁻ ω, cellBudget K Mb z (Y N L) ω ^ q ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)) ≤
          ENNReal.ofReal (Real.exp (Cq * L))) ∧
      ∀ (K Mb n L : ℕ), K ≤ n → L₀ ≤ L → ∀ {ι : Type} [Countable ι] (zc : ι → Space d),
      ∀ᵐ q ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
        q ∈ convActiveGood Kn ρ K Mb ∧ ∀ (t : ιT) (clipped : Finset (Fin d)) (sb : Fin d → Bool)
          (i : ι) (c' G : ℝ),
        (∀ u ∈ cbox (0 : Space d) (r₁ t + η t),
          |coarseMollification ρ (n : ℝ≥0)
              (coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (splitEquiv.symm (q.1, 0)))
              (zc i + (dyadicScale (K : ℝ≥0)).1 • u) - c'| ≤ G) →
        ∃ core : PolygonalTrace (Space d),
          NetAttachesIn (blockHomothety (zc i) (dyadicScale (K : ℝ≥0)).1 ''
                ((fun x => zc i + x) '' s08Orthant clipped (sgOf sb))) (fun x => ENNReal.ofReal
              ((s06_fieldDensity ξ (convOldFields Kn ρ Mb n K q).2).val x)) (zc i)
              ((dyadicScale (K : ℝ≥0)).1 * r₀ t) ((dyadicScale (K : ℝ≥0)).1 * r₁ t)
              (blockHomothety (zc i) (dyadicScale (K : ℝ≥0)).1 ''
                ((fun x => zc i + x) '' (s08Band (r₀ t - η t) (r₁ t + η t) ∩
                  s08Orthant clipped (sgOf sb)))) core
              (ENNReal.ofReal (3 * C * refRR Kn ρ ξ p R η₇ p₀ (n - K) *
                  Real.exp (-(c * Real.log 2) * L)) *
                ENNReal.ofReal (Real.exp (ξ * (c' + G))) *
                (ENNReal.ofReal (Real.exp (ξ * (c' - G))))⁻¹)
              (ENNReal.ofReal (dyadicScale (K : ℝ≥0)).1 *
                (ENNReal.ofReal (Real.exp (ξ * (c' + G))) *
                  (ENNReal.ofReal (refB Kn ρ ξ p R η₇ p₀ (n - K)) *
                    cellBudget K Mb (zc i) (Y (n - K) L) q.2))) ∧
          core.mass (fun x => ENNReal.ofReal
              ((s06_fieldDensity ξ (convOldFields Kn ρ Mb n K q).2).val x)) ≤
            ENNReal.ofReal (dyadicScale (K : ℝ≥0)).1 *
              (ENNReal.ofReal (Real.exp (ξ * (c' + G))) *
                (ENNReal.ofReal (refB Kn ρ ξ p R η₇ p₀ (n - K)) *
                  cellBudget K Mb (zc i) (Y (n - K) L) q.2)) := by
  obtain ⟨L₀, C, c, hL₀, hC, hc, core, Y, hYm, hmom, hω⟩ :=
    s08_reference_net_orth_unif hd Kn ρ hK hRK hRρ hρ hξ hp hp8 hpξ hR hη₇ hp₀ hp₁ hθ1 hθ hpSmall
      hsmall r₀ r₁ η hr₀ hr hη hηr
  refine ⟨L₀, C, c, hL₀, hC, hc, Y, hYm, fun q hq => ?_, fun K Mb n L hKn hL ι _ zc => ?_⟩
  · obtain ⟨Cq, hCq, hbound⟩ := hmom q (by linarith)
    exact ⟨Cq, hCq, fun K Mb N L z hL =>
      (lintegral_cellBudget_rpow_le K Mb z (hYm N L) hq).trans (hbound N L hL)⟩
  · have hj : ∀ o : ιT × Finset (Fin d) × (Fin d → Bool),
        ∀ᵐ q ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))), _ := fun o =>
      cell_net_copy_budget_in Kn ρ hKn zc hξ.le (hη o.1).le (hYm _ _)
        (fun y => (hω o.1 o.2.1 o.2.2 (n - K) L y hL).2)
        (fun y => (hω o.1 o.2.1 o.2.2 (n - K) L y hL).1)
    obtain ⟨t₀⟩ : Nonempty ιT := inferInstance
    filter_upwards [ae_all_iff.2 hj] with q hq
    exact ⟨(hq (t₀, ∅, fun _ => true)).1, fun t clipped sb i c' G hosc =>
      (hq (t, clipped, sb)).2 i c' G hosc⟩

open HigherDimLFPP (Osc.box)

/-- **SV-09.19 at every active cell near an ambient face, uniform over finitely many templates and all
orthants.** `conv_active_increment_s08_face` with one set of constants `L₀ C c Y` for every template
`t` (radii `r₀ t, r₁ t, η t`, shift bound `sh t`) and every clipped orthant, a.s. simultaneously; the
template and orthant of a cell are chosen after the almost-sure statement (e.g. by `face_reduction`). -/
theorem conv_active_increment_s08_face_unif (hd : 3 ≤ d) (Kn : NoiseKernel d) (ρ : Mollifier d)
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → Kn.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    {p : ℝ} (hp : 0 < p) (hp8 : p < 1 / 8) (hpξ : 2 * p * ξ ^ 2 < ξ * annularQ Kn ξ)
    {R : ℕ} (hR : 0 < R) {η₇ : ℝ} (hη₇ : 0 < η₇) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {θ : ℝ≥0∞} (hθ1 : θ ≤ 1) (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hpSmall : (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤
      θ ^ ((⌈2 * (5 * (R : ℝ) + RK + (Rρ + 1)) / (R : ℝ)⌉₊ + 1) ^ d))
    (hsmall : ENNReal.ofReal p₀ ≤ θ ^ ((⌈2 * (2 * (R : ℝ) + (RK + (Rρ + 1)))⌉₊ + 1) ^ d))
    {ιT : Type} [Fintype ιT] [Nonempty ιT] (r₀ r₁ η sh : ιT → ℝ) (hr₀ : ∀ t, 0 < r₀ t)
    (hr : ∀ t, r₀ t < r₁ t) (hη : ∀ t, 0 < η t) (hηr : ∀ t, η t ≤ r₀ t)
    {τ : ℝ} (hτ : 0 < τ) (hbig : ∀ t, sh t + τ + (1 / 2 + RK + Rρ) < r₀ t - η t) :
    ∃ (L₀ : ℕ) (C c : ℝ), 1 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧
    ∃ Y : ℕ → ℕ → Coord → ℝ≥0∞, (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 1 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ (K Mb N L : ℕ) (z : Space d), L₀ ≤ L →
        ∫⁻ ω, cellBudget K Mb z (Y N L) ω ^ q ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)) ≤
          ENNReal.ofReal (Real.exp (Cq * L))) ∧
      ∀ (K Mb n L m : ℕ), m ≤ K → K ≤ n → L₀ ≤ L →
      ∀ (x₀ : Space d) (Sbox Rosc : ℝ), (∀ t, r₁ t + η t + Rρ ≤ Rosc) →
      ∀ (vc : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} → Space d),
      ∀ᵐ q ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
        q ∈ convActiveGood Kn ρ K Mb ∧
        ∀ (tt : ιT) (clipped : Finset (Fin d)) (sg : Fin d → ℤ), IsSignVec clipped sg →
        ∀ (z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb}), vc z ∈ Osc.box x₀ Sbox →
        (∀ j, |vc z j - cellCenter K z.1 j| ≤ (dyadicScale (K : ℝ≥0)).1 * sh tt) →
        ∀ (T : NetworkGeometry d) (α : ℝ) (Cs : Scale) (lam : NetworkPenaltyParameter) {ε : ℝ},
        0 ≤ ε → ∀ (G : MarkedPolygonalNetwork T),
        G.objective (s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2)
            (fun i => s06_fieldBarrier (convOld Kn ρ Mb n K q).1 m n (T.center i) α) Cs lam ≤
          networkF T (s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2)
            (fun i => s06_fieldBarrier (convOld Kn ρ Mb n K q).1 m n (T.center i) α) Cs lam + ε →
        blockHomothety (vc z) (dyadicScale (K : ℝ≥0)).1 ''
            ((fun x => vc z + x) '' (s08Band (r₀ tt - η tt - τ) (r₁ tt + η tt + τ) ∩ s08OrthantInt clipped sg)) ⊆
          T.ambient →
        T.ambient ∩ cbox (vc z) ((dyadicScale (K : ℝ≥0)).1 * r₁ tt) ⊆
          blockHomothety (vc z) (dyadicScale (K : ℝ≥0)).1 ''
            ((fun x => vc z + x) '' s08OrthantInt clipped sg) →
        ∀ {δ₀ : ℝ}, 0 < δ₀ →
        ∀ (A' : Fin 2 → Set (Space d)) (K' : Fin 2 → PolygonalTrace (Space d)) (B : Fin 2 → ℝ≥0∞),
        (∀ i, B i ≠ ⊤) →
        (∀ i, (G.mark i).trace ∩ obox (vc z) ((dyadicScale (K : ℝ≥0)).1 * r₀ tt) = ∅ ∨
          (SurgeryOut (G.mark i) (vc z) ((dyadicScale (K : ℝ≥0)).1 * r₀ tt)
              ((dyadicScale (K : ℝ≥0)).1 * r₁ tt) (A' i) (K' i).trace
              (fun y => ENNReal.ofReal ((s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2).val y)) (B i) ∧
            A' i ⊆ T.target i ∧
            Disjoint (A' i) (convFree d K Mb RK ((dyadicScale (n : ℝ≥0)).1 * Rρ) (some z))ᶜ ∧
            Ioo ((vc z) (T.coordinate i) - (dyadicScale (K : ℝ≥0)).1 * r₁ tt)
                ((vc z) (T.coordinate i) + (dyadicScale (K : ℝ≥0)).1 * r₁ tt) ⊆
              T.coord i '' (K' i).trace)) →
        (∀ i, 2 * ((dyadicScale (K : ℝ≥0)).1 * r₁ tt) ≤ T.right i - T.left i) →
        ∀ (xs : Fin 2 → ℝ → Space d) (Nset : Fin 2 → Set ℝ), (∀ i, volume (Nset i) = 0) →
        (∀ i, ∀ t ∈ Icc (T.left i) (T.right i), t ∉ Nset i → xs i t ∈ (G.mark i).trace ∧
          T.coord i (xs i t) = t ∧
          ∀ y ∈ (G.mark i).trace, T.coord i y = t →
            (s06_fieldBarrier (convOld Kn ρ Mb n K q).1 m n (T.center i) α).val (xs i t) ≤
            (s06_fieldBarrier (convOld Kn ρ Mb n K q).1 m n (T.center i) α).val y) →
        ∀ (Eset J : Fin 2 → Set ℝ),
        (∀ i, Eset i = {t | t ∈ Icc (T.left i) (T.right i) ∧
          xs i t ∈ obox (vc z) ((dyadicScale (K : ℝ≥0)).1 * r₁ tt)}) →
        (∀ i, MeasurableSet (Eset i)) → (∀ i, Eset i ⊆ J i) →
        (∀ i, MeasurableSet (J i)) → (∀ i, volume (J i) < ⊤) →
        (∀ i, 0 < volume.real (J i)) → ∀ {δ : ℝ},
        (∀ i, volume.real (J i) ≤ δ * (T.right i - T.left i)) →
        ∀ (Zc : Fin 2 → ℝ → ℝ), (∀ i, Measurable (Zc i)) → (∀ i, ∀ t ∈ J i, 0 ≤ Zc i t) →
        ∀ (Aamp : Fin 2 → ℝ) {cp : ℝ}, 0 < cp → (∀ i, 1 ≤ Aamp i) →
        (∀ i, ∀ u ≥ 0, volume.real {t | t ∈ J i ∧ u < Zc i t} ≤
          volume.real (J i) * min 1 (Aamp i * Real.exp (-cp * u))) →
        (∀ i, ∀ t ∈ J i, ∃ y ∈ (K' i).trace, T.coord i y = t ∧
          (s06_fieldBarrier (convNew Kn ρ Mb n K (some z) q).1 m n (T.center i) α).val y ≤
            Zc i t) →
        ∃ dpen : Fin 2 → ℝ,
          (∀ i, 0 ≤ dpen i ∧ (volume.real (Eset i) / (T.right i - T.left i) = 0 → dpen i = 0) ∧
            (0 < volume.real (Eset i) / (T.right i - T.left i) →
              dpen i ≤ cp⁻¹ * (volume.real (Eset i) / (T.right i - T.left i)) *
                ((1 + Real.log (Aamp i)) +
                  Real.log (δ / (volume.real (Eset i) / (T.right i - T.left i))))) ∧
            volume.real (Eset i) / (T.right i - T.left i) ≤ δ) ∧
          max (s06_logRatioF T ξ α m n Cs lam (convNew Kn ρ Mb n K (some z) q) -
            s06_logRatioF T ξ α m n Cs lam (convOld Kn ρ Mb n K q)) 0 ≤
            Real.log (1 + ((ENNReal.ofReal (3 * C * refRR Kn ρ ξ p R η₇ p₀ (n - K) *
                  Real.exp (-(c * Real.log 2) * L)) *
                ENNReal.ofReal (Real.exp (ξ * (cellCoarseField Kn K Mb (vc z) q.1 +
                  coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K q.1))) *
                (ENNReal.ofReal (Real.exp (ξ * (cellCoarseField Kn K Mb (vc z) q.1 -
                  coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K q.1))))⁻¹ *
                ∫⁻ y in G.graph.trace ∩ (cbox (vc z) ((dyadicScale (K : ℝ≥0)).1 * r₁ tt) \
                    obox (vc z) ((dyadicScale (K : ℝ≥0)).1 * r₀ tt)),
                  ENNReal.ofReal ((s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2).val y)
                  ∂(Measure.hausdorffMeasure 1) +
              (ENNReal.ofReal (dyadicScale (K : ℝ≥0)).1 *
                (ENNReal.ofReal (Real.exp (ξ * (cellCoarseField Kn K Mb (vc z) q.1 +
                  coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K q.1))) *
                  (ENNReal.ofReal (refB Kn ρ ξ p R η₇ p₀ (n - K)) *
                    cellBudget K Mb (vc z) (Y (n - K) L) q.2)) + ENNReal.ofReal δ₀)) + (B 0 + B 1)).toReal /
              networkF T (s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2)
                (fun i => s06_fieldBarrier (convOld Kn ρ Mb n K q).1 m n (T.center i) α) Cs lam) +
              lam.val * (dpen 0 + dpen 1) + Real.log (1 + ε / (2 * Cs.val)) := by
  obtain ⟨L₀, C, c, hL₀, hC, hc, Y, hYm, hmom, hnets⟩ :=
    s08_cell_nets_orth_unif hd Kn ρ hK hRK hRρ hρ hξ hp hp8 hpξ hR hη₇ hp₀ hp₁ hθ1 hθ hpSmall hsmall
      r₀ r₁ η hr₀ hr hη hηr
  refine ⟨L₀, C, c, hL₀, hC, hc, Y, hYm, hmom, ?_⟩
  intro K Mb n L m hmK hKn hL x₀ Sbox Rosc hRosc vc
  -- finiteness of the cell budgets
  obtain ⟨C2, _, hm2⟩ := hmom 2 one_lt_two
  have hfin : ∀ z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb},
      ∀ᵐ ω ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)),
        cellBudget K Mb (vc z) (Y (n - K) L) ω < ⊤ := by
    intro z
    have hmeas := measurable_cellBudget K Mb (vc z) (hYm (n - K) L)
    have hlt : ∫⁻ ω, cellBudget K Mb (vc z) (Y (n - K) L) ω ^ (2 : ℝ)
        ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hm2 K Mb (n - K) L (vc z) hL)
    filter_upwards [ae_lt_top (hmeas.pow_const (2 : ℝ)) hlt] with ω hω
    by_contra hcon
    rw [not_lt, top_le_iff] at hcon
    rw [hcon, ENNReal.top_rpow_of_pos two_pos] at hω
    exact lt_irrefl _ hω
  have hsnd := measurePreserving_snd (μ := stdP) (ν := copyLaw (fun _ : CellIdx d K Mb => stdP))
  have hfin' : ∀ᵐ q ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
      ∀ z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb},
        cellBudget K Mb (vc z) (Y (n - K) L) q.2 < ⊤ :=
    ae_of_ae_map hsnd.measurable.aemeasurable (by
      rw [hsnd.map_eq]; exact ae_all_iff.2 hfin)
  filter_upwards [hnets K Mb n L hKn hL vc, hfin'] with q hq hqfin
  obtain ⟨hgood, hnet⟩ := hq
  refine ⟨hgood, ?_⟩
  intro tt clipped sg hsg z hz hvc T α Cs lam ε hε G hnear hA hAO δ₀ hδ₀ A' K' B hB hmark hlong xs Nset
    hN hx Eset J hEset hEm hEJ hJ hJfin hJpos δ hJδ Zc hZcm hZc0 Aamp cp hcp hAamp htail hcrossK
  have hr₀t := hr₀ tt
  have hrt := hr tt
  have hηt := hη tt
  have hηrt := hηr tt
  set v := vc z with hv
  set r := (dyadicScale (K : ℝ≥0)).1 with hrdef
  have hr0 : 0 < r := (dyadicScale (K : ℝ≥0)).2
  have hrK : r = rscale K := dyadicScale_nat K
  have hnK : (dyadicScale (n : ℝ≥0)).1 ≤ rscale K := by
    rw [dyadicScale_nat, rscale, rscale]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hKn
  set Xc := cellCoarseField Kn K Mb v q.1
  set Gq := coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K q.1
  have hosc := cell_coarse_osc_le (Mb := Mb) Kn ρ hρ hRρ hKn x₀ (hRosc tt) (by linarith) hz q.1
  obtain ⟨core, hcore, -⟩ := hnet tt clipped (fun j => decide (sg j = 1)) z Xc Gq hosc
  rw [s08Orthant_sgOf hsg] at hcore
  -- the old density of the regularized realization is the one of `convRc`
  have e2 : (convOldFields Kn ρ Mb n K q).2 = (convOld Kn ρ Mb n K q).2 :=
    congrArg Prod.snd (convRcR_of_mem (n := n) _ hgood.2.1)
  rw [e2] at hcore
  -- the footprint lies in the inner boxes around the cell centre, hence around the moved centre
  have hfoot_in : ∀ {ρ' : ℝ}, r * (1 / 2 + RK) + (dyadicScale (n : ℝ≥0)).1 * Rρ < ρ' →
      (convFree d K Mb RK ((dyadicScale (n : ℝ≥0)).1 * Rρ) (some z))ᶜ ⊆ obox (cellCenter K z.1) ρ' := by
    intro ρ' h'
    rw [hrK] at h'
    exact convFree_compl_subset_obox hRK z h'
  have hsmallfoot : r * (1 / 2 + RK) + (dyadicScale (n : ℝ≥0)).1 * Rρ < r * (r₀ tt - η tt - τ) - r * sh tt := by
    have h1 : (dyadicScale (n : ℝ≥0)).1 * Rρ ≤ r * Rρ := by
      rw [hrK]; exact mul_le_mul_of_nonneg_right hnK hRρ
    have h2 : r * (sh tt + τ + (1 / 2 + RK + Rρ)) < r * (r₀ tt - η tt) := mul_lt_mul_of_pos_left (hbig tt) hr0
    nlinarith
  have hfoot' : (convFree d K Mb RK ((dyadicScale (n : ℝ≥0)).1 * Rρ) (some z))ᶜ ⊆
      obox v (r * (r₀ tt - η tt - τ)) := by
    intro t ht j
    have h1 : |t j - cellCenter K z.1 j| < r * (r₀ tt - η tt - τ) - r * sh tt := hfoot_in hsmallfoot ht j
    have h2 : |v j - cellCenter K z.1 j| ≤ r * sh tt := hvc j
    have h3 := abs_sub_le (t j) (cellCenter K z.1 j) (v j)
    rw [abs_sub_comm (cellCenter K z.1 j) (v j)] at h3
    linarith
  have hU : (convFree d K Mb RK ((dyadicScale (n : ℝ≥0)).1 * Rρ) (some z))ᶜ ⊆ obox v (r * r₀ tt) :=
    fun t ht i => lt_of_lt_of_le (hfoot' ht i)
      (mul_le_mul_of_nonneg_left (by linarith) hr0.le)
  have hAU : Disjoint (blockHomothety v r '' ((fun x => v + x) ''
        (s08Band (r₀ tt - η tt - τ) (r₁ tt + η tt + τ) ∩ s08OrthantInt clipped sg)))
      (convFree d K Mb RK ((dyadicScale (n : ℝ≥0)).1 * Rρ) (some z))ᶜ :=
    ((band_disjoint_obox v hr0).mono_left
      (Set.image_mono (Set.image_mono Set.inter_subset_left))).mono_right hfoot'
  have hGO : G.graph.trace ∩ (cbox v (r * r₁ tt) \ obox v (r * r₀ tt)) ⊆
      blockHomothety v r '' ((fun x => v + x) '' s08OrthantInt clipped sg) :=
    fun y hy => hAO ⟨G.graph_subset hy.1, hy.2.1⟩
  -- push §8's closed-orthant net off the face
  have hfree := netAttachesFree_of_push
    (f := fun y => (s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2).val y)
    (s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2).val.continuous hcore
    (Set.image_mono (Set.image_mono (s08OrthantInt_subset clipped sg))) (orthDir clipped sg)
    (mul_pos hr0 hτ) (fun x hx t ht htle => orth_push_mem hsg hr0 hx (Or.inl ht) ht.le htle)
    (fun x hx t ht htle => orth_push_mem hsg hr0 hx.1 (Or.inr hx.2) ht htle) hδ₀
  have hBg : ENNReal.ofReal (3 * C * refRR Kn ρ ξ p R η₇ p₀ (n - K) *
        Real.exp (-(c * Real.log 2) * L)) *
      ENNReal.ofReal (Real.exp (ξ * (Xc + Gq))) * (ENNReal.ofReal (Real.exp (ξ * (Xc - Gq))))⁻¹ *
      ∫⁻ y in G.graph.trace ∩ (cbox v (r * r₁ tt) \ obox v (r * r₀ tt)),
        ENNReal.ofReal ((s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2).val y)
        ∂(Measure.hausdorffMeasure 1) +
      (ENNReal.ofReal r * (ENNReal.ofReal (Real.exp (ξ * (Xc + Gq))) *
        (ENNReal.ofReal (refB Kn ρ ξ p R η₇ p₀ (n - K)) *
          cellBudget K Mb v (Y (n - K) L) q.2)) + ENNReal.ofReal δ₀) ≠ ⊤ := by
    have hinv : (ENNReal.ofReal (Real.exp (ξ * (Xc - Gq))))⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.2 (by simpa using Real.exp_pos (ξ * (Xc - Gq)))
    have hband : ∫⁻ y in G.graph.trace ∩ (cbox v (r * r₁ tt) \ obox v (r * r₀ tt)),
        ENNReal.ofReal ((s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2).val y)
        ∂(Measure.hausdorffMeasure 1) ≠ ⊤ :=
      ne_top_of_le_ne_top (G.density_mass_lt_top (s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2)).ne
        (lintegral_mono_set inter_subset_left)
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hinv) hband, ?_⟩
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hqfin z).ne)),
      ENNReal.ofReal_ne_top⟩
  exact conv_active_increment_net_free Kn hK ρ hRρ hρ hmK T ξ α Cs lam q.1 (fun j => copyZ j q.2)
    (some z) (copyZ' (some z) q.2) (isOpen_convFree d K Mb RK _ (some z))
    (fun t ht => convFree_foot ht) hgood.1.1 (hgood.1.2 (some z)) hε G hnear v
    (mul_lt_mul_of_pos_left (hr tt) hr0) hU hfree hGO hBg hA hAU A' K' B hB hmark hlong xs Nset hN hx Eset J
    hEset hEm hEJ hJ hJfin hJpos hJδ Zc hZcm hZc0 Aamp hcp hAamp htail hcrossK

/-- **SV-09.19 at every active cell of a box ambient (item 3, end to end).** For `T.ambient` an open
box `openBox a b` with sides larger than `2^{-K} S (d+1)`, the template `kz z ≤ d`, the orthant and the
working centre `vc z` of every cell are selected by `face_reduction_near` (deterministic, before the
almost-sure statement), and `conv_active_increment_s08_face_unif` applies at every cell whose centre lies
within `2^{-K} S 0` of the box (with `S 0 ≥ 1/2 + R_K + R_ρ` this is every cell whose refresh footprint
can meet the box): no geometric hypothesis on the band is left. -/
theorem conv_active_increment_box (hd : 3 ≤ d) (Kn : NoiseKernel d) (ρ : Mollifier d)
    {RK Rρ : ℝ} (hK : ∀ v, RK ≤ ‖v‖ → Kn.1 v = 0) (hRK : 0 ≤ RK) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    {p : ℝ} (hp : 0 < p) (hp8 : p < 1 / 8) (hpξ : 2 * p * ξ ^ 2 < ξ * annularQ Kn ξ)
    {R : ℕ} (hR : 0 < R) {η₇ : ℝ} (hη₇ : 0 < η₇) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {θ : ℝ≥0∞} (hθ1 : θ ≤ 1) (hθ : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹)
    (hpSmall : (7 : ℝ≥0∞) ^ d * ENNReal.ofReal p₀ ≤
      θ ^ ((⌈2 * (5 * (R : ℝ) + RK + (Rρ + 1)) / (R : ℝ)⌉₊ + 1) ^ d))
    (hsmall : ENNReal.ofReal p₀ ≤ θ ^ ((⌈2 * (2 * (R : ℝ) + (RK + (Rρ + 1)))⌉₊ + 1) ^ d))
    (r₀ r₁ η : Fin (d + 1) → ℝ) (hr₀ : ∀ t, 0 < r₀ t)
    (hr : ∀ t, r₀ t < r₁ t) (hη : ∀ t, 0 < η t) (hηr : ∀ t, η t ≤ r₀ t)
    {τ : ℝ} (hτ : 0 < τ) (S : ℕ → ℝ) (hS0 : 0 ≤ S 0) (hS : Monotone S)
    (hlink : ∀ t : Fin (d + 1), r₁ t + η t + τ ≤ S (t + 1))
    (hbig : ∀ t : Fin (d + 1), S t + τ + (1 / 2 + RK + Rρ) < r₀ t - η t) :
    ∃ (L₀ : ℕ) (C c : ℝ), 1 ≤ L₀ ∧ 0 < C ∧ 0 < c ∧
    ∃ Y : ℕ → ℕ → Coord → ℝ≥0∞, (∀ N L, Measurable (Y N L)) ∧
      (∀ q : ℝ, 1 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ (K Mb N L : ℕ) (z : Space d), L₀ ≤ L →
        ∫⁻ ω, cellBudget K Mb z (Y N L) ω ^ q ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)) ≤
          ENNReal.ofReal (Real.exp (Cq * L))) ∧
      ∀ (K Mb n L m : ℕ), m ≤ K → K ≤ n → L₀ ≤ L →
      ∀ (x₀ : Space d) (Sbox Rosc : ℝ), (∀ t, r₁ t + η t + Rρ ≤ Rosc) →
      ∀ (a b : Fin d → ℝ), (∀ i, (dyadicScale (K : ℝ≥0)).1 * S (d + 1) < b i - a i) →
      ∃ (kz : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} → Fin (d + 1))
        (vc : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} → Space d),
      (∀ z, cellCenter K z.1 ∈ openBox (fun i => a i - (dyadicScale (K : ℝ≥0)).1 * S 0)
          (fun i => b i + (dyadicScale (K : ℝ≥0)).1 * S 0) →
        ∀ j, |vc z j - cellCenter K z.1 j| ≤ (dyadicScale (K : ℝ≥0)).1 * S (kz z)) ∧
      ∀ᵐ q ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
        q ∈ convActiveGood Kn ρ K Mb ∧
        ∀ (z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb}), cellCenter K z.1 ∈ openBox (fun i => a i - (dyadicScale (K : ℝ≥0)).1 * S 0)
          (fun i => b i + (dyadicScale (K : ℝ≥0)).1 * S 0) →
        vc z ∈ Osc.box x₀ Sbox →
        ∀ (T : NetworkGeometry d) (α : ℝ) (Cs : Scale) (lam : NetworkPenaltyParameter) {ε : ℝ},
        0 ≤ ε → ∀ (G : MarkedPolygonalNetwork T),
        G.objective (s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2)
            (fun i => s06_fieldBarrier (convOld Kn ρ Mb n K q).1 m n (T.center i) α) Cs lam ≤
          networkF T (s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2)
            (fun i => s06_fieldBarrier (convOld Kn ρ Mb n K q).1 m n (T.center i) α) Cs lam + ε →
        T.ambient = openBox a b →
        ∀ {δ₀ : ℝ}, 0 < δ₀ →
        ∀ (A' : Fin 2 → Set (Space d)) (K' : Fin 2 → PolygonalTrace (Space d)) (B : Fin 2 → ℝ≥0∞),
        (∀ i, B i ≠ ⊤) →
        (∀ i, (G.mark i).trace ∩ obox (vc z) ((dyadicScale (K : ℝ≥0)).1 * r₀ (kz z)) = ∅ ∨
          (SurgeryOut (G.mark i) (vc z) ((dyadicScale (K : ℝ≥0)).1 * r₀ (kz z))
              ((dyadicScale (K : ℝ≥0)).1 * r₁ (kz z)) (A' i) (K' i).trace
              (fun y => ENNReal.ofReal ((s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2).val y)) (B i) ∧
            A' i ⊆ T.target i ∧
            Disjoint (A' i) (convFree d K Mb RK ((dyadicScale (n : ℝ≥0)).1 * Rρ) (some z))ᶜ ∧
            Ioo ((vc z) (T.coordinate i) - (dyadicScale (K : ℝ≥0)).1 * r₁ (kz z))
                ((vc z) (T.coordinate i) + (dyadicScale (K : ℝ≥0)).1 * r₁ (kz z)) ⊆
              T.coord i '' (K' i).trace)) →
        (∀ i, 2 * ((dyadicScale (K : ℝ≥0)).1 * r₁ (kz z)) ≤ T.right i - T.left i) →
        ∀ (xs : Fin 2 → ℝ → Space d) (Nset : Fin 2 → Set ℝ), (∀ i, volume (Nset i) = 0) →
        (∀ i, ∀ t ∈ Icc (T.left i) (T.right i), t ∉ Nset i → xs i t ∈ (G.mark i).trace ∧
          T.coord i (xs i t) = t ∧
          ∀ y ∈ (G.mark i).trace, T.coord i y = t →
            (s06_fieldBarrier (convOld Kn ρ Mb n K q).1 m n (T.center i) α).val (xs i t) ≤
            (s06_fieldBarrier (convOld Kn ρ Mb n K q).1 m n (T.center i) α).val y) →
        ∀ (Eset J : Fin 2 → Set ℝ),
        (∀ i, Eset i = {t | t ∈ Icc (T.left i) (T.right i) ∧
          xs i t ∈ obox (vc z) ((dyadicScale (K : ℝ≥0)).1 * r₁ (kz z))}) →
        (∀ i, MeasurableSet (Eset i)) → (∀ i, Eset i ⊆ J i) →
        (∀ i, MeasurableSet (J i)) → (∀ i, volume (J i) < ⊤) →
        (∀ i, 0 < volume.real (J i)) → ∀ {δ : ℝ},
        (∀ i, volume.real (J i) ≤ δ * (T.right i - T.left i)) →
        ∀ (Zc : Fin 2 → ℝ → ℝ), (∀ i, Measurable (Zc i)) → (∀ i, ∀ t ∈ J i, 0 ≤ Zc i t) →
        ∀ (Aamp : Fin 2 → ℝ) {cp : ℝ}, 0 < cp → (∀ i, 1 ≤ Aamp i) →
        (∀ i, ∀ u ≥ 0, volume.real {t | t ∈ J i ∧ u < Zc i t} ≤
          volume.real (J i) * min 1 (Aamp i * Real.exp (-cp * u))) →
        (∀ i, ∀ t ∈ J i, ∃ y ∈ (K' i).trace, T.coord i y = t ∧
          (s06_fieldBarrier (convNew Kn ρ Mb n K (some z) q).1 m n (T.center i) α).val y ≤
            Zc i t) →
        ∃ dpen : Fin 2 → ℝ,
          (∀ i, 0 ≤ dpen i ∧ (volume.real (Eset i) / (T.right i - T.left i) = 0 → dpen i = 0) ∧
            (0 < volume.real (Eset i) / (T.right i - T.left i) →
              dpen i ≤ cp⁻¹ * (volume.real (Eset i) / (T.right i - T.left i)) *
                ((1 + Real.log (Aamp i)) +
                  Real.log (δ / (volume.real (Eset i) / (T.right i - T.left i))))) ∧
            volume.real (Eset i) / (T.right i - T.left i) ≤ δ) ∧
          max (s06_logRatioF T ξ α m n Cs lam (convNew Kn ρ Mb n K (some z) q) -
            s06_logRatioF T ξ α m n Cs lam (convOld Kn ρ Mb n K q)) 0 ≤
            Real.log (1 + ((ENNReal.ofReal (3 * C * refRR Kn ρ ξ p R η₇ p₀ (n - K) *
                  Real.exp (-(c * Real.log 2) * L)) *
                ENNReal.ofReal (Real.exp (ξ * (cellCoarseField Kn K Mb (vc z) q.1 +
                  coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K q.1))) *
                (ENNReal.ofReal (Real.exp (ξ * (cellCoarseField Kn K Mb (vc z) q.1 -
                  coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K q.1))))⁻¹ *
                ∫⁻ y in G.graph.trace ∩ (cbox (vc z) ((dyadicScale (K : ℝ≥0)).1 * r₁ (kz z)) \
                    obox (vc z) ((dyadicScale (K : ℝ≥0)).1 * r₀ (kz z))),
                  ENNReal.ofReal ((s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2).val y)
                  ∂(Measure.hausdorffMeasure 1) +
              (ENNReal.ofReal (dyadicScale (K : ℝ≥0)).1 *
                (ENNReal.ofReal (Real.exp (ξ * (cellCoarseField Kn K Mb (vc z) q.1 +
                  coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K q.1))) *
                  (ENNReal.ofReal (refB Kn ρ ξ p R η₇ p₀ (n - K)) *
                    cellBudget K Mb (vc z) (Y (n - K) L) q.2)) + ENNReal.ofReal δ₀)) + (B 0 + B 1)).toReal /
              networkF T (s06_fieldDensity ξ (convOld Kn ρ Mb n K q).2)
                (fun i => s06_fieldBarrier (convOld Kn ρ Mb n K q).1 m n (T.center i) α) Cs lam) +
              lam.val * (dpen 0 + dpen 1) + Real.log (1 + ε / (2 * Cs.val)) := by
  obtain ⟨L₀, C, c, hL₀, hC, hc, Y, hYm, hmom, hmain⟩ :=
    conv_active_increment_s08_face_unif hd Kn ρ hK hRK hRρ hρ hξ hp hp8 hpξ hR hη₇ hp₀ hp₁ hθ1 hθ
      hpSmall hsmall r₀ r₁ η (fun t => S t) hr₀ hr hη hηr hτ hbig
  refine ⟨L₀, C, c, hL₀, hC, hc, Y, hYm, hmom, ?_⟩
  intro K Mb n L m hmK hKn hL x₀ Sbox Rosc hRosc a b hbox
  set r := (dyadicScale (K : ℝ≥0)).1 with hrdef
  have hr0 : 0 < r := (dyadicScale (K : ℝ≥0)).2
  have hsel : ∀ z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb},
      ∃ (k : Fin (d + 1)) (clipped : Finset (Fin d)) (sg : Fin d → ℤ) (v : Space d),
        cellCenter K z.1 ∈ openBox (fun i => a i - r * S 0) (fun i => b i + r * S 0) → IsSignVec clipped sg ∧
          (∀ i, |v i - cellCenter K z.1 i| ≤ r * S k) ∧
          (∀ α : ℝ, blockHomothety v r '' ((fun x => v + x) ''
            (s08Band α (S (k + 1)) ∩ s08OrthantInt clipped sg)) ⊆ openBox a b) ∧
          openBox a b ⊆ blockHomothety v r '' ((fun x => v + x) '' s08OrthantInt clipped sg) := by
    intro z
    by_cases hz : cellCenter K z.1 ∈ openBox (fun i => a i - r * S 0) (fun i => b i + r * S 0)
    · obtain ⟨k, hkd, clipped, sg, v, h1, h2, h3, h4⟩ := face_reduction_near hr0 S hS0 hS hbox hz
      exact ⟨⟨k, Nat.lt_succ_of_le hkd⟩, clipped, sg, v, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨0, ∅, fun _ => 1, 0, fun h => absurd h hz⟩
  choose kz clz sgz vz hfr using hsel
  refine ⟨kz, vz, fun z hz j => (hfr z hz).2.1 j, ?_⟩
  filter_upwards [hmain K Mb n L m hmK hKn hL x₀ Sbox Rosc hRosc vz] with q hq
  refine ⟨hq.1, ?_⟩
  intro z hzbox hzw T α Cs lam ε hε G hnear hamb δ₀ hδ₀
  obtain ⟨hsg, hshift, hband, hall⟩ := hfr z hzbox
  have hsub : s08Band (r₀ (kz z) - η (kz z) - τ) (r₁ (kz z) + η (kz z) + τ) ∩
      s08OrthantInt (clz z) (sgz z) ⊆
      s08Band (r₀ (kz z) - η (kz z) - τ) (S ((kz z : ℕ) + 1)) ∩ s08OrthantInt (clz z) (sgz z) :=
    fun x hx => ⟨⟨fun i => lt_of_lt_of_le (hx.1.1 i) (hlink (kz z)), hx.1.2⟩, hx.2⟩
  have hA : blockHomothety (vz z) r '' ((fun x => vz z + x) ''
      (s08Band (r₀ (kz z) - η (kz z) - τ) (r₁ (kz z) + η (kz z) + τ) ∩
        s08OrthantInt (clz z) (sgz z))) ⊆ T.ambient := by
    rw [hamb]
    exact (Set.image_mono (Set.image_mono hsub)).trans (hband _)
  have hAO : T.ambient ∩ cbox (vz z) (r * r₁ (kz z)) ⊆
      blockHomothety (vz z) r '' ((fun x => vz z + x) '' s08OrthantInt (clz z) (sgz z)) :=
    fun x hx => hall (hamb ▸ hx.1)
  exact hq.2 (kz z) (clz z) (sgz z) hsg z hzw hshift T α Cs lam hε G hnear hA hAO hδ₀

end PositiveQMetric

#print axioms PositiveQMetric.isSignVec_sgOf
#print axioms PositiveQMetric.s08Orthant_sgOf
#print axioms PositiveQMetric.s08OrthantInt_sgOf
#print axioms PositiveQMetric.NetAttachesIn.mono_coef
#print axioms PositiveQMetric.coef_mono
#print axioms PositiveQMetric.s08_reference_net_orth_unif
#print axioms PositiveQMetric.s08_cell_nets_orth_unif
#print axioms PositiveQMetric.conv_active_increment_s08_face_unif
#print axioms PositiveQMetric.conv_active_increment_box
