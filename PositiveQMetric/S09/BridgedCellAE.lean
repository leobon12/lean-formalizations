import PositiveQMetric.S09.BridgedCellReg

/-!
# The per-ε clause off a null set of configurations, and the block count (bridged, SV-09.19/20)

`S09CellBlockDataAE` is `S09CellBlockData` with
* the increment inequality required only on a measurable set `A` of configurations of full
  `stdP ⊗ copyLaw` measure (fixed before `ε`), e.g. the configurations that are good for every sharp
  kernel before and after every refresh, where refresh locality (`cellRc_refresh_eqOn`) holds;
* no block-count clause.

`blockData_of_AE` restores the full clause set. Off `A` the increment is absorbed by the penalty
terms: `xf = x₀ > 0`, `d = (Δ + 1)/λ` and a coefficient `Pc ≥ d/(Cent x₀) + 1` (and `M ≥ Pc`); `M`
changes only on the null set, so its `L²` bound is unchanged, and `h ↦ d(h, ω)` stays integrable because
every coarse section of the block functional is (`cell_YsR_sections`).
`cellIdx_card_le` bounds the number of cell blocks by `(1 + (2M+3)^d) e^{(d log 2) K}`.

`network_bernstein_actual_cellAE`: Proposition 9.3, (9.8), for the actual sharp fields, with remaining
hypothesis `S09CellBlockDataAE` for the cell blocks.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open scoped NNReal Classical

namespace PositiveQMetric

variable {d : ℕ}

/-- The block data with the increment required off a null set of configurations and without the
block count. -/
def S09CellBlockDataAE {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {E : ι → Type}
    [∀ i, MeasurableSpace (E i)] (ν : ∀ i, Measure (E i))
    (Ys : Coord × (∀ i, E i) → ℝ) (G : Coord → ℝ) (X : ι → Coord → ℝ) (R s lam : ℝ)
    (m K L : ℕ) (Cn C aT ξ k _N _gc Eexp Θ carm Dδ Bx Cent Aco : ℝ) (q : ℕ) : Prop :=
  ∃ (Fx : ι → CopySpace E → ℝ)
    (Pc : Fin 2 → ι → Coord × CopySpace E → ℝ) (M : Coord × CopySpace E → ℝ)
    (A : Set (Coord × CopySpace E)),
    MeasurableSet A ∧ (stdP.prod (copyLaw ν)) Aᶜ = 0 ∧
    (∀ S, Measurable (Fx S)) ∧ (∀ ω S, 0 ≤ Fx S ω) ∧
    (∀ S, Integrable (fun ω => Fx S ω ^ (2 * q)) (copyLaw ν)) ∧
    (∀ S, (∫ ω, Fx S ω ^ (2 * q) ∂(copyLaw ν)) ≤ Real.exp (Eexp * L)) ∧
    Integrable (fun p => M p ^ 2) (stdP.prod (copyLaw ν)) ∧
    (∫ p, M p ^ 2 ∂(stdP.prod (copyLaw ν))) ≤ (Aco * ((K : ℝ) + s + L + 1)) ^ 2 ∧
    (∀ p i S, 1 ≤ Pc i S p) ∧ (∀ p i S, Pc i S p ≤ M p) ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 2 * Cn →
      ∃ (u θ : ι → Coord × CopySpace E → ℝ) (xf d : Fin 2 → ι → Coord × CopySpace E → ℝ),
        (∀ S, Measurable (u S)) ∧ (∀ S p, 0 ≤ u S p) ∧
        (∀ S h ω, u S (h, ω) ≤ (k * R * Fx S ω) *
          (Real.exp (C * G h) * min 1 ((2 : ℝ) ^ (-aT * (K : ℝ)) * Real.exp (ξ * X S h)))) ∧
        (∀ h ω, ∑ S, u S (h, ω) ≤
          k * R * (Finset.univ.sup' Finset.univ_nonempty fun T => Fx T ω) *
            Real.exp (C * G h)) ∧
        (∀ S, Measurable (θ S)) ∧ (∀ p S, 0 ≤ θ S p) ∧ (∀ p, ∑ S, θ S p ≤ Θ) ∧
        (∀ i S, Measurable (d i S)) ∧
        (∀ S ω, Integrable (fun h => d 0 S (h, ω) + d 1 S (h, ω)) stdP) ∧
        (∀ p i S, 0 ≤ xf i S p) ∧ (∀ p i S, xf i S p ≤ Dδ * (2 : ℝ) ^ ((m : ℝ) - K)) ∧
        (∀ p i, ∑ S, xf i S p ≤ Bx) ∧ (∀ p i S, 0 ≤ d i S p) ∧
        (∀ p i S, xf i S p = 0 → d i S p = 0) ∧
        (∀ p i S, 0 < xf i S p → d i S p ≤ Cent * xf i S p *
          (Pc i S p + Real.log (Dδ * (2 : ℝ) ^ ((m : ℝ) - K) / xf i S p))) ∧
        (∀ S h ω, (h, ω) ∈ A → max (Ys (h, Function.update (fun j => copyZ j ω) S (copyZ' S ω)) -
          Ys (h, fun j => copyZ j ω)) 0 ≤
            u S (h, ω) + (R * (2 : ℝ) ^ (-carm * L)) * Real.exp (C * G h) * θ S (h, ω) +
              lam * (d 0 S (h, ω) + d 1 S (h, ω)) + Real.log (1 + ε / (2 * Cn)))

/-- **Absorbing the null set of configurations.** -/
theorem blockData_of_AE {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {E : ι → Type} [∀ i, MeasurableSpace (E i)] {ν : ∀ i, Measure (E i)}
    [∀ i, IsProbabilityMeasure (ν i)]
    {Ys : Coord × (∀ i, E i) → ℝ} {G : Coord → ℝ} {X : ι → Coord → ℝ} {R s lam : ℝ}
    {m K L : ℕ} {Cn C aT ξ k N gc Eexp Θ carm Dδ Bx Cent Aco : ℝ} {q : ℕ}
    (hYm : Measurable Ys) (hsec : ∀ x, Integrable (fun h => Ys (h, x)) stdP)
    (hcard : (Fintype.card ι : ℝ) ≤ N * Real.exp (gc * K))
    (hBx : 0 < Bx) (hCent : 0 < Cent) (hDδ : 0 < Dδ) (hCn : 0 < Cn) (hlam : 0 < lam)
    (hR : 0 ≤ R)
    (h : S09CellBlockDataAE ν Ys G X R s lam m K L Cn C aT ξ k N gc Eexp Θ carm Dδ Bx Cent Aco q) :
    S09CellBlockData ν Ys G X R s lam m K L Cn C aT ξ k N gc Eexp Θ carm Dδ Bx Cent Aco q := by
  obtain ⟨Fx, Pc, M, A, hA, hAc, hFm, hF0, hFi, hFmom, hM2, hMmom, hP1, hPM, hε⟩ := h
  have hAae : ∀ᵐ p ∂(stdP.prod (copyLaw ν)), p ∈ A := by
    rw [ae_iff]
    exact hAc
  -- the refresh increment
  set incr : ι → Coord × CopySpace E → ℝ := fun S p =>
    max (Ys (p.1, Function.update (fun j => copyZ j p.2) S (copyZ' S p.2)) -
      Ys (p.1, fun j => copyZ j p.2)) 0 with hincr
  have hupd : ∀ S, Measurable (fun p : Coord × CopySpace E =>
      Function.update (fun j => copyZ j p.2) S (copyZ' S p.2)) := by
    intro S
    refine measurable_pi_iff.2 fun j => ?_
    by_cases hj : j = S
    · subst hj
      simp only [Function.update_self]
      exact (measurable_copyZ' (E := E) j).comp measurable_snd
    · simp only [Function.update_of_ne hj]
      exact (measurable_copyZ (E := E) j).comp measurable_snd
  have hold : Measurable (fun p : Coord × CopySpace E => (fun j => copyZ j p.2)) :=
    measurable_pi_iff.2 fun j => (measurable_copyZ (E := E) j).comp measurable_snd
  have hincr_m : ∀ S, Measurable (incr S) := fun S =>
    ((hYm.comp (measurable_fst.prodMk (hupd S))).sub
      (hYm.comp (measurable_fst.prodMk hold))).max measurable_const
  have hincr0 : ∀ S p, 0 ≤ incr S p := fun S p => le_max_right _ _
  have hincr_i : ∀ S ω, Integrable (fun h => incr S (h, ω)) stdP := by
    intro S ω
    have h1 := hsec (Function.update (fun j => copyZ j ω) S (copyZ' S ω))
    have h2 := hsec (fun j => copyZ j ω)
    refine ((h1.abs.add h2.abs)).mono'
      ((hincr_m S).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun h => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hincr0 S _)]
    have e1 := le_abs_self (Ys (h, Function.update (fun j => copyZ j ω) S (copyZ' S ω)))
    have e2 := neg_abs_le (Ys (h, fun j => copyZ j ω))
    show max (Ys (h, Function.update (fun j => copyZ j ω) S (copyZ' S ω)) -
      Ys (h, fun j => copyZ j ω)) 0 ≤
        |Ys (h, Function.update (fun j => copyZ j ω) S (copyZ' S ω))| + |Ys (h, fun j => copyZ j ω)|
    exact max_le (by linarith) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  -- the absorption constants
  have hcard0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hD2 : 0 < Dδ * (2 : ℝ) ^ ((m : ℝ) - K) := mul_pos hDδ (Real.rpow_pos_of_pos two_pos _)
  set x₀ : ℝ := min (Dδ * (2 : ℝ) ^ ((m : ℝ) - K)) (Bx / Fintype.card ι) with hx₀
  have hx₀pos : 0 < x₀ := lt_min hD2 (div_pos hBx hcard0)
  have hx₀1 : x₀ ≤ Dδ * (2 : ℝ) ^ ((m : ℝ) - K) := min_le_left _ _
  have hx₀2 : (Fintype.card ι : ℝ) * x₀ ≤ Bx := by
    have := min_le_right (Dδ * (2 : ℝ) ^ ((m : ℝ) - K)) (Bx / Fintype.card ι)
    rw [← hx₀] at this
    calc (Fintype.card ι : ℝ) * x₀ ≤ Fintype.card ι * (Bx / Fintype.card ι) :=
          mul_le_mul_of_nonneg_left this hcard0.le
      _ = Bx := by field_simp
  have hlogx₀ : 0 ≤ Real.log (Dδ * (2 : ℝ) ^ ((m : ℝ) - K) / x₀) :=
    Real.log_nonneg ((one_le_div hx₀pos).2 hx₀1)
  set D : ι → Coord × CopySpace E → ℝ := fun S p => (incr S p + 1) / lam with hDdef
  have hD0 : ∀ S p, 0 ≤ D S p := fun S p => div_nonneg (by linarith [hincr0 S p]) hlam.le
  set Pc' : Fin 2 → ι → Coord × CopySpace E → ℝ := fun i S p =>
    if p ∈ A then Pc i S p else max (Pc i S p) (D S p / (Cent * x₀) + 1) with hPc'
  set M' : Coord × CopySpace E → ℝ := fun p =>
    if p ∈ A then M p else max (M p) (Finset.univ.sup' Finset.univ_nonempty
      (fun r : Fin 2 × ι => Pc' r.1 r.2 p)) with hM'
  have hMeq : (fun p => M p ^ 2) =ᵐ[stdP.prod (copyLaw ν)] fun p => M' p ^ 2 := by
    filter_upwards [hAae] with p hp
    simp only [hM', hp, ↓reduceIte]
  refine ⟨Fx, Pc', M', hFm, hF0, hFi, hcard, hFmom, hM2.congr hMeq, ?_, ?_, ?_, ?_⟩
  · rw [← integral_congr_ae hMeq]
    exact hMmom
  · intro p i S
    by_cases hp : p ∈ A
    · simp only [hPc', hp, ↓reduceIte]
      exact hP1 p i S
    · simp only [hPc', hp, ↓reduceIte]
      exact le_max_of_le_left (hP1 p i S)
  · intro p i S
    by_cases hp : p ∈ A
    · simp only [hPc', hM', hp, ↓reduceIte]
      exact hPM p i S
    · have h1 : Pc' i S p ≤ Finset.univ.sup' Finset.univ_nonempty
          (fun r : Fin 2 × ι => Pc' r.1 r.2 p) :=
        Finset.le_sup' (fun r : Fin 2 × ι => Pc' r.1 r.2 p) (Finset.mem_univ (i, S))
      have h2 : M' p = max (M p) (Finset.univ.sup' Finset.univ_nonempty
          (fun r : Fin 2 × ι => Pc' r.1 r.2 p)) := by
        simp only [hM', hp, ↓reduceIte]
      rw [h2]
      exact h1.trans (le_max_right _ _)
  · intro ε hε0 hε2
    obtain ⟨u, θ, xf, dd, hum, hu0, hub, husum, hθm, hθ0, hθs, hdm, hdi, hxf0, hxfle, hxfs,
      hd0, hxd, hdxf, hinc⟩ := hε ε hε0 hε2
    set d' : Fin 2 → ι → Coord × CopySpace E → ℝ := fun i S p =>
      if p ∈ A then dd i S p else D S p with hd'
    set xf' : Fin 2 → ι → Coord × CopySpace E → ℝ := fun i S p =>
      if p ∈ A then xf i S p else x₀ with hxf'
    have hd'0 : ∀ p i S, 0 ≤ d' i S p := by
      intro p i S
      by_cases hp : p ∈ A
      · simp only [hd', hp, ↓reduceIte]
        exact hd0 p i S
      · simp only [hd', hp, ↓reduceIte]
        exact hD0 S p
    have hd'm : ∀ i S, Measurable (d' i S) := fun i S =>
      Measurable.ite hA (hdm i S) (((hincr_m S).add_const 1).div_const lam)
    refine ⟨u, θ, xf', d', hum, hu0, hub, husum, hθm, hθ0, hθs, hd'm, ?_, ?_, ?_, ?_, hd'0, ?_,
      ?_, ?_⟩
    · intro S ω
      have hdd : ∀ i, Integrable (fun h => dd i S (h, ω)) stdP := by
        intro i
        refine (hdi S ω).mono' ((hdm i S).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          (ae_of_all _ fun h => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hd0 _ i S)]
        match i with
        | 0 => linarith [hd0 (h, ω) 1 S]
        | 1 => linarith [hd0 (h, ω) 0 S]
      have hDi : Integrable (fun h => D S (h, ω)) stdP :=
        ((hincr_i S ω).add (integrable_const 1)).div_const lam
      have hdom : Integrable (fun h => (dd 0 S (h, ω) + D S (h, ω)) + (dd 1 S (h, ω) + D S (h, ω)))
          stdP := ((hdd 0).add hDi).add ((hdd 1).add hDi)
      refine hdom.mono' (((hd'm 0 S).add (hd'm 1 S)).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable (ae_of_all _ fun h => ?_)
      have hle : ∀ i, d' i S (h, ω) ≤ dd i S (h, ω) + D S (h, ω) := by
        intro i
        by_cases hp : (h, ω) ∈ A
        · simp only [hd', hp, ↓reduceIte]
          linarith [hD0 S (h, ω)]
        · simp only [hd', hp, ↓reduceIte]
          linarith [hd0 (h, ω) i S]
      rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (hd'0 _ 0 S) (hd'0 _ 1 S))]
      linarith [hle 0, hle 1]
    · intro p i S
      by_cases hp : p ∈ A
      · simp only [hxf', hp, ↓reduceIte]
        exact hxf0 p i S
      · simp only [hxf', hp, ↓reduceIte]
        exact hx₀pos.le
    · intro p i S
      by_cases hp : p ∈ A
      · simp only [hxf', hp, ↓reduceIte]
        exact hxfle p i S
      · simp only [hxf', hp, ↓reduceIte]
        exact hx₀1
    · intro p i
      by_cases hp : p ∈ A
      · simp only [hxf', hp, ↓reduceIte]
        exact hxfs p i
      · simp only [hxf', hp, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact hx₀2
    · intro p i S hx
      by_cases hp : p ∈ A
      · simp only [hxf', hd', hp, ↓reduceIte] at hx ⊢
        exact hxd p i S hx
      · simp only [hxf', hp, ↓reduceIte] at hx
        exact absurd hx hx₀pos.ne'
    · intro p i S hx
      by_cases hp : p ∈ A
      · simp only [hxf', hd', hPc', hp, ↓reduceIte] at hx ⊢
        exact hdxf p i S hx
      · simp only [hxf', hd', hPc', hp, ↓reduceIte]
        have hPc : D S p / (Cent * x₀) + 1 ≤ max (Pc i S p) (D S p / (Cent * x₀) + 1) :=
          le_max_right _ _
        have hCx : 0 < Cent * x₀ := mul_pos hCent hx₀pos
        have h1 : D S p ≤ Cent * x₀ * (D S p / (Cent * x₀) + 1) := by
          rw [mul_add, mul_div_cancel₀ _ hCx.ne', mul_one]
          linarith
        calc D S p ≤ Cent * x₀ * (D S p / (Cent * x₀) + 1) := h1
          _ ≤ Cent * x₀ * max (Pc i S p) (D S p / (Cent * x₀) + 1) :=
            mul_le_mul_of_nonneg_left hPc hCx.le
          _ ≤ Cent * x₀ * (max (Pc i S p) (D S p / (Cent * x₀) + 1) +
              Real.log (Dδ * (2 : ℝ) ^ ((m : ℝ) - K) / x₀)) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hlogx₀) hCx.le
    · intro S h ω
      by_cases hp : (h, ω) ∈ A
      · simp only [hd', hp, ↓reduceIte]
        exact hinc S h ω hp
      · simp only [hd', hp, ↓reduceIte]
        have hlog : 0 ≤ Real.log (1 + ε / (2 * Cn)) :=
          Real.log_nonneg (by have := div_pos hε0 (mul_pos two_pos hCn); linarith)
        have hθt : 0 ≤ (R * (2 : ℝ) ^ (-carm * L)) * Real.exp (C * G h) * θ S (h, ω) :=
          mul_nonneg (mul_nonneg (mul_nonneg hR (Real.rpow_pos_of_pos two_pos _).le)
            (Real.exp_pos _).le) (hθ0 _ S)
        have hlD : lam * (D S (h, ω) + D S (h, ω)) = 2 * (incr S (h, ω) + 1) := by
          simp only [hDdef]
          field_simp
          ring
        have hu := hu0 S (h, ω)
        have hi := hincr0 S (h, ω)
        change incr S (h, ω) ≤ _
        rw [hlD]
        linarith

/-- The number of cell blocks. -/
theorem cellIdx_card_le (d K Mb : ℕ) :
    (Fintype.card (CellIdx d K Mb) : ℝ) ≤
      (1 + (2 * Mb + 3 : ℝ) ^ d) * Real.exp ((d * Real.log 2) * K) := by
  have h1 : Fintype.card (CellIdx d K Mb) = (fineBlockBox d K Mb).card + 1 := by
    rw [Fintype.card_option, Fintype.card_coe]
  have h2 := fineBlockBox_card_le d K Mb
  have h3 : Real.exp ((d * Real.log 2) * K) = (2 : ℝ) ^ (d * K) := by
    rw [← Real.exp_log (pow_pos two_pos (d * K)), Real.log_pow]
    push_cast
    ring_nf
  rw [h1, h3]
  have h4 : ((fineBlockBox d K Mb).card : ℝ) ≤ (2 * Mb + 3 : ℝ) ^ d * 2 ^ (d * K) := by
    exact_mod_cast h2
  have h5 : (1 : ℝ) ≤ 2 ^ (d * K) := one_le_pow₀ (by norm_num)
  push_cast
  nlinarith

/-- **Proposition 9.3, (9.8), for the actual sharp fields on the paper's probability space.**
Built: the full-field realization, the coarse × fine split at `2^{-K}`, the spatial cell blocks with
independent Gaussian block coordinates, the regularized realization (`cellRcR`), the coarse-field
clauses, measurability, `L²` and integrable sections. Remaining hypothesis: `S09CellBlockDataAE`
(exterior-product and penalty-coefficient clauses, and the per-ε surgery clause with the increment
required only on a full-measure set of configurations) for the cell blocks; the block count is
proved (`cellIdx_card_le`). -/
theorem network_bernstein_actual_cellAE [NeZero d] (Kn : NoiseKernel d) (Mb : ℕ)
    {CW cI ξ α : ℝ} (hCW : 0 ≤ CW) (hcI : 0 < cI)
    (R : ℕ → ℝ) (hR : ∀ n, 1 ≤ R n) (Cs : ℕ → Scale)
    (InFamily : ℕ → NetworkGeometry d → Prop)
    (hfam : ∀ m T, InFamily m T →
      (∀ i, ∀ x ∈ T.target i, ‖x - T.center i‖ ≤ CW * (2 : ℝ) ^ (-(m : ℝ))) ∧
      (∀ i, cI * (2 : ℝ) ^ (-(m : ℝ)) ≤ T.right i - T.left i))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (H : ℕ → Ω → C(Space d, ℝ))
    (hsharp : ∀ k : ℕ, IsSharpVersion P W Kn (k : ℝ≥0) (fun x ω => H k ω x))
    (x₀ : ℕ → NetworkGeometry d → Space d) {Sbox Rosc : ℝ} (hSbox : 0 ≤ Sbox) (hRosc : 0 ≤ Rosc)
    (pt : (K : ℕ) → CellIdx d K Mb → Space d)
    {C aT k N gc Eexp Θ carm Dδ Bx Cent Aco : ℝ} {qo : ℕ} (C₀ L₀ : ℕ) (hC : 0 < C)
    (haT : 0 < aT) (hξ : 0 < ξ) (hqo : 1 ≤ qo) (hN : 0 ≤ N) (hk : 0 ≤ k)
    (hqrate : gc / (qo : ℝ) ≤ gaussianTruncationRate aT ξ / 4)
    (hcarm : 0 < carm) (hΘ : 0 ≤ Θ) (hDδ : 0 < Dδ) (hBx : 0 < Bx) (hAco : 1 ≤ Aco)
    (hEexp : 0 ≤ Eexp) (hCent : 0 < Cent) (hNbox : (1 + (2 * Mb + 3 : ℝ) ^ d) ≤ N)
    (hgc : (d : ℝ) * Real.log 2 ≤ gc)
    (hdata : ∀ n m T (lam : NetworkPenaltyParameter) (K L : ℕ), InFamily m T →
      m ≤ n → m + C₀ ≤ K → K ≤ n → L₀ ≤ L →
      S09CellBlockDataAE (fun _ : CellIdx d K Mb => stdP)
        (fun p => s06_logRatioF T ξ α m n (Cs n) lam
          (cellRcR Kn Mb n K (p.1, blockMerge (cellEnum d K Mb) p.2)))
        (coarseBufferOsc (cellCoarseField Kn K Mb) (x₀ m T) Sbox Rosc K)
        (fun S => cellCoarseField Kn K Mb (pt K S))
        (R n) (1 + Real.log (R n)) lam.val m K L (Cs n).val C aT ξ k N gc Eexp Θ carm
        Dδ Bx Cent Aco qo) :
    ∃ C c κ₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ₀ ∧
      ∀ (n m : ℕ) (T : NetworkGeometry d) (lam : NetworkPenaltyParameter),
        InFamily m T → m ≤ n → (m : ℝ) ≤ κ₀ * (1 + Real.log (R n)) →
        ∀ t : ℝ, 0 ≤ t →
          P {ω | t < |Real.log (s06_fieldF T ξ α (fun k => H k ω) (H n ω) m n (Cs n) lam) -
              ∫ ω', Real.log (s06_fieldF T ξ α (fun k => H k ω') (H n ω') m n (Cs n) lam) ∂P|} ≤
            ENNReal.ofReal (C * Real.exp
              (-c * t ^ 2 / (1 + Real.log (R n) + lam.val ^ 2 + t))) := by
  refine network_bernstein_actual_cellR (C := C) (Cent := Cent) Kn Mb hCW hcI R hR Cs InFamily
    hfam hW H hsharp x₀ hSbox hRosc pt C₀ L₀ hC haT hξ hqo hN hk hqrate hcarm hΘ hDδ hBx.le hAco
    hEexp ?_
  intro n m T lam K L hT hmn hK hKn hL
  have hcard : (Fintype.card (CellIdx d K Mb) : ℝ) ≤ N * Real.exp (gc * K) := by
    refine (cellIdx_card_le d K Mb).trans ?_
    exact mul_le_mul hNbox (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hgc (Nat.cast_nonneg K)))
      (Real.exp_pos _).le hN
  exact blockData_of_AE (cell_YsR_measurable Kn Mb n K T ξ α m (Cs n) lam)
    (cell_YsR_sections Kn Mb n K T ξ α m (Cs n) lam) hcard hBx hCent hDδ (Cs n).2
    (lt_of_lt_of_le one_pos lam.property) (le_trans zero_le_one (hR n))
    (hdata n m T lam K L hT hmn hK hKn hL)

end PositiveQMetric

#print axioms PositiveQMetric.blockData_of_AE
#print axioms PositiveQMetric.cellIdx_card_le
#print axioms PositiveQMetric.network_bernstein_actual_cellAE
