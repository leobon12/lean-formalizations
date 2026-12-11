import PositiveQMetric.Bridges.F0.CoordinateRealizationExtension
import PositiveQMetric.Bridges.F0.CoordinateRealizationSeries
import PositiveQMetric.S06.Inputs
import PositiveQMetric.Lit.LSIWhiteNoiseLaw
import GaussianLQG.Probability.GaussianLp.CoordDeriv
import HigherDimLFPP.Upper.RecordLaw

/-!
# The shift-covariant white-noise coordinate realization of the fields (packet COORD-1)

Proves `S02CoordinateRealizationInput` (`PositiveQMetric/S06/Inputs.lean`, producing step SV-02.1,
used by Lemma 6.1 through Lemma 2.4, paper text lines 1374–1378) for every family of continuous
fields that are, pointwise almost surely, white-noise integrals of continuous kernels
(`s02CoordinateRealizationInput_of_ae_eq`), in particular for the actual sharp fields `Xₙ = Hₙ`
(`s02CoordinateRealizationInput_sharp`).

Construction, for any orthonormal sequence `v` in which every vector expands
(`HasCoordExpansion v`; the statement uses `v = coordBasis d`) and a fixed countable dense set `D`
of points (`coordDense d`):

* for a kernel vector `g`, `coordLim v g y` is the limit (a limsup, which is the limit on the good
  set) of the coordinate partial sums `∑_{i<N_m} yᵢ⟪g,vᵢ⟫` along the deterministic subsequence
  `N = coordSubseq v g`;
* the field of a continuous kernel `G` is `coordField v G y = coordExtend (t ↦ coordLim v (G t) y)`,
  the continuous extension from `D` (`0` when none exists); it is measurable in `y`.

Almost surely (in `ω`) the coordinate limits are `W(G t)(ω) = F(ω)(t)` for all `t ∈ D`
(`ae_tendsto_coordSubseq`), so `coordField v G (W(vᵢ)(ω))ᵢ = F(ω)` by continuity. Changing finitely
many coordinates by `δ` changes every long enough partial sum by `⟪G t, ∑ δᵢvᵢ⟫`, so on the good set
the field moves exactly by the continuous function `z ↦ ⟪G z, ∑ δᵢvᵢ⟫` (`coordGood_add`,
`coordGood_joinN`). The good set has full `stdP`-measure (the coordinates `(W(vᵢ))ᵢ` have law
`stdP`), so for `stdP`-a.e. tail `y` some `(x₀, y)` is good
(`GaussianLQG.GaussLp.ae_exists_joinN_mem`), hence `(x, y)` is good for every `x`. This replaces the
almost-sure uniform convergence of the series (an Itô–Nisio theorem) by convergence on a countable
dense set plus continuous extension.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped RealInnerProductSpace ENNReal NNReal

namespace PositiveQMetric.Bridges

open GaussianLQG GaussianLQG.GaussLp

variable {d : ℕ}

/-! ### Fields from coordinates -/

/-- The coordinate-series value of `g` at the coordinates `y`: the limsup (the limit on the good
set) of the partial sums along `coordSubseq v g`. -/
def coordLim (v : ℕ → WhiteNoiseIndex d) (g : WhiteNoiseIndex d) (y : Coord) : ℝ :=
  limsup (fun m => coordPartial (coordCoeff v g) (coordSubseq v g m) y) atTop

theorem measurable_coordLim (v : ℕ → WhiteNoiseIndex d) (g : WhiteNoiseIndex d) :
    Measurable (coordLim v g) :=
  Measurable.limsup fun _ => measurable_coordPartial _ _

/-- The field of a continuous kernel `G`, read from the white-noise coordinates. -/
def coordField (v : ℕ → WhiteNoiseIndex d) (G : C(Space d, WhiteNoiseIndex d)) (y : Coord) :
    C(Space d, ℝ) :=
  coordExtend (fun t : CoordPt d => coordLim v (G t) y)

theorem measurable_coordField (v : ℕ → WhiteNoiseIndex d) (G : C(Space d, WhiteNoiseIndex d)) :
    Measurable (coordField v G) :=
  measurable_coordExtend.comp (measurable_pi_iff.2 fun t => measurable_coordLim v (G t))

/-- The continuous function `z ↦ ⟪G z, u⟫`. -/
def kernelPairing (G : C(Space d, WhiteNoiseIndex d)) (u : WhiteNoiseIndex d) : C(Space d, ℝ) :=
  ⟨fun z => ⟪G z, u⟫, G.continuous.inner continuous_const⟩

@[simp] theorem kernelPairing_apply (G : C(Space d, WhiteNoiseIndex d)) (u : WhiteNoiseIndex d)
    (z : Space d) : kernelPairing G u z = ⟪G z, u⟫ := rfl

/-- Good coordinates for a kernel: the partial sums converge at every point of the dense set and
the limit is locally uniformly continuous there. -/
def CoordGood (v : ℕ → WhiteNoiseIndex d) (G : C(Space d, WhiteNoiseIndex d)) (y : Coord) : Prop :=
  (∀ t : CoordPt d, ∃ L, Tendsto
    (fun m => coordPartial (coordCoeff v (G t)) (coordSubseq v (G t) m) y) atTop (𝓝 L)) ∧
    LocUnifCont (fun t : CoordPt d => coordLim v (G t) y)

theorem measurableSet_coordGood (v : ℕ → WhiteNoiseIndex d) (G : C(Space d, WhiteNoiseIndex d)) :
    MeasurableSet {y | CoordGood v G y} := by
  have h1 : MeasurableSet {y : Coord | ∀ t : CoordPt d, ∃ L, Tendsto
      (fun m => coordPartial (coordCoeff v (G t)) (coordSubseq v (G t) m) y) atTop (𝓝 L)} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun t =>
      measurableSet_exists_tendsto fun m => measurable_coordPartial _ _
  have hm : Measurable (fun y : Coord => fun t : CoordPt d => coordLim v (G t) y) :=
    measurable_pi_iff.2 fun t => measurable_coordLim v (G t)
  have h2 : MeasurableSet {y : Coord | LocUnifCont (fun t : CoordPt d => coordLim v (G t) y)} :=
    hm measurableSet_locUnifCont
  exact h1.inter h2

/-! ### Finite coordinate changes -/

/-- Adding a coordinate vector supported in `[0, J)` changes a partial sum of length `M ≥ J` by
`∑_{i<J} δᵢ aᵢ`. -/
theorem coordPartial_add (a : ℕ → ℝ) {J M : ℕ} (hJM : J ≤ M) (y δ : Coord)
    (hδ : ∀ i, J ≤ i → δ i = 0) :
    coordPartial a M (y + δ) = coordPartial a M y + ∑ i ∈ Finset.range J, δ i * a i := by
  simp only [coordPartial, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  refine (Finset.sum_subset (Finset.range_mono hJM) fun i _ hi => ?_).symm
  rw [Finset.mem_range, not_lt] at hi
  rw [hδ i hi, zero_mul]

theorem sum_mul_coordCoeff (v : ℕ → WhiteNoiseIndex d) (g : WhiteNoiseIndex d) (J : ℕ)
    (δ : Coord) :
    ∑ i ∈ Finset.range J, δ i * coordCoeff v g i = ⟪g, ∑ i ∈ Finset.range J, δ i • v i⟫ := by
  rw [inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right, coordCoeff, mul_comm]

/-- **Covariance on the good set, finite-support form.** If `y` is good and `δ` vanishes from `J`
on, then `y + δ` is good and the field moves by the kernel pairing with `∑_{i<J} δᵢvᵢ`. -/
theorem coordGood_add {v : ℕ → WhiteNoiseIndex d} {G : C(Space d, WhiteNoiseIndex d)} {y : Coord}
    (hy : CoordGood v G y) {J : ℕ} (δ : Coord) (hδ : ∀ i, J ≤ i → δ i = 0) :
    CoordGood v G (y + δ) ∧ coordField v G (y + δ) =
      coordField v G y + kernelPairing G (∑ i ∈ Finset.range J, δ i • v i) := by
  set u := ∑ i ∈ Finset.range J, δ i • v i with hu
  have hpt : ∀ t : CoordPt d, (∃ L, Tendsto (fun m => coordPartial (coordCoeff v (G t))
      (coordSubseq v (G t) m) (y + δ)) atTop (𝓝 L)) ∧
      coordLim v (G t) (y + δ) = coordLim v (G t) y + kernelPairing G u t := by
    intro t
    obtain ⟨L, hL⟩ := hy.1 t
    have h : Tendsto (fun m => coordPartial (coordCoeff v (G t)) (coordSubseq v (G t) m) (y + δ))
        atTop (𝓝 (L + ⟪G t, u⟫)) := by
      refine (hL.add_const _).congr' ?_
      filter_upwards [eventually_ge_atTop J] with m hm
      rw [coordPartial_add (coordCoeff v (G t)) (hm.trans (le_coordSubseq v (G t) m)) y δ hδ,
        sum_mul_coordCoeff]
    refine ⟨⟨_, h⟩, ?_⟩
    rw [coordLim, coordLim, h.limsup_eq, hL.limsup_eq, kernelPairing_apply]
  have hfun : (fun t : CoordPt d => coordLim v (G t) (y + δ)) =
      fun t : CoordPt d => coordLim v (G t) y + kernelPairing G u t :=
    funext fun t => (hpt t).2
  refine ⟨⟨fun t => (hpt t).1, ?_⟩, ?_⟩
  · rw [hfun]
    exact locUnifCont_add_restrict hy.2 _
  · rw [coordField, hfun, coordExtend_add_restrict hy.2]
    rfl

/-- `joinN j x y` differs from `joinN j x₀ y` by a coordinate vector supported in `[0, j)`. -/
theorem joinN_eq_add (j : ℕ) (x x₀ : Fin j → ℝ) (y : Coord) :
    joinN j x y = joinN j x₀ y +
      fun i => if h : i < j then x ⟨i, h⟩ - x₀ ⟨i, h⟩ else 0 := by
  funext i
  by_cases h : i < j
  · rw [Pi.add_apply, joinN_apply_of_lt j x y h, joinN_apply_of_lt j x₀ y h]
    simp only [h, ↓reduceDIte]
    ring
  · rw [Pi.add_apply, joinN_apply_of_le j x y (not_lt.1 h), joinN_apply_of_le j x₀ y (not_lt.1 h)]
    simp only [h, ↓reduceDIte, add_zero]

theorem sum_joinN_shift (v : ℕ → WhiteNoiseIndex d) (j : ℕ) (x : Fin j → ℝ) :
    ∑ i ∈ Finset.range j, (if h : i < j then x ⟨i, h⟩ else 0) • v i =
      s06_coordShift v j x := by
  rw [s06_coordShift, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [i.isLt, ↓reduceDIte]

/-- **Covariance on the good set, `joinN` form.** If `(x₀, y)` is good, then `(x, y)` is good for
every `x`, and the field moves by the kernel pairing with `∑ (xᵢ - x₀ᵢ) vᵢ`. -/
theorem coordGood_joinN {v : ℕ → WhiteNoiseIndex d} {G : C(Space d, WhiteNoiseIndex d)} {j : ℕ}
    {x₀ : Fin j → ℝ} {y : Coord} (hy : CoordGood v G (joinN j x₀ y)) (x : Fin j → ℝ) :
    CoordGood v G (joinN j x y) ∧ coordField v G (joinN j x y) =
      coordField v G (joinN j x₀ y) + kernelPairing G (s06_coordShift v j (x - x₀)) := by
  have h := coordGood_add hy (J := j) (fun i => if h : i < j then x ⟨i, h⟩ - x₀ ⟨i, h⟩ else 0)
    (fun i hi => by simp only [not_lt.2 hi, ↓reduceDIte])
  rw [← joinN_eq_add] at h
  have hs : ∑ i ∈ Finset.range j,
      (if h : i < j then x ⟨i, h⟩ - x₀ ⟨i, h⟩ else 0) • v i = s06_coordShift v j (x - x₀) :=
    sum_joinN_shift v j (x - x₀)
  rw [hs] at h
  exact h

/-! ### The realization -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}

/-- Almost surely the white-noise coordinates are good and reproduce the field. -/
theorem ae_coordField_eq (hW : IsWhiteNoise P W) {v : ℕ → WhiteNoiseIndex d}
    (hvs : HasCoordExpansion v) (G : C(Space d, WhiteNoiseIndex d))
    (F : Ω → C(Space d, ℝ)) (hF : ∀ z, (fun ω => F ω z) =ᵐ[P] W (G z)) :
    ∀ᵐ ω ∂P, CoordGood v G (fun i => W (v i) ω) ∧ coordField v G (fun i => W (v i) ω) = F ω := by
  have h1 : ∀ᵐ ω ∂P, ∀ t : CoordPt d, Tendsto (fun m => coordPartial (coordCoeff v (G t))
      (coordSubseq v (G t) m) (fun i => W (v i) ω)) atTop (𝓝 (W (G t) ω)) :=
    ae_all_iff.2 fun t => ae_tendsto_coordSubseq hW hvs (G t)
  have h2 : ∀ᵐ ω ∂P, ∀ t : CoordPt d, F ω t = W (G t) ω := ae_all_iff.2 fun t => hF t
  filter_upwards [h1, h2] with ω h1 h2
  have hlim : (fun t : CoordPt d => coordLim v (G t) (fun i => W (v i) ω)) =
      fun t : CoordPt d => F ω t := by
    funext t
    rw [coordLim, (h1 t).limsup_eq, h2 t]
  refine ⟨⟨fun t => ⟨_, h1 t⟩, ?_⟩, ?_⟩
  · rw [hlim]
    exact locUnifCont_restrict (F ω)
  · rw [coordField, hlim, coordExtend_restrict]

/-- For a countable family of kernels, the coordinates that are good for every kernel have full
`stdP`-measure (the white-noise coordinates of an orthonormal sequence have law `stdP`). -/
theorem stdP_compl_coordGood_eq_zero (hW : IsWhiteNoise P W) {v : ℕ → WhiteNoiseIndex d}
    (hv : Orthonormal ℝ v) (hvs : HasCoordExpansion v) {ι : Type*} [Countable ι]
    (G : ι → C(Space d, WhiteNoiseIndex d)) (F : ι → Ω → C(Space d, ℝ))
    (hF : ∀ c z, (fun ω => F c ω z) =ᵐ[P] W (G c z)) :
    MeasurableSet {y : Coord | ∀ c, CoordGood v (G c) y} ∧
      stdP {y : Coord | ∀ c, CoordGood v (G c) y}ᶜ = 0 := by
  have h𝒢 : MeasurableSet {y : Coord | ∀ c, CoordGood v (G c) y} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun c => measurableSet_coordGood v (G c)
  have hgoodP : ∀ᵐ ω ∂P, ∀ c, CoordGood v (G c) (fun i => W (v i) ω) :=
    ae_all_iff.2 fun c => (ae_coordField_eq hW hvs (G c) (F c) (hF c)).mono fun _ h => h.1
  have hlaw := PositiveQMetric.Lit.whiteNoise_orthonormal_hasLaw hW hv
  have hae : ∀ᵐ y ∂stdP, y ∈ {y : Coord | ∀ c, CoordGood v (G c) y} := by
    rw [← hlaw.map_eq]
    exact (ae_map_iff hlaw.aemeasurable h𝒢).2 hgoodP
  exact ⟨h𝒢, ae_iff.1 hae⟩

/-- **The covariant coordinate realization of a countable family of fields.** For continuous
kernels `G c` and continuous fields `F c` with `F c (z) = W(G c z)` almost surely for each `z`, and
an orthonormal sequence `v` in which every vector expands, the fields `coordField v (G c)` of the
coordinates are a measurable realization: almost surely they are `F c` at the white-noise
coordinates `(W(vᵢ))ᵢ`, and for every `j`, for `stdP`-a.e. tail `y` and every `x ∈ ℝʲ`, changing the
first `j` coordinates by `x` adds `z ↦ ⟪G c z, ∑ xᵢvᵢ⟫`. -/
theorem exists_coordinateRealization (hW : IsWhiteNoise P W) {v : ℕ → WhiteNoiseIndex d}
    (hv : Orthonormal ℝ v) (hvs : HasCoordExpansion v) {ι : Type*} [Countable ι]
    (G : ι → C(Space d, WhiteNoiseIndex d)) (F : ι → Ω → C(Space d, ℝ))
    (hF : ∀ c z, (fun ω => F c ω z) =ᵐ[P] W (G c z)) :
    Measurable (fun y c => coordField v (G c) y) ∧
      (∀ᵐ ω ∂P, ∀ c, coordField v (G c) (fun i => W (v i) ω) = F c ω) ∧
      ∀ j : ℕ, ∀ᵐ y ∂stdP, ∀ x : Fin j → ℝ, ∀ c, coordField v (G c) (joinN j x y) =
        coordField v (G c) (joinN j 0 y) + kernelPairing (G c) (s06_coordShift v j x) := by
  refine ⟨measurable_pi_iff.2 fun c => measurable_coordField v (G c),
    ae_all_iff.2 fun c => (ae_coordField_eq hW hvs (G c) (F c) (hF c)).mono fun _ h => h.2,
    fun j => ?_⟩
  obtain ⟨h𝒢, h𝒢c⟩ := stdP_compl_coordGood_eq_zero hW hv hvs G F hF
  filter_upwards [ae_exists_joinN_mem h𝒢 h𝒢c j] with y hy x c
  obtain ⟨x₀, hx₀⟩ := hy
  have h0 := (coordGood_joinN (hx₀ c) 0).1
  have hx := (coordGood_joinN h0 x).2
  rw [hx, sub_zero]

/-! ### `S02CoordinateRealizationInput` -/

/-- The sharp band kernel `x ↦ bandVector K (2^{-k}, 1) x` (the white-noise integrand of `H_k`),
as a continuous map. -/
def sharpKernelMap (K : NoiseKernel d) (k : ℕ) : C(Space d, WhiteNoiseIndex d) :=
  ⟨fun x => bandVector K (dyadicScale (k : ℝ≥0)) ⟨1, zero_lt_one⟩ x, by
    simpa only [bandVector_eq_bandVec] using
      HigherDimLFPP.Upper.continuous_bandVec K.2 (dyadicScale (k : ℝ≥0)).2 1⟩

theorem sharpKernelMap_apply (K : NoiseKernel d) (k : ℕ) (x : Space d) :
    sharpKernelMap K k x = bandVector K (dyadicScale (k : ℝ≥0)) ⟨1, zero_lt_one⟩ x := rfl

theorem norm_sharpKernelMap_sq (K : NoiseKernel d) (k : ℕ) (x : Space d) :
    ‖sharpKernelMap K k x‖ ^ 2 = k * Real.log 2 := by
  rw [sharpKernelMap_apply, bandVector_eq_bandVec,
    HigherDimLFPP.norm_bandVec_sq K.2 (dyadicScale (k : ℝ≥0)).2 (dyadicScale_le_one (k : ℝ≥0)),
    log_inv_dyadicScale, NNReal.coe_natCast]

/-- The variance clause of `S02CoordinateRealizationInput` for the sharp kernels (`V = 1`). -/
theorem sharpKernelMap_variance_bound (K : NoiseKernel d) :
    ∃ V : ℝ, 0 < V ∧ ∀ (n : ℕ) (x : Space d), ‖sharpKernelMap K n x‖ ^ 2 ≤ V * ((n : ℝ) + 1) := by
  refine ⟨1, one_pos, fun n x => ?_⟩
  rw [norm_sharpKernelMap_sq, one_mul]
  have hl : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]

/-- The realization of the band fields and one terminal field in the coordinates of any complete
orthonormal sequence `v` (the form of `S02CoordinateRealizationInput` for a given `v`). -/
theorem exists_s02Realization (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {v : ℕ → WhiteNoiseIndex d} (hv : Orthonormal ℝ v) (hvs : HasCoordExpansion v)
    (q : C(Space d, WhiteNoiseIndex d)) (H : ℕ → Ω → C(Space d, ℝ)) (X : Ω → C(Space d, ℝ))
    (hH : ∀ k z, (fun ω => H k ω z) =ᵐ[P] W (sharpKernelMap K k z))
    (hX : ∀ z, (fun ω => X ω z) =ᵐ[P] W (q z)) :
    ∃ R : Coord → (ℕ → C(Space d, ℝ)) × C(Space d, ℝ), Measurable R ∧
      S06CoordinateCovariant K q v R ∧
      ∀ᵐ ω ∂P, ((fun k => H k ω), X ω) = R (fun i => W (v i) ω) := by
  let G : Option ℕ → C(Space d, WhiteNoiseIndex d) := fun o => o.elim q (sharpKernelMap K)
  let F : Option ℕ → Ω → C(Space d, ℝ) := fun o => o.elim X H
  have hF : ∀ c z, (fun ω => F c ω z) =ᵐ[P] W (G c z) := by
    rintro (_ | k) z
    · exact hX z
    · exact hH k z
  obtain ⟨-, hae, hcov⟩ := exists_coordinateRealization hW hv hvs G F hF
  refine ⟨fun y => (fun k => coordField v (G (some k)) y, coordField v (G none) y),
    (measurable_pi_iff.2 fun k => measurable_coordField _ _).prodMk (measurable_coordField _ _),
    fun j => ?_, ?_⟩
  · filter_upwards [hcov j] with y hy x
    refine Prod.ext ?_ ?_
    · funext k
      dsimp only
      rw [hy x (some k)]
      ext z
      rfl
    · dsimp only
      rw [hy x none]
      ext z
      rfl
  · filter_upwards [hae] with ω hω
    exact Prod.ext (funext fun k => (hω (some k)).symm) (hω none).symm

/-- **`S02CoordinateRealizationInput` for fields given by continuous kernels.** If every band
field `H_k(z)` is almost surely `W(bandVector K (2^{-k},1) z)` and every terminal field `X_n(z)` is
almost surely `W(q_n z)` with continuous kernels `q_n` obeying the variance bound, the fields have a
measurable, Cameron–Martin covariant realization in the white-noise coordinates of the complete
orthonormal sequence `coordBasis d`. -/
theorem s02CoordinateRealizationInput_of_ae_eq (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (q : ℕ → C(Space d, WhiteNoiseIndex d))
    (hq : ∃ V : ℝ, 0 < V ∧ ∀ (n : ℕ) (x : Space d), ‖q n x‖ ^ 2 ≤ V * ((n : ℝ) + 1))
    (H X : ℕ → Ω → C(Space d, ℝ))
    (hH : ∀ k z, (fun ω => H k ω z) =ᵐ[P] W (sharpKernelMap K k z))
    (hX : ∀ n z, (fun ω => X n ω z) =ᵐ[P] W (q n z)) :
    S02CoordinateRealizationInput P W K q H X :=
  ⟨hq, coordBasis d, orthonormal_coordBasis, fun n =>
    exists_s02Realization hW K orthonormal_coordBasis hasCoordExpansion_coordBasis (q n) H (X n)
      hH (hX n)⟩

/-- **`S02CoordinateRealizationInput` for the actual sharp fields** (`Xₙ = Hₙ`, `qₙ` the sharp
band kernel): no input. -/
theorem s02CoordinateRealizationInput_sharp (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (H : ℕ → Ω → C(Space d, ℝ))
    (hsharp : ∀ k : ℕ, IsSharpVersion P W K (k : ℝ≥0) (fun x ω => H k ω x)) :
    S02CoordinateRealizationInput P W K (sharpKernelMap K) H H := by
  have hH : ∀ k z, (fun ω => H k ω z) =ᵐ[P] W (sharpKernelMap K k z) := by
    intro k z
    rw [sharpKernelMap_apply, bandVector_eq_bandVec]
    exact (hsharp k).ae_eq z
  exact s02CoordinateRealizationInput_of_ae_eq hW K (sharpKernelMap K)
    (sharpKernelMap_variance_bound K) H H hH hH

end PositiveQMetric.Bridges
