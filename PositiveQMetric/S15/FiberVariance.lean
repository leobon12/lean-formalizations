import LQGMetric.Papers.DDDF.T20BBlocks
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.CondDistrib
import PositiveQMetric.S15.CellAssembly
import PositiveQMetric.S15.Variance
import PositiveQMetric.S15.RationalComparison

/-!
# Vanishing conditional variance on one fiber (SV-15.5)

Proposition 13.10, paper pp. 61–62, text lines 3299–3324. On one conditional
probability fiber `ν` (the regular conditional law of the metric code given
the full white noise), fix the cell meshes `δ n → 0` and deterministic
translations `θ n` (chosen by `ae_shift_ae_occupation_grid_null`). The inputs
are the outputs of the preceding steps on this fiber: product law of the cell
arrays (SV-15.3), the measurable geodesic selection (SV-15.2), zero grid
occupation (SV-15.4), comparison under every coupling (SV-15.1), and a finite
fiber bound `B` (SV-15.1; no unconditional second moment). The proof builds
the Efron–Stein copy structure on `ν ⊗ ν`, realizes the resampled metric of
SV-15.4 by the regular conditional law of the metric given its cell array
(`exists_resampling_coupling`), applies the one-cell resampling bound and the
countable one-sided Efron–Stein inequality (Lemma 2.4, (2.12)), and concludes
by the vanishing small-ball envelope of the atomless occupation measure.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace PositiveQMetric.S15

/-- Countable version of the two-copy independence on a product space. -/
theorem iIndepFun_sumElim_prod_countable {Ω ι β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {R : ι → Ω → β} (hR : ∀ i, Measurable (R i)) (h : iIndepFun R μ) :
    iIndepFun (fun k : ι ⊕ ι => Sum.elim (fun i (z : Ω × Ω) => R i z.1)
      (fun i (z : Ω × Ω) => R i z.2) k) (μ.prod μ) := by
  classical
  rw [iIndepFun_iff_finset]
  intro s
  let A : Finset ι := s.image (Sum.elim id id)
  have hA : iIndepFun (fun i : A => R i) μ := h.precomp Subtype.val_injective
  have hAA := LQGMetric.DDDF.T20B.iIndepFun_sumElim_prod (fun i : A => hR i) hA
  let g : s → A ⊕ A := fun k => match k with
    | ⟨Sum.inl i, hk⟩ => Sum.inl ⟨i, Finset.mem_image.mpr ⟨Sum.inl i, hk, rfl⟩⟩
    | ⟨Sum.inr i, hk⟩ => Sum.inr ⟨i, Finset.mem_image.mpr ⟨Sum.inr i, hk, rfl⟩⟩
  have hg : Function.Injective g := by
    rintro ⟨k1 | k1, h1⟩ ⟨k2 | k2, h2⟩ he <;> simp [g] at he <;> simp [he]
  have hc := hAA.precomp hg
  convert hc using 1
  funext k
  rcases k with ⟨k | k, hk⟩ <;> rfl

/-- Two independent families with the same marginal laws have the same joint
law (countable index). -/
theorem map_eq_of_iIndepFun_of_marginals {Ω Ω' ι β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace β] [Countable ι]
    {μ : Measure Ω} {μ' : Measure Ω'}
    {R : ι → Ω → β} {R' : ι → Ω' → β} (hR : ∀ i, Measurable (R i))
    (hR' : ∀ i, Measurable (R' i)) (h : iIndepFun R μ) (h' : iIndepFun R' μ')
    (hmarg : ∀ i, μ.map (R i) = μ'.map (R' i)) :
    μ.map (fun ω i => R i ω) = μ'.map (fun ω i => R' i ω) := by
  rw [h.map_fun_eq_infinitePi_map hR, h'.map_fun_eq_infinitePi_map hR']
  simp_rw [hmarg]

/-- Map of a component of a product of a probability measure with itself. -/
theorem map_prod_fst_comp {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {R : Ω → β} (hR : Measurable R) :
    (μ.prod μ).map (fun z => R z.1) = μ.map R := by
  rw [show (fun z : Ω × Ω => R z.1) = R ∘ Prod.fst from rfl,
    ← Measure.map_map hR measurable_fst]
  change ((μ.prod μ).fst).map R = _
  rw [Measure.fst_prod]

theorem map_prod_snd_comp {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {R : Ω → β} (hR : Measurable R) :
    (μ.prod μ).map (fun z => R z.2) = μ.map R := by
  rw [show (fun z : Ω × Ω => R z.2) = R ∘ Prod.snd from rfl,
    ← Measure.map_map hR measurable_snd]
  change ((μ.prod μ).snd).map R = _
  rw [Measure.snd_prod]

/-- Replacing one coordinate of an independent countable family by the same
coordinate of an independent copy does not change the joint law. -/
theorem map_update_eq_of_iIndepFun {Ω ι β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [Countable ι] [DecidableEq ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {R : ι → Ω → β} (hR : ∀ i, Measurable (R i)) (h : iIndepFun R μ) (k : ι) :
    (μ.prod μ).map (fun z => Function.update (fun j => R j z.1) k (R k z.2)) =
      μ.map (fun ω j => R j ω) := by
  let F : ι ⊕ ι → Ω × Ω → β := fun x => Sum.elim (fun i (z : Ω × Ω) => R i z.1)
    (fun i (z : Ω × Ω) => R i z.2) x
  have hF := iIndepFun_sumElim_prod_countable hR h
  let sw : ι → ι ⊕ ι := fun j => if j = k then Sum.inr k else Sum.inl j
  have hsw : Function.Injective sw := by
    intro a b hab
    by_cases ha : a = k <;> by_cases hb : b = k <;> simp [sw, ha, hb] at hab ⊢ <;>
      first | exact hab | (subst ha; subst hb; rfl)
  have hG := hF.precomp hsw
  have hfun : (fun z : Ω × Ω => Function.update (fun j => R j z.1) k (R k z.2)) =
      (fun z j => F (sw j) z) := by
    funext z j
    by_cases hj : j = k
    · subst hj; simp [sw, F]
    · simp [sw, F, hj]
  have hGm : ∀ j, Measurable (fun z : Ω × Ω => F (sw j) z) := by
    intro j
    by_cases hj : j = k
    · simp only [sw, hj, ite_true, F, Sum.elim_inr]
      exact (hR k).comp measurable_snd
    · simp only [sw, hj, ite_false, F, Sum.elim_inl]
      exact (hR j).comp measurable_fst
  rw [hfun]
  apply map_eq_of_iIndepFun_of_marginals hGm hR hG h
  intro j
  by_cases hj : j = k
  · subst hj
    simp only [sw, ite_true, F, Sum.elim_inr]
    exact map_prod_snd_comp μ (hR j)
  · simp only [sw, hj, ite_false, F, Sum.elim_inl]
    exact map_prod_fst_comp μ (hR j)

/-- The resampling coupling of SV-15.4: on a probability fiber `ν` of a
standard Borel state space, if the array `upd` built from two independent
samples has the law of the array `Y`, then a third state with exactly that
array can be adjoined so that it again has law `ν`. -/
theorem exists_resampling_coupling {M A : Type*} [MeasurableSpace M]
    [StandardBorelSpace M] [Nonempty M] [MeasurableSpace A] [MeasurableEq A]
    (ν : Measure M) [IsProbabilityMeasure ν] (Y : M → A) (hY : Measurable Y)
    (upd : M × M → A) (hupd : Measurable upd)
    (hlaw : (ν.prod ν).map upd = ν.map Y) :
    ∃ ρ : Measure ((M × M) × M), IsProbabilityMeasure ρ ∧
      ρ.map Prod.fst = ν.prod ν ∧ ρ.map Prod.snd = ν ∧
      ∀ᵐ x ∂ρ, Y x.2 = upd x.1 := by
  let κ : Kernel A M := condDistrib id Y ν
  let κ' : Kernel (M × M) M := κ.comap upd hupd
  refine ⟨(ν.prod ν) ⊗ₘ κ', inferInstance, Measure.fst_compProd _ _, ?_, ?_⟩
  · change ((ν.prod ν) ⊗ₘ κ').snd = ν
    rw [Measure.snd_compProd]
    have h1 : κ' ∘ₘ (ν.prod ν) = κ ∘ₘ ((ν.prod ν).map upd) := by
      ext s hs
      rw [Measure.bind_apply hs κ'.aemeasurable, Measure.bind_apply hs κ.aemeasurable,
        lintegral_map (κ.measurable_coe hs) hupd]
      rfl
    rw [h1, hlaw, ← Measure.snd_compProd,
      compProd_map_condDistrib hY.aemeasurable aemeasurable_id]
    change (ν.map (fun a => (Y a, id a))).map Prod.snd = ν
    rw [Measure.map_map measurable_snd (hY.prodMk measurable_id)]
    exact Measure.map_id
  · have hjoint : ∀ᵐ x ∂(ν.map Y ⊗ₘ κ), Y x.2 = x.1 := by
      rw [compProd_map_condDistrib hY.aemeasurable aemeasurable_id]
      exact (ae_map_iff (hY.prodMk measurable_id).aemeasurable
        (measurableSet_eq_fun (hY.comp measurable_snd) measurable_fst)).mpr
        (Filter.Eventually.of_forall fun _ => rfl)
    have h2 := Measure.ae_ae_of_ae_compProd hjoint
    rw [← hlaw] at h2
    have h3 := ae_of_ae_map hupd.aemeasurable h2
    apply Measure.ae_compProd_of_ae_ae
      (measurableSet_eq_fun (hY.comp measurable_snd) (hupd.comp measurable_fst))
    filter_upwards [h3] with ω hω
    exact hω

end PositiveQMetric.S15

namespace PositiveQMetric.S15

/-- Each translated cell of mesh `δ` lies in a ball of radius
`(√d + 1) δ` around some rational point. -/
theorem determCube_subset_rational_ball {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (θ : Fin d → ℝ) (i : Fin d → ℤ) :
    ∃ z : Fin d → ℚ, HigherDimLQGMetric.determCube δ θ i ⊆
      Metric.ball (HigherDimLFPP.ratPt z) ((Real.sqrt d + 1) * δ) := by
  rcases (HigherDimLQGMetric.determCube δ θ i).eq_empty_or_nonempty with he | ⟨x0, hx0⟩
  · exact ⟨0, by rw [he]; exact empty_subset _⟩
  obtain ⟨z, hz⟩ := HigherDimLFPP.denseRange_ratPt.exists_dist_lt x0 hδ
  refine ⟨z, fun x hx => ?_⟩
  have hcoord : ∀ j, dist (x j) (x0 j) ≤ δ := by
    intro j
    have h1 := hx j
    have h2 := hx0 j
    rw [Real.dist_eq, abs_le]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hx0x : dist x x0 ≤ Real.sqrt d * δ := by
    rw [PiLp.dist_eq_of_L2]
    have hsum : ∑ j, dist (x j) (x0 j) ^ 2 ≤ (d : ℝ) * δ ^ 2 := by
      calc ∑ j, dist (x j) (x0 j) ^ 2 ≤ ∑ _j : Fin d, δ ^ 2 :=
            Finset.sum_le_sum fun j _ => pow_le_pow_left₀ dist_nonneg (hcoord j) 2
        _ = (d : ℝ) * δ ^ 2 := by simp
    calc Real.sqrt (∑ j, dist (x j) (x0 j) ^ 2) ≤ Real.sqrt ((d : ℝ) * δ ^ 2) :=
          Real.sqrt_le_sqrt hsum
      _ = Real.sqrt d * δ := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hδ.le]
  rw [Metric.mem_ball]
  calc dist x (HigherDimLFPP.ratPt z) ≤ dist x x0 + dist x0 (HigherDimLFPP.ratPt z) :=
        dist_triangle _ _ _
    _ < Real.sqrt d * δ + δ := by
        have := hz
        rw [dist_comm] at this
        linarith
    _ = (Real.sqrt d + 1) * δ := by ring

/-- Off the translated grid every point lies in some cell; so the complement
of the union of cells is the grid. -/
theorem compl_iUnion_determCube_subset_grid {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (θ : Fin d → ℝ) (e : ℕ ≃ (Fin d → ℤ)) :
    (⋃ k, HigherDimLQGMetric.determCube δ θ (e k))ᶜ ⊆
      HigherDimLQGMetric.determGrid δ θ := by
  intro x hx
  by_contra hg
  apply hx
  exact mem_iUnion.mpr ⟨e.symm (HigherDimLQGMetric.determIdx δ θ x), by
    rw [Equiv.apply_symm_apply]
    exact HigherDimLQGMetric.determ_mem_cube_of_not_grid hδ θ hg⟩

end PositiveQMetric.S15

namespace PositiveQMetric.S15

/-- SV-15.5 on one conditional fiber: the rational distance `X = D(p,q)` is
almost surely equal to its mean, i.e. its variance vanishes. -/
theorem fiber_distance_ae_const {d : ℕ} {M : Type*} [MeasurableSpace M]
    [StandardBorelSpace M] [Nonempty M]
    (code : M → LSCMetric (Space d)) (ν : Measure M) [IsProbabilityMeasure ν]
    (e : ℕ ≃ (Fin d → ℤ))
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (θ : ℕ → Fin d → ℝ) (c : ℝ≥0) (hc : 1 ≤ c) (p q : Space d)
    (hcellMeas : ∀ n i, Measurable fun m => cellArray (code m).toExtMetric (δ n) (θ n) i)
    (hXmeas : Measurable fun m => ((code m).toExtMetric (p, q)).toReal)
    (hprod : ∀ n, iIndepFun (fun i m => cellArray (code m).toExtMetric (δ n) (θ n) i) ν)
    (hgeom : ∀ᵐ m ∂ν, MetricBallsBoundedInput (code m).toExtMetric ∧
      BoundedPathGermAccessInput (code m).toExtMetric ∧
      LocalIntrinsicRationalDensityInput (code m).toExtMetric)
    (P : M → C(unitInterval, Space d)) (L : M → ℝ≥0)
    (hPm : Measurable fun zt : M × unitInterval => P zt.1 zt.2) (hLm : Measurable L)
    (hgeod : ∀ᵐ m ∂ν, IsConstantSpeedGeodesic (code m).toExtMetric p q (P m) (L m))
    (hnull : ∀ n, ∀ᵐ m ∂ν,
      occupation (P m) (L m) (HigherDimLQGMetric.determGrid (δ n) (θ n)) = 0)
    (hcomp : ∀ ρ : Measure (M × M), ρ.fst = ν → ρ.snd = ν →
      ∀ᵐ mm ∂ρ, ∀ x y, (code mm.2).toExtMetric (x, y) ≤
        (c : ℝ≥0∞) * (code mm.1).toExtMetric (x, y))
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ᵐ m ∂ν, (code m).toExtMetric (p, q) ≤ ENNReal.ofReal B) :
    Var[fun m => ((code m).toExtMetric (p, q)).toReal; ν] = 0 ∧
      ∀ᵐ m ∂ν, ((code m).toExtMetric (p, q)).toReal =
        ∫ m', ((code m').toExtMetric (p, q)).toReal ∂ν := by
  classical
  -- notation
  let Xm : M → ℝ := fun m => ((code m).toExtMetric (p, q)).toReal
  let β := (Fin d → ℚ) × (Fin d → ℚ) → ℝ≥0∞
  let Yn : ℕ → M → (ℕ → β) := fun n m k => cellArray (code m).toExtMetric (δ n) (θ n) (e k)
  have hYm : ∀ n k, Measurable fun m => Yn n m k := fun n k => hcellMeas n (e k)
  have hYmeas : ∀ n, Measurable (Yn n) := fun n => measurable_pi_iff.mpr (hYm n)
  have hprodY : ∀ n, iIndepFun (fun k m => Yn n m k) ν := fun n => (hprod n).precomp e.injective
  -- SV-15.4 factor on each mesh
  have hfac : ∀ n, LQGMetric.AEDeterminedBy Xm
      (fun m => cellArray (code m).toExtMetric (δ n) (θ n)) ν := by
    intro n
    apply cellArray_determines_distance code ν (hδ n) (θ n) c p q
      (measurable_pi_iff.mpr (hcellMeas n)) hXmeas hgeom
    · filter_upwards [hgeod, hnull n] with m hm hn
      exact ⟨P m, L m, hm, hn⟩
    · exact hcomp
  choose F hF hXF using hfac
  let f : ℕ → (ℕ → β) → ℝ := fun n a => F n (fun i => a (e.symm i))
  have hf : ∀ n, Measurable (f n) := fun n =>
    (hF n).comp (measurable_pi_iff.mpr fun i => measurable_pi_apply (e.symm i))
  have hfY : ∀ n m, f n (Yn n m) = F n (cellArray (code m).toExtMetric (δ n) (θ n)) := by
    intro n m
    simp only [f, Yn, Equiv.apply_symm_apply]
  -- marginal and pull-back facts on the product space
  have hpf : ∀ {Q : M → Prop}, (∀ᵐ m ∂ν, Q m) → ∀ᵐ ω ∂(ν.prod ν), Q ω.1 := fun h =>
    (measurePreserving_fst (μ := ν) (ν := ν)).quasiMeasurePreserving.ae h
  have hXL : ∀ᵐ m ∂ν, Xm m = (L m : ℝ) := by
    filter_upwards [hgeod] with m hm
    have h := hm.2.2.2 0 1
    rw [hm.2.1, hm.2.2.1] at h
    have h01 : ((0 : unitInterval) : ℝ) - ((1 : unitInterval) : ℝ) = -1 := by simp
    rw [h01, abs_neg, abs_one, ENNReal.ofReal_one, mul_one] at h
    simp only [Xm, h, ENNReal.coe_toReal]
  -- Efron–Stein copy structure
  let Z : ℕ → ∀ _k : ℕ, M × M → β := fun n k ω => Yn n ω.1 k
  let Z' : ℕ → ∀ _k : ℕ, M × M → β := fun n k ω => Yn n ω.2 k
  have hZ : ∀ n k, Measurable (Z n k) := fun n k => (hYm n k).comp measurable_fst
  have hZ' : ∀ n k, Measurable (Z' n k) := fun n k => (hYm n k).comp measurable_snd
  have hind : ∀ n, iIndep (LQGMetric.esCopySigma (Z n) (Z' n)) (ν.prod ν) := by
    intro n
    have h := (iIndepFun_iff_iIndep _ _ _).1
      (iIndepFun_sumElim_prod_countable (hYm n) (hprodY n))
    convert h using 2 with k
    rcases k with i | i <;> rfl
  have hlaw : ∀ n k, (ν.prod ν).map (Z' n k) = (ν.prod ν).map (Z n k) := fun n k =>
    (map_prod_snd_comp ν (hYm n k)).trans (map_prod_fst_comp ν (hYm n k)).symm
  -- occupation measures and cells
  let μo : M × M → Measure (Space d) := fun ω => occupation (P ω.1) (L ω.1)
  let r : ℕ → ℝ := fun n => (Real.sqrt d + 1) * δ n
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [mul_zero] using hδlim.const_mul (Real.sqrt d + 1)
  let cells : ℕ → ℕ → Set (Space d) := fun n k => HigherDimLQGMetric.determCube (δ n) (θ n) (e k)
  have hcellsm : ∀ n k, MeasurableSet (cells n k) := fun n k =>
    (HigherDimLQGMetric.determ_isOpen_cube (δ n) (θ n) (e k)).measurableSet
  have hdisj : ∀ n, Pairwise (Function.onFun Disjoint (cells n)) := fun n k l hkl =>
    pairwise_disjoint_determCube (hδ n) (θ n) (e.injective.ne hkl)
  have hcover : ∀ n k, ∃ j : Fin d → ℚ, cells n k ⊆ Metric.ball (HigherDimLFPP.ratPt j) (r n) :=
    fun n k => determCube_subset_rational_ball (hδ n) (θ n) (e k)
  have hμm : ∀ U : Set (Space d), MeasurableSet U → Measurable fun ω : M × M => μo ω U :=
    fun U hU => (measurable_occupation_apply P L hPm hLm U hU).comp measurable_fst
  -- the resampling bound
  have hresample : ∀ n k, ∀ᵐ ω ∂(ν.prod ν),
      ENNReal.ofReal (max
        (f n (Function.update (fun j => Z n j ω) k (Z' n k ω)) - Xm ω.1) 0) ≤
          ENNReal.ofReal ((c : ℝ) - 1) * μo ω (cells n k) := by
    intro n k
    let upd : M × M → (ℕ → β) := fun ω => Function.update (Yn n ω.1) k (Yn n ω.2 k)
    have hupd : Measurable upd := by
      apply measurable_pi_iff.mpr
      intro j
      by_cases hj : j = k
      · subst hj
        have he : (fun x => upd x j) = (fun m => Yn n m j) ∘ Prod.snd := by
          funext x; simp [upd]
        rw [he]
        exact (hYm n j).comp measurable_snd
      · have he : (fun x => upd x j) = (fun m => Yn n m j) ∘ Prod.fst := by
          funext x; simp [upd, Function.update_of_ne hj]
        rw [he]
        exact (hYm n j).comp measurable_fst
    have hlawU : (ν.prod ν).map upd = ν.map (Yn n) :=
      map_update_eq_of_iIndepFun ν (hYm n) (hprodY n) k
    obtain ⟨ρ, hρp, hρ1, hρ2, hρY⟩ := exists_resampling_coupling ν (Yn n) (hYmeas n) upd hupd hlawU
    -- the coupling (x.1.1, x.2)
    have h11 : ρ.map (fun x => x.1.1) = ν := by
      rw [show (fun x : (M × M) × M => x.1.1) = Prod.fst ∘ Prod.fst from rfl,
        ← Measure.map_map measurable_fst measurable_fst, hρ1]
      exact Measure.fst_prod
    have hcoup := hcomp (ρ.map fun x => (x.1.1, x.2))
      (by rw [Measure.fst, Measure.map_map measurable_fst
            (measurable_fst.fst.prodMk measurable_snd)]; exact h11)
      (by rw [Measure.snd, Measure.map_map measurable_snd
            (measurable_fst.fst.prodMk measurable_snd)]; exact hρ2)
    have hcoup' : ∀ᵐ x ∂ρ, ∀ a b, (code x.2).toExtMetric (a, b) ≤
        (c : ℝ≥0∞) * (code x.1.1).toExtMetric (a, b) :=
      ae_of_ae_map (measurable_fst.fst.prodMk measurable_snd).aemeasurable hcoup
    have hpull1 : ∀ {Q : M → Prop}, (∀ᵐ m ∂ν, Q m) → ∀ᵐ x ∂ρ, Q x.1.1 := by
      intro Q h
      rw [← h11] at h
      exact ae_of_ae_map measurable_fst.fst.aemeasurable h
    have hpull2 : ∀ {Q : M → Prop}, (∀ᵐ m ∂ν, Q m) → ∀ᵐ x ∂ρ, Q x.2 := by
      intro Q h
      rw [← hρ2] at h
      exact ae_of_ae_map measurable_snd.aemeasurable h
    have hQmeas : MeasurableSet {ω : M × M | ENNReal.ofReal (max
        (f n (upd ω) - Xm ω.1) 0) ≤ ENNReal.ofReal ((c : ℝ) - 1) * μo ω (cells n k)} := by
      apply measurableSet_le
      · exact ((((hf n).comp hupd).sub (hXmeas.comp measurable_fst)).max
          measurable_const).ennreal_ofReal
      · exact measurable_const.mul (hμm _ (hcellsm n k))
    have hmain : ∀ᵐ x ∂ρ, ENNReal.ofReal (max (f n (upd x.1) - Xm x.1.1) 0) ≤
        ENNReal.ofReal ((c : ℝ) - 1) * μo x.1 (cells n k) := by
      filter_upwards [hcoup', hpull1 hgeom, hpull1 hgeod, hpull1 (hnull n),
        hpull2 hgeom, hpull2 (hXF n), hρY] with x hcx hg1 hgd1 hn1 hg2 hX2 hYx
      obtain ⟨hDb, hDg, hDr⟩ := hg1
      obtain ⟨hEb, hEg, hEr⟩ := hg2
      have harr : ∀ i, i ≠ e k → cellArray (code x.1.1).toExtMetric (δ n) (θ n) i =
          cellArray (code x.2).toExtMetric (δ n) (θ n) i := by
        intro i hi
        have hj : e.symm i ≠ k := fun h => hi (by rw [← h, Equiv.apply_symm_apply])
        have h := congrFun hYx (e.symm i)
        simp only [Yn, upd, Function.update_of_ne hj, Equiv.apply_symm_apply] at h
        exact h.symm
      have hb := resampled_increment_le_occupation (code x.1.1) (code x.2) hDb hDg hDr
        hEb hEg hEr (hδ n) (θ n) c hc hcx hgd1 hn1 (e k) harr
      have hfx : f n (upd x.1) = Xm x.2 := by
        rw [← hYx, hfY]
        exact hX2.symm
      rw [hfx]
      have hfin : μo x.1 (cells n k) ≠ ∞ := measure_ne_top _ _
      have hc1 : (0 : ℝ) ≤ (c : ℝ) - 1 := by
        have : (1 : ℝ) ≤ c := by exact_mod_cast hc
        linarith
      calc ENNReal.ofReal (max (Xm x.2 - Xm x.1.1) 0)
          ≤ ENNReal.ofReal (((c : ℝ) - 1) * (μo x.1 (cells n k)).toReal) :=
            ENNReal.ofReal_le_ofReal hb
        _ = ENNReal.ofReal ((c : ℝ) - 1) * μo x.1 (cells n k) := by
            rw [ENNReal.ofReal_mul hc1, ENNReal.ofReal_toReal hfin]
    rw [← hρ1]
    exact (ae_map_iff measurable_fst.aemeasurable hQmeas).mpr hmain
  -- assemble the generic one-fiber theorem
  have hXbound : ∀ᵐ ω ∂(ν.prod ν), Xm ω.1 ∈ Icc 0 B := by
    refine hpf (Q := fun m => Xm m ∈ Icc 0 B) ?_
    filter_upwards [hB, hgeod] with m hm hgm
    refine ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal hB0 hm⟩
  have hfactor : ∀ n, (fun ω : M × M => Xm ω.1) =ᵐ[ν.prod ν]
      fun ω => f n (fun i => Z n i ω) := by
    intro n
    filter_upwards [hpf (hXF n)] with ω hω
    change Xm ω.1 = f n (Yn n ω.1)
    rw [hfY]
    exact hω
  have htotal : ∀ᵐ ω ∂(ν.prod ν), μo ω univ = ENNReal.ofReal (Xm ω.1) := by
    filter_upwards [hpf hXL] with ω hω
    simp only [μo, occupation_univ, hω, ENNReal.ofReal_coe_nnreal]
  have hgeometry : ∀ᵐ ω ∂(ν.prod ν), IsFiniteMeasure (μo ω) ∧ NullSingletonClass (μo ω) ∧
      ∃ K : Set (Space d), IsCompact K ∧ μo ω Kᶜ = 0 := by
    filter_upwards [hpf hgeod] with ω hω
    exact ⟨inferInstance, occupation_nullSingletonClass _ _ hω.injective,
      occupation_compact_support _ _⟩
  have hnullU : ∀ n, ∀ᵐ ω ∂(ν.prod ν), μo ω (⋃ i, cells n i)ᶜ = 0 := by
    intro n
    filter_upwards [hpf (hnull n)] with ω hω
    exact measure_mono_null (compl_iUnion_determCube_subset_grid (hδ n) (θ n) e) hω
  have hc1 : (0 : ℝ) ≤ (c : ℝ) - 1 := by
    have : (1 : ℝ) ≤ c := by exact_mod_cast hc
    linarith
  obtain ⟨hvar, hconst⟩ := occupation_cell_resampling_forces_constancy
    (P := ν.prod ν) (E := fun _ => β) (Z := Z) (Z' := Z') hZ hZ' hind hlaw hf
    (hXmeas.comp measurable_fst).aestronglyMeasurable hXbound hfactor μo htotal hgeometry
    (fun j : Fin d → ℚ => HigherDimLFPP.ratPt j) r hr
    (fun n j => hμm _ Metric.isOpen_ball.measurableSet) cells hcellsm hdisj hnullU hcover
    hc1 hresample
  -- transfer from `ν ⊗ ν` to `ν`
  have hmp : (ν.prod ν).map Prod.fst = ν := Measure.fst_prod
  have hint : ∫ ω, Xm ω.1 ∂(ν.prod ν) = ∫ m, Xm m ∂ν := by
    have h := integral_map (μ := ν.prod ν) measurable_fst.aemeasurable
      hXmeas.aestronglyMeasurable
    rw [hmp] at h
    exact h.symm
  have hvar' : Var[Xm; ν] = 0 := by
    have h := ProbabilityTheory.variance_map (μ := ν.prod ν) (X := Xm)
      hXmeas.aemeasurable measurable_fst.aemeasurable
    rw [hmp] at h
    rw [h]
    exact hvar
  refine ⟨hvar', ?_⟩
  have hc2 : ∀ᵐ ω ∂(ν.prod ν), Xm ω.1 = ∫ m, Xm m ∂ν := by
    filter_upwards [hconst] with ω hω
    exact hω.trans hint
  have hm : MeasurableSet {m : M | Xm m = ∫ m', Xm m' ∂ν} :=
    measurableSet_eq_fun hXmeas measurable_const
  have hfinal := (ae_map_iff measurable_fst.aemeasurable hm).mpr hc2
  rw [hmp] at hfinal
  exact hfinal

end PositiveQMetric.S15

namespace PositiveQMetric.S15

/-- A joint law whose fibers are almost surely concentrated at `G w` is the
graph law of `G` (the premise `NoiseGraphInput` of SV-12.18). -/
theorem compProd_map_eq_graph {S M T : Type*} [MeasurableSpace S] [MeasurableSpace M]
    [MeasurableSpace T] (lawW : Measure S) [SFinite lawW] (κ : Kernel S M) [IsMarkovKernel κ]
    (A : M → T) (hA : Measurable A) (G : S → T) (hG : Measurable G)
    (hconst : ∀ᵐ w ∂lawW, ∀ᵐ m ∂κ w, A m = G w) :
    (lawW ⊗ₘ κ).map (fun x => (x.1, A x.2)) = lawW.map (fun w => (w, G w)) := by
  ext s hs
  have hm1 : Measurable fun x : S × M => (x.1, A x.2) := measurable_fst.prodMk (hA.comp measurable_snd)
  have hm2 : Measurable fun w : S => (w, G w) := measurable_id.prodMk hG
  rw [Measure.map_apply hm1 hs, Measure.map_apply hm2 hs, Measure.compProd_apply (hm1 hs)]
  rw [← lintegral_indicator_one (hm2 hs)]
  apply lintegral_congr_ae
  filter_upwards [hconst] with w hw
  have he : (κ w) (Prod.mk w ⁻¹' ((fun x : S × M => (x.1, A x.2)) ⁻¹' s)) =
      (κ w) {_m | (w, G w) ∈ s} := by
    apply measure_congr
    filter_upwards [hw] with m hm
    change ((w, A m) ∈ s) = ((w, G w) ∈ s)
    rw [hm]
  rw [he]
  by_cases hin : (w, G w) ∈ s
  · simp [hin, Set.indicator_of_mem (show w ∈ (fun w => (w, G w)) ⁻¹' s from hin)]
  · simp [hin, Set.indicator_of_notMem (show w ∉ (fun w => (w, G w)) ⁻¹' s from hin)]

/-- SV-15.5 for almost every noise fiber and every rational pair at once.
`κ` is the regular conditional law of the metric code given the full white
noise (law `lawW`). The hypotheses are exactly the predecessor outputs:
SV-15.3's cell products (`translated_cells_conditional_product`, valid for
every translation), Proposition 12.7/12.11 geometry and rational
reconstruction, positivity/finiteness of rational distances (12.7),
Corollary 13.9 for conditional replicas (`hcopy`), and SV-15.2's measurable
geodesic selections. Translations `θ n` are chosen inside the proof. -/
theorem noise_fibers_rational_constant {d : ℕ} {S M : Type*} [MeasurableSpace S]
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M]
    (lawW : Measure S) [IsProbabilityMeasure lawW] (κ : Kernel S M) [IsMarkovKernel κ]
    (code : M → LSCMetric (Space d)) (e : ℕ ≃ (Fin d → ℤ))
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (c : ℝ≥0) (hc : 1 ≤ c)
    (hcellMeas : ∀ (δ' : ℝ) (θ : Fin d → ℝ) i,
      Measurable fun m => cellArray (code m).toExtMetric δ' θ i)
    (hpairMeas : ∀ a b : Fin d → ℚ, Measurable fun m =>
      (code m).toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b))
    (hprod : ∀ n (θ : Fin d → ℝ), ∀ᵐ w ∂lawW,
      iIndepFun (fun i m => cellArray (code m).toExtMetric (δ n) θ i) (κ w))
    (hgeom : ∀ᵐ w ∂lawW, ∀ᵐ m ∂κ w, MetricBallsBoundedInput (code m).toExtMetric ∧
      BoundedPathGermAccessInput (code m).toExtMetric ∧
      LocalIntrinsicRationalDensityInput (code m).toExtMetric)
    (hrec : ∀ᵐ w ∂lawW, ∀ᵐ m ∂κ w, ∀ x, (code m).toExtMetric x = S12.rationalEnvelope
      (fun pq => (code m).toExtMetric (HigherDimLFPP.ratPt pq.1, HigherDimLFPP.ratPt pq.2)) x)
    (hposfin : ∀ᵐ w ∂lawW, ∀ a b : Fin d → ℚ, a ≠ b → ∀ᵐ m ∂κ w,
      0 < (code m).toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b) ∧
        (code m).toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b) < ∞)
    (hcopy : ∀ᵐ w ∂lawW, ∀ᵐ mm ∂(κ w).prod (κ w), ∀ a b : Fin d → ℚ,
      (code mm.2).toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b) ≤
        (c : ℝ≥0∞) * (code mm.1).toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b))
    (sel : (Fin d → ℚ) → (Fin d → ℚ) → M → C(unitInterval, Space d))
    (len : (Fin d → ℚ) → (Fin d → ℚ) → M → ℝ≥0)
    (hselm : ∀ a b, Measurable fun zt : M × unitInterval => sel a b zt.1 zt.2)
    (hlenm : ∀ a b, Measurable (len a b))
    (hsel : ∀ a b : Fin d → ℚ, a ≠ b → ∀ᵐ w ∂lawW, ∀ᵐ m ∂κ w,
      IsConstantSpeedGeodesic (code m).toExtMetric (HigherDimLFPP.ratPt a)
        (HigherDimLFPP.ratPt b) (sel a b m) (len a b m)) :
    ∀ᵐ w ∂lawW, ∀ᵐ m ∂κ w, ∀ a b : Fin d → ℚ,
      ((code m).toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b)).toReal =
        ∫ m', ((code m').toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b)).toReal ∂κ w := by
  classical
  -- choose translations with null grid occupation for every pair
  have hgrid : ∀ n, ∀ᵐ θ ∂(volume : Measure (Fin d → ℝ)), ∀ a b : Fin d → ℚ,
      ∀ᵐ w ∂lawW, ∀ᵐ m ∂κ w, occupation (sel a b m) (len a b m)
        (HigherDimLQGMetric.determGrid (δ n) θ) = 0 := by
    intro n
    refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ?_
    have h := ae_shift_ae_occupation_grid_null (lawW ⊗ₘ κ) (fun x : S × M => sel a b x.2)
      ((hselm a b).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      (fun x => len a b x.2) (hδ n)
    filter_upwards [h] with θ hθ
    exact Measure.ae_ae_of_ae_compProd hθ
  have hne : (ae (volume : Measure (Fin d → ℝ))).NeBot := ae_neBot.mpr (NeZero.ne _)
  choose θ hθ using fun n => (hgrid n).exists
  -- one full-measure set of noise fibers
  have hsel' : ∀ᵐ w ∂lawW, ∀ a b : Fin d → ℚ, a ≠ b → ∀ᵐ m ∂κ w,
      IsConstantSpeedGeodesic (code m).toExtMetric (HigherDimLFPP.ratPt a)
        (HigherDimLFPP.ratPt b) (sel a b m) (len a b m) := by
    refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ?_
    by_cases hab : a = b
    · exact Filter.Eventually.of_forall fun _ h => absurd hab h
    · exact (hsel a b hab).mono fun _ h _ => h
  have hnull' : ∀ᵐ w ∂lawW, ∀ n, ∀ a b : Fin d → ℚ, ∀ᵐ m ∂κ w,
      occupation (sel a b m) (len a b m) (HigherDimLQGMetric.determGrid (δ n) (θ n)) = 0 :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => hθ n a b
  have hprod' : ∀ᵐ w ∂lawW, ∀ n,
      iIndepFun (fun i m => cellArray (code m).toExtMetric (δ n) (θ n) i) (κ w) :=
    ae_all_iff.mpr fun n => hprod n (θ n)
  filter_upwards [hsel', hnull', hprod', hgeom, hrec, hposfin, hcopy] with w hselw hnullw
    hprodw hgeomw hrecw hposw hcopyw
  -- comparison under every coupling of the fiber law (SV-15.1)
  have hcomp := all_pairs_comparison_of_same_law_coupling (κ w)
    (fun m => (code m).toExtMetric) hpairMeas c hc hposw hcopyw hrecw
  refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ?_
  by_cases hab : a = b
  · subst hab
    refine Filter.Eventually.of_forall fun m => ?_
    simp only [ExtMetric.self, ENNReal.toReal_zero, integral_zero]
  -- the fiber bound of SV-15.1
  have hZm := hpairMeas a b
  have hcopyab : ∀ᵐ z ∂((κ w).map fun m => (code m).toExtMetric
      (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b)).prod ((κ w).map fun m =>
        (code m).toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b)),
      z.2 ≤ (c : ℝ≥0∞) * z.1 := by
    rw [Measure.map_prod_map _ _ hZm hZm]
    exact (ae_map_iff (hZm.prodMap hZm).aemeasurable
      (measurableSet_le measurable_snd (measurable_const.mul measurable_fst))).mpr
      (hcopyw.mono fun mm h => h a b)
  obtain ⟨lo, hi, -, -, -, hrange⟩ := essential_range_ratio_of_independent_copy (κ w) _ hZm c hc
    (hposw a b hab) hcopyab
  have hB : ∀ᵐ m ∂κ w, (code m).toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b) ≤
      ENNReal.ofReal (hi : ℝ) := by
    filter_upwards [hrange] with m hm
    simpa only [ENNReal.ofReal_coe_nnreal] using hm.2
  exact (fiber_distance_ae_const code (κ w) e δ hδ hδlim θ c hc _ _
    (fun n i => hcellMeas (δ n) (θ n) i) (hpairMeas a b).ennreal_toReal hprodw hgeomw
    (sel a b) (len a b) (hselm a b) (hlenm a b) (hselw a b hab) (fun n => hnullw n a b)
    hcomp (NNReal.coe_nonneg hi) hB).2


/-- SV-15.5 ⇒ SV-12.18's premise: the joint law of the noise and the rational
distance array is the graph of a measurable function of the noise. This is
exactly `NoiseGraphInput` (ruling Q6 / XR-F06: SV-15.1–.5 → conditional
SV-12.18 → SV-15.6). The whole metric is then a function of the noise by the
rational-envelope reconstruction `hrec` (Proposition 12.11). -/
theorem rational_array_noiseGraph {d : ℕ} {S M : Type*} [MeasurableSpace S]
    [MeasurableSpace M] (lawW : Measure S) [IsProbabilityMeasure lawW]
    (κ : Kernel S M) [IsMarkovKernel κ] (code : M → LSCMetric (Space d))
    (hpairMeas : ∀ a b : Fin d → ℚ, Measurable fun m =>
      (code m).toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b))
    (hconst : ∀ᵐ w ∂lawW, ∀ᵐ m ∂κ w, ∀ a b : Fin d → ℚ,
      ((code m).toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b)).toReal =
        ∫ m', ((code m').toExtMetric (HigherDimLFPP.ratPt a, HigherDimLFPP.ratPt b)).toReal ∂κ w) :
    NoiseGraphInput ((lawW ⊗ₘ κ).map fun x => (x.1, fun ab : (Fin d → ℚ) × (Fin d → ℚ) =>
        ((code x.2).toExtMetric (HigherDimLFPP.ratPt ab.1, HigherDimLFPP.ratPt ab.2)).toReal))
      lawW (fun w ab => ∫ m', ((code m').toExtMetric
        (HigherDimLFPP.ratPt ab.1, HigherDimLFPP.ratPt ab.2)).toReal ∂κ w) := by
  have hA : Measurable fun m => fun ab : (Fin d → ℚ) × (Fin d → ℚ) =>
      ((code m).toExtMetric (HigherDimLFPP.ratPt ab.1, HigherDimLFPP.ratPt ab.2)).toReal :=
    measurable_pi_iff.mpr fun ab => (hpairMeas ab.1 ab.2).ennreal_toReal
  have hG : Measurable fun w (ab : (Fin d → ℚ) × (Fin d → ℚ)) => ∫ m', ((code m').toExtMetric
      (HigherDimLFPP.ratPt ab.1, HigherDimLFPP.ratPt ab.2)).toReal ∂κ w :=
    measurable_pi_iff.mpr fun ab =>
      ((hpairMeas ab.1 ab.2).ennreal_toReal.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  refine ⟨hG, ?_⟩
  rw [compProd_map_eq_graph lawW κ _ hA _ hG]
  filter_upwards [hconst] with w hw
  filter_upwards [hw] with m hm
  funext ab
  exact hm ab.1 ab.2

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.exists_resampling_coupling
#print axioms PositiveQMetric.S15.map_update_eq_of_iIndepFun
#print axioms PositiveQMetric.S15.fiber_distance_ae_const
#print axioms PositiveQMetric.S15.compProd_map_eq_graph
#print axioms PositiveQMetric.S15.noise_fibers_rational_constant
#print axioms PositiveQMetric.S15.rational_array_noiseGraph
