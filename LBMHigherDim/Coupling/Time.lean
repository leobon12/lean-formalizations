import LBMHigherDim.Coupling.Mirror
import LBMHigherDim.Brownian.BridgeDensity

/-!
# The coupling time is small when the starts are close (blueprint L2, Lemma 5.13, last clause)

`lim_{δ→0} sup_{|x−y|≤δ} P_x(τ > η) = 0` for the mirror coupling's time `τ = max_j T_j` (`exists_couplingTime_le`).

Route (replaces the blueprint's induction over the paper's swaps): `P_x(T_j > η) ≤ W(∀ t ≤ η, W_t^j < ρ)` when
`|m_j − x_j| < ρ` (intermediate value theorem, and the reflection `W^j ↦ −W^j` for levels below the start), and
`W(∀ t ≤ η, W_t^j < ρ) ↓ W(∀ t ≤ η, W_t^j ≤ 0) = 0` as `ρ ↓ 0`. The last probability is `0` by Blumenthal's 0–1 law
(LBM-BM's `bm_blumenthal`): the germ event `{∃ n, W^j ≤ 0 at all rational times ≤ 1/(n+1)}` is in `𝓕⁺_0` and has probability
`≤ P(W_t^j ≤ 0) = 1/2`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne

variable {d : ℕ}

theorem bm_zero_eq : bm (0 : Euc d) = euclideanWienerLaw d := by
  rw [bm_eq_map_pathFrom']
  have : GMCTilings.pathFrom (0 : Euc d) = id := by funext w; ext t : 1; simp
  rw [this, Measure.map_id]

/-- `P(N(0,v) ≤ 0) = 1/2` for `v ≠ 0`. -/
theorem gaussianReal_Iic_zero {v : ℝ≥0} (hv : v ≠ 0) : gaussianReal 0 v (Iic 0) = 2⁻¹ := by
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  have hsymm : gaussianReal 0 v (Ioi 0) = gaussianReal 0 v (Iio 0) := by
    have h := gaussianReal_map_neg (μ := 0) (v := v)
    rw [neg_zero] at h
    have h2 := congrArg (fun ν : Measure ℝ => ν (Iio 0)) h
    rw [Measure.map_apply measurable_neg measurableSet_Iio] at h2
    have hpre : (fun x : ℝ => -x) ⁻¹' Iio 0 = Ioi 0 := by ext x; simp
    rw [hpre] at h2
    exact h2
  have hIic : gaussianReal 0 v (Iic 0) = gaussianReal 0 v (Iio 0) := by
    exact measure_congr Iio_ae_eq_Iic.symm
  have hsum : gaussianReal 0 v (Iic 0) + gaussianReal 0 v (Ioi 0) = 1 := by
    rw [← measure_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, Iic_union_Ioi, measure_univ]
  rw [hsymm, ← hIic, ← two_mul, mul_comm] at hsum
  exact ENNReal.eq_inv_of_mul_eq_one_left hsum

/-- `W(W_t^j ≤ 0) = 1/2` for `t > 0`. -/
theorem wiener_coord_le_zero (j : Fin d) {t : ℝ≥0} (ht : t ≠ 0) :
    euclideanWienerLaw d {ω | ω t j ≤ 0} = 2⁻¹ := by
  have h := (isBrownianReal_euclideanWienerLaw (d := d) j).hasLaw_eval t
  have hm : Measurable fun ω : BrownianPath d => ω t j :=
    (measurable_brownianCoordinatePath j).eval
  rw [show {ω : BrownianPath d | ω t j ≤ 0} = (fun ω : BrownianPath d => ω t j) ⁻¹' Iic 0 from rfl,
    ← Measure.map_apply hm measurableSet_Iic, h.map_eq, gaussianReal_Iic_zero ht]

/-- The germ events `{W^j ≤ 0 at all rational times in [0, 1/(n+1)]}`. -/
def germSet (j : Fin d) (n : ℕ) : Set (BrownianPath d) :=
  ⋂ (q : ℚ) (_ : 0 ≤ q) (_ : (q : ℝ) ≤ 1 / ((n : ℝ) + 1)), {ω | ω (Real.toNNReal q) j ≤ 0}

theorem germSet_mono (j : Fin d) : Monotone (germSet (d := d) j) := by
  intro n n' hnn' ω hω
  simp only [germSet, mem_iInter] at hω ⊢
  intro q hq0 hq
  refine hω q hq0 (hq.trans ?_)
  gcongr

theorem measurableSet_germSet_pathSigma (j : Fin d) {n : ℕ} {u : ℝ≥0} (hu : 1 / ((n : ℝ) + 1) ≤ u) :
    MeasurableSet[pathSigma d u] (germSet j n) := by
  refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun hq => ?_
  have hqu : Real.toNNReal q ≤ u := (Real.toNNReal_le_iff_le_coe).mpr (hq.trans hu)
  have hm : Measurable[pathSigma d u] fun ω : BrownianPath d => ω (Real.toNNReal q) j :=
    (continuous_apply j |>.comp (PiLp.continuous_ofLp 2 _)).measurable.comp (measurable_eval_pathSigma hqu)
  exact hm measurableSet_Iic

/-- The germ event `⋃_n germSet j n` lies in `𝓕⁺_0`. -/
theorem measurableSet_iUnion_germSet (j : Fin d) : MeasurableSet[pathSigmaPlus d 0] (⋃ n, germSet j n) := by
  show MeasurableSet[⨅ u > (0 : ℝ≥0), pathSigma d u] (⋃ n, germSet j n)
  simp only [MeasurableSpace.measurableSet_iInf]
  intro u hu
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < u from hu)
  have heq : (⋃ n, germSet (d := d) j n) = ⋃ n, germSet j (n + N) := by
    refine Subset.antisymm (iUnion_subset fun n => ?_) (iUnion_subset fun n => subset_iUnion _ _)
    exact (germSet_mono j (Nat.le_add_right n N)).trans (subset_iUnion (fun k => germSet j (k + N)) n)
  rw [heq]
  refine MeasurableSet.iUnion fun n => measurableSet_germSet_pathSigma j ?_
  refine le_trans ?_ hN.le
  gcongr
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- **Blumenthal**: the germ event is null. -/
theorem wiener_iUnion_germSet (j : Fin d) : euclideanWienerLaw d (⋃ n, germSet j n) = 0 := by
  have hle : euclideanWienerLaw d (⋃ n, germSet j n) ≤ 2⁻¹ := by
    rw [(germSet_mono j).measure_iUnion]
    refine iSup_le fun n => ?_
    have hq : ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) = 1 / ((n : ℝ) + 1) := by push_cast; ring
    have hsub : germSet (d := d) j n ⊆ {ω | ω (Real.toNNReal (1 / ((n : ℚ) + 1) : ℚ)) j ≤ 0} := by
      intro ω hω
      simp only [germSet, mem_iInter] at hω
      exact hω _ (by positivity) hq.le
    refine (measure_mono hsub).trans (le_of_eq (wiener_coord_le_zero j ?_))
    rw [hq, ne_eq, Real.toNNReal_eq_zero, not_le]
    positivity
  rcases bm_blumenthal (0 : Euc d) (measurableSet_iUnion_germSet j) with h | h
  · rwa [bm_zero_eq] at h
  · rw [bm_zero_eq] at h
    rw [h] at hle
    exact absurd hle (by norm_num)

/-- `W(W^j ≤ 0 on [0, η]) = 0` for `η > 0`. -/
theorem wiener_forall_le_zero (j : Fin d) {η : ℝ≥0} (hη : 0 < η) :
    euclideanWienerLaw d {ω | ∀ t ≤ η, ω t j ≤ 0} = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < η from hη)
  refine measure_mono_null (fun ω hω => ?_) (wiener_iUnion_germSet j)
  refine mem_iUnion.mpr ⟨N, ?_⟩
  simp only [germSet, mem_iInter, mem_ofPred_eq]
  intro q _ hq
  exact hω _ ((Real.toNNReal_le_iff_le_coe).mpr (hq.trans hN.le))

/-- The events `{W^j < ρ on [0, η]}` (open sets of paths). -/
theorem isOpen_forall_lt (j : Fin d) (η : ℝ≥0) (ρ : ℝ) :
    IsOpen {ω : BrownianPath d | ∀ t ≤ η, ω t j < ρ} := by
  have h := ContinuousMap.isOpen_setOfPred_mapsTo (X := ℝ≥0) (Y := Euc d) (isCompact_Icc (a := 0) (b := η))
    (isOpen_lt (show Continuous fun v : Euc d => v j by fun_prop) (continuous_const (y := ρ)))
  convert h using 1
  ext ω
  simp only [MapsTo, mem_Icc, mem_ofPred_eq]
  exact ⟨fun h t ht => h t ht.2, fun h t ht => h ⟨zero_le, ht⟩⟩

/-- `W(W^j < ρ on [0, η]) ≤ ε` for some `ρ > 0`. -/
theorem exists_wiener_forall_lt_le (j : Fin d) {η : ℝ≥0} (hη : 0 < η) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ ρ > (0 : ℝ), euclideanWienerLaw d {ω | ∀ t ≤ η, ω t j < ρ} ≤ ε := by
  set s : ℕ → Set (BrownianPath d) := fun n => {ω | ∀ t ≤ η, ω t j < 1 / ((n : ℝ) + 1)} with hs
  have hanti : Antitone s := by
    intro n n' hnn' ω hω t ht
    refine (hω t ht).trans_le ?_
    gcongr
  have hinter : (⋂ n, s n) = {ω | ∀ t ≤ η, ω t j ≤ 0} := by
    ext ω
    simp only [hs, mem_iInter, mem_ofPred_eq]
    constructor
    · intro h t ht
      by_contra hpos
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (not_le.mp hpos)
      exact absurd (h n t ht) (not_lt.mpr hn.le)
    · intro h n t ht
      exact (h t ht).trans_lt (by positivity)
  have hlim := tendsto_measure_iInter_atTop (μ := euclideanWienerLaw d)
    (fun n => (isOpen_forall_lt j η _).measurableSet.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [hinter, wiener_forall_le_zero j hη] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (Iio_mem_nhds hε)).exists
  exact ⟨1 / ((n : ℝ) + 1), by positivity, hn.le⟩

/-- Translation: `T_j(x + w)` for the level `a` is `T_j(w)` for the level `a − x_j`. -/
theorem coordHitTime_pathFrom (j : Fin d) (a : ℝ) (x : Euc d) (w : BrownianPath d) :
    coordHitTime j a (GMCTilings.pathFrom x w) = coordHitTime j (a - x j) w := by
  have h : ∀ t, GMCTilings.pathFrom x w t j = a ↔ w t j = a - x j := fun t => by
    rw [GMCTilings.pathFrom_apply, PiLp.add_apply, eq_sub_iff_add_eq, add_comm]
  unfold coordHitTime
  simp_rw [h]

/-- Before the hitting time of a level `b ≥ 0`, a path from `0` stays below `b` (intermediate value theorem). -/
theorem lt_of_lt_coordHitTime {j : Fin d} {b : ℝ} (hb : 0 ≤ b) {w : BrownianPath d} (hw0 : w 0 j = 0) {η t : ℝ≥0}
    (hη : (η : ℝ≥0∞) < coordHitTime j b w) (ht : t ≤ η) : w t j < b := by
  by_contra hge
  have hcont : ContinuousOn (fun s : ℝ≥0 => w s j) (Icc 0 t) := by fun_prop
  obtain ⟨s, hs, hsb⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ t) hcont ⟨hw0 ▸ hb, not_lt.mp hge⟩
  have := (coordHitTime_le hsb).trans (ENNReal.coe_le_coe.mpr (hs.2.trans ht))
  exact absurd hη (not_lt.mpr this)

/-- Before the hitting time of a level `b ≤ 0`, a path from `0` stays above `b`. -/
theorem gt_of_lt_coordHitTime {j : Fin d} {b : ℝ} (hb : b ≤ 0) {w : BrownianPath d} (hw0 : w 0 j = 0) {η t : ℝ≥0}
    (hη : (η : ℝ≥0∞) < coordHitTime j b w) (ht : t ≤ η) : b < w t j := by
  by_contra hle
  have hcont : ContinuousOn (fun s : ℝ≥0 => w s j) (Icc 0 t) := by fun_prop
  obtain ⟨s, hs, hsb⟩ := intermediate_value_Icc' (zero_le : (0 : ℝ≥0) ≤ t) hcont ⟨not_lt.mp hle, hw0 ▸ hb⟩
  have := (coordHitTime_le hsb).trans (ENNReal.coe_le_coe.mpr (hs.2.trans ht))
  exact absurd hη (not_lt.mpr this)

/-- **One coordinate**: if `|a − x_j| < ρ` then `P_x(T_j(a) > η) ≤ W(W^j < ρ on [0, η])`. -/
theorem bm_lt_coordHitTime_le (j : Fin d) (η : ℝ≥0) {ρ : ℝ} {x : Euc d} {a : ℝ} (hxa : |a - x j| < ρ) :
    bm x {ω | (η : ℝ≥0∞) < coordHitTime j a ω} ≤ euclideanWienerLaw d {ω | ∀ t ≤ η, ω t j < ρ} := by
  set W := euclideanWienerLaw d
  set b := a - x j with hb
  have hE := (isOpen_forall_lt j η ρ).measurableSet (α := BrownianPath d)
  rw [bm_eq_map_pathFrom', Measure.map_apply (GMCTilings.measurable_pathFrom x)
    (measurableSet_lt measurable_const (measurable_coordHitTime j a))]
  have hpre : GMCTilings.pathFrom x ⁻¹' {ω | (η : ℝ≥0∞) < coordHitTime j a ω} = {w | (η : ℝ≥0∞) < coordHitTime j b w} := by
    ext w; simp only [mem_preimage, mem_ofPred_eq, coordHitTime_pathFrom, hb]
  rw [hpre]
  rcases le_total 0 b with h0 | h0
  · refine measure_mono_ae ?_
    filter_upwards [ae_wiener_eval_zero (d := d)] with w hw0 hw
    have hw0j : w 0 j = 0 := by rw [hw0]; rfl
    exact fun t ht => (lt_of_lt_coordHitTime h0 hw0j hw ht).trans_le ((le_abs_self b).trans hxa.le)
  · have hrefl : W {w | ∀ t ≤ η, -w t j < ρ} = W {w | ∀ t ≤ η, w t j < ρ} := by
      have hinv : W.map (mapPath (reflectCoord j)) = W := isWienerInvariant_reflectCoord (d := d) j
      conv_rhs => rw [← hinv]
      rw [Measure.map_apply (measurable_mapPath _) hE]
      congr 1
      ext w; simp [reflectCoord_apply]
    rw [← hrefl]
    refine measure_mono_ae ?_
    filter_upwards [ae_wiener_eval_zero (d := d)] with w hw0 hw
    have hw0j : w 0 j = 0 := by rw [hw0]; rfl
    intro t ht
    have := gt_of_lt_coordHitTime h0 hw0j hw ht
    have habs : -b ≤ |b| := neg_le_abs b
    show -w t j < ρ
    linarith

/-- **Lemma 5.13, coupling time** (blueprint L2): `lim_{δ→0} sup_{|x−y|<δ} P_x(τ_{x,y} > η) = 0` for the mirror coupling's
time `τ_{x,y} = couplingTime ((x+y)/2)`. -/
theorem exists_couplingTime_le {η : ℝ≥0} (hη : 0 < η) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ x y : Euc d, dist x y < δ →
      bm x {ω | (η : ℝ≥0∞) < couplingTime ((1 / 2 : ℝ) • (x + y)) ω} ≤ ε := by
  set W := euclideanWienerLaw d
  have hεd : 0 < ε / (d : ℝ≥0∞) := ENNReal.div_pos hε.ne' (ENNReal.natCast_ne_top d)
  have hev : ∀ j : Fin d, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), W {ω | ∀ t ≤ η, ω t j < ρ} ≤ ε / d := by
    intro j
    obtain ⟨ρ₀, hρ₀, hle⟩ := exists_wiener_forall_lt_le j hη hεd
    filter_upwards [Ioc_mem_nhdsGT hρ₀] with ρ hρ
    refine (measure_mono fun ω hω t ht => (hω t ht).trans_le hρ.2).trans hle
  obtain ⟨ρ, hρall, hρpos⟩ := ((Filter.eventually_all.mpr hev).and self_mem_nhdsWithin).exists
  refine ⟨2 * ρ, by have : (0 : ℝ) < ρ := hρpos; positivity, fun x y hxy => ?_⟩
  set m : Euc d := (1 / 2 : ℝ) • (x + y)
  have hset : {ω | (η : ℝ≥0∞) < couplingTime m ω} = ⋃ j, {ω | (η : ℝ≥0∞) < coordHitTime j (m j) ω} := by
    ext ω; simp [couplingTime, lt_iSup_iff]
  rw [hset]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  have hj : ∀ j : Fin d, bm x {ω | (η : ℝ≥0∞) < coordHitTime j (m j) ω} ≤ ε / d := by
    intro j
    refine (bm_lt_coordHitTime_le j η (ρ := ρ) ?_).trans (hρall j)
    have hmj : m j - x j = (y j - x j) / 2 := by simp [m]; ring
    rw [hmj, abs_div, abs_two]
    have h1 : |y j - x j| ≤ dist x y := by
      have := PiLp.norm_apply_le (y - x) j
      rw [Real.norm_eq_abs, PiLp.sub_apply] at this
      rw [dist_comm, dist_eq_norm]
      exact this
    linarith
  calc ∑ j : Fin d, bm x {ω | (η : ℝ≥0∞) < coordHitTime j (m j) ω} ≤ ∑ _j : Fin d, ε / d :=
        Finset.sum_le_sum fun j _ => hj j
    _ = d * (ε / d) := by simp
    _ ≤ ε := ENNReal.mul_div_le

/-! ### Finiteness of the coupling time (Brownian scaling) -/

/-- Brownian scaling of the events `{W^j < ρ on [0, η]}`: `W(W^j < cρ on [0, c²η]) = W(W^j < ρ on [0, η])`. -/
theorem wiener_forall_lt_scale (j : Fin d) (η : ℝ≥0) (ρ : ℝ) {c : ℝ≥0} (hc : 0 < c) :
    euclideanWienerLaw d {ω | ∀ t ≤ c ^ 2 * η, ω t j < c * ρ} = euclideanWienerLaw d {ω | ∀ t ≤ η, ω t j < ρ} := by
  have hW : (euclideanWienerLaw d).map (GMCTilings.scalePath 0 c) = euclideanWienerLaw d := by
    have h := bm_map_scalePath (0 : Euc d) (0 : Euc d) hc
    rwa [sub_self, smul_zero, bm_zero_eq] at h
  have hE := (isOpen_forall_lt j η ρ).measurableSet (α := BrownianPath d)
  conv_rhs => rw [← hW, Measure.map_apply (measurable_scalePath 0 c) hE]
  congr 1
  have hc' : (0 : ℝ) < c := hc
  have hc2 : (c : ℝ≥0) ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
  ext ω
  simp only [mem_ofPred_eq, mem_preimage, GMCTilings.scalePath_apply, sub_zero, PiLp.smul_apply, smul_eq_mul]
  constructor
  · intro h s hs
    have := h (c ^ 2 * s) (by gcongr)
    rw [inv_mul_lt_iff₀ hc']
    exact this
  · intro h t ht
    have hs : t / c ^ 2 ≤ η := by rw [div_le_iff₀ (pos_iff_ne_zero.mpr hc2)]; rwa [mul_comm]
    have := h (t / c ^ 2) hs
    rwa [mul_div_cancel₀ t hc2, inv_mul_lt_iff₀ hc'] at this

/-- A level is hit `P_x`-a.s. (every coordinate of Brownian motion is recurrent at each level). -/
theorem bm_coordHitTime_eq_top (j : Fin d) (x : Euc d) (a : ℝ) : bm x {ω | coordHitTime j a ω = ⊤} = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  rw [zero_add]
  obtain ⟨r, hr, hle⟩ := exists_wiener_forall_lt_le j (η := 1) one_pos (ENNReal.coe_pos.mpr hε)
  set ρ : ℝ := |a - x j| + 1 with hρ
  have hρpos : 0 < ρ := by positivity
  set c : ℝ≥0 := ⟨ρ / r, by positivity⟩ with hcdef
  have hc : 0 < c := by
    change (0 : ℝ) < ρ / r
    positivity
  have hcr : (c : ℝ) * r = ρ := by
    change ρ / r * r = ρ
    field_simp
  calc bm x {ω | coordHitTime j a ω = ⊤} ≤ bm x {ω | ((c ^ 2 * 1 : ℝ≥0) : ℝ≥0∞) < coordHitTime j a ω} :=
        measure_mono fun ω hω => by
          simp only [mem_ofPred_eq] at hω ⊢; rw [hω]; exact ENNReal.coe_lt_top
    _ ≤ euclideanWienerLaw d {ω | ∀ t ≤ c ^ 2 * 1, ω t j < c * r} :=
        bm_lt_coordHitTime_le j _ (by rw [hcr, hρ]; linarith)
    _ = euclideanWienerLaw d {ω | ∀ t ≤ 1, ω t j < r} := wiener_forall_lt_scale j 1 r hc
    _ ≤ ε := hle

/-- The coupling time is finite `P_x`-a.s. -/
theorem bm_couplingTime_eq_top (x m : Euc d) : bm x {ω | couplingTime m ω = ⊤} = 0 := by
  refine measure_mono_null (fun ω hω => ?_) (measure_iUnion_null fun j => bm_coordHitTime_eq_top j x (m j))
  simp only [mem_ofPred_eq] at hω
  have hle : couplingTime m ω ≤ ∑ j, coordHitTime j (m j) ω :=
    iSup_le fun j => Finset.single_le_sum (f := fun j => coordHitTime j (m j) ω) (fun _ _ => bot_le)
      (Finset.mem_univ j)
  rw [hω, top_le_iff, ENNReal.sum_eq_top] at hle
  obtain ⟨j, _, hj⟩ := hle
  exact mem_iUnion.mpr ⟨j, hj⟩

/-! ### Lemma 5.13 -/

/-- **Lemma 5.13** (blueprint L2; the coupling of Brownian motions from `x` and `y`), by the mirror coupling: with
`m = (x+y)/2`, `B̄ = mirrorPath m B` is measurable, has law `P_y` under `P_x`, agrees with `B` from the `𝓕⁺`-stopping time
`τ = couplingTime m` on (for every path), and `τ < ∞` `P_x`-a.s. The smallness of `τ` for close starts is
`exists_couplingTime_le`. -/
theorem coupling_mirror (x y : Euc d) :
    Measurable (mirrorPath ((1 / 2 : ℝ) • (x + y))) ∧
    (bm x).map (mirrorPath ((1 / 2 : ℝ) • (x + y))) = bm y ∧
    IsStoppingTime (pathFiltPlus d) (couplingTime ((1 / 2 : ℝ) • (x + y))) ∧
    (∀ ω (t : ℝ≥0), couplingTime ((1 / 2 : ℝ) • (x + y)) ω ≤ t → mirrorPath ((1 / 2 : ℝ) • (x + y)) ω t = ω t) ∧
    bm x {ω | couplingTime ((1 / 2 : ℝ) • (x + y)) ω = ⊤} = 0 :=
  ⟨measurable_mirrorPath _, by rw [bm_map_mirrorPath, two_smul_midpoint_sub], isStoppingTime_couplingTime _,
    fun _ _ h => mirrorPath_apply_of_le _ h, bm_couplingTime_eq_top _ _⟩

end LBMHigherDim
