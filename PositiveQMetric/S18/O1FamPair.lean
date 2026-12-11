import PositiveQMetric.S18.O1CertSSplit
import PositiveQMetric.S18.O1FamUpper
import PositiveQMetric.S19.S19SV133

/-!
# O1-Fam, part 4: fixed-pair confined upper costs, uniform in scale and centre (B2)

**What this file proves (no hypothesis beyond `0 < Q p`, a canonical `E` and its rescaling profile `c`).**
`o1fam_pairTails : O1PairTails p E c` — for every finite list of fixed pairs `x, y` in fixed connected open
domains `V` and every `q > 0` there are bounds `M_l` such that at every scale `64^J` and centre `w`, outside
probability `q`, every placed pair is joined by an `E`-path inside the placed domain of length `≤ M_l·s_{64^J}(w)`
(`o1PairEvent`, written by O1-CertS in `S18/O1CertSSplit.lean`). Paper 163–165: "every fixed deterministic pair
has finite internal distance in every fixed connected open domain containing it".

Route.
* Geometry (`o1fam_buffer`): inside `V` there is an open connected `W ∋ x, y` with `W ⊆ K ⊆ V`, `K` compact
  (balls of a common radius along a path from `x` to `y`).
* Scale one, uniformly over ALL canonical rules (`o1fam_canonInternalTail`): Theorem 11.1(3) for coupled limits
  (`S14.s10l_raw_upper_moment`, one order `q₀` and one bound `M₀` for every coupled limit at every scale) at scale
  `1` and centre `0`, with `h₁(0) = 0` under the normalized law and the profile value `s10lProfile p ε 1 = 1/2`
  for every cutoff sequence (`o1fam_s10lProfile_one`), then Markov. The internal distance in the compact `K` is a
  Borel function of the field (Lemma A.2, `s19sv133_measurable_pairInternal`).
* Scale `r`, centre `0` (`o1fam_intTail_zero`): the rescaling identity of `I11RescalingProfile` and
  internal distances under a similarity (`s19sv133_pairInternal_le_of_similarity`), the dilation preserving the law.
* Centre `z` (`o1fam_intEvent_shift`): the translation identity of canonical rules (`tl_canonical_shift`) and the
  sphere-average shift (`tl_ae_sphereAvg_shift`), again through the similarity lemma.
* Routes (`o1fam_route_of_pairInternal`): an internal distance `< L` in `K` gives a path in `K` of length `≤ L`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ## §1. Geometry: a compact buffer around a path -/

/-- **A compact buffer.** Two points of a connected open set `V` lie in an open connected `W` with
`W ⊆ K ⊆ V`, `K` compact. -/
theorem o1fam_buffer {d : ℕ} {V : Set (Space d)} (hV : IsOpen V) (hVc : IsConnected V)
    {x y : Space d} (hx : x ∈ V) (hy : y ∈ V) :
    ∃ (W : TopologicalSpace.Opens (Space d)) (K : Set (Space d)),
      IsConnected (W : Set (Space d)) ∧ x ∈ W ∧ y ∈ W ∧ IsCompact K ∧
      (W : Set (Space d)) ⊆ K ∧ K ⊆ V := by
  have hjoin := (hV.isConnected_iff_isPathConnected.mp hVc).joinedIn x hx y hy
  set γ := hjoin.somePath with hγdef
  have hγV : ∀ t, γ t ∈ V := hjoin.somePath_mem
  have hS : IsCompact (range γ) := isCompact_range γ.continuous
  obtain ⟨δ, hδ, hsub⟩ := hS.exists_cthickening_subset_open hV (range_subset_iff.2 hγV)
  set W0 : Set (Space d) := ⋃ t, Metric.ball (γ t) δ with hW0def
  have hW0 : IsOpen W0 := isOpen_iUnion fun _ => Metric.isOpen_ball
  have hx0 : x ∈ W0 := mem_iUnion.2 ⟨0, by rw [γ.source]; exact Metric.mem_ball_self hδ⟩
  have hy0 : y ∈ W0 := mem_iUnion.2 ⟨1, by rw [γ.target]; exact Metric.mem_ball_self hδ⟩
  refine ⟨⟨W0, hW0⟩, Metric.cthickening δ (range γ), ?_, hx0, hy0, hS.cthickening, ?_, hsub⟩
  · have heq : W0 = ⋃ t, (Metric.ball (γ t) δ ∪ range γ) := by
      rw [← iUnion_union]
      refine (union_eq_left.2 ?_).symm
      rintro _ ⟨s, rfl⟩
      exact mem_iUnion.2 ⟨s, Metric.mem_ball_self hδ⟩
    refine ⟨⟨x, hx0⟩, ?_⟩
    show IsPreconnected W0
    rw [heq]
    refine isPreconnected_iUnion ⟨x, mem_iInter.2 fun t => Or.inr ⟨0, γ.source⟩⟩ fun t => ?_
    exact IsPreconnected.union (γ t) (Metric.mem_ball_self hδ) (mem_range_self t)
      (convex_ball _ _).isPreconnected (isPreconnected_range γ.continuous)
  · intro z hz
    obtain ⟨t, ht⟩ := mem_iUnion.1 hz
    exact Metric.thickening_subset_cthickening _ _ (Metric.ball_subset_thickening (mem_range_self t) δ ht)

/-! ## §2. Scale one, uniformly over all canonical rules -/

/-- The tight profile of every cutoff sequence at radius `1` is `1/2` (the unit `ρ_n(1)` is `1`). -/
theorem o1fam_s10lProfile_one (p : Parameters) (ε : ℕ → Scale) : s10lProfile p ε 1 = 1 / 2 := by
  have h : s10lUnit p ε 1 = fun _ => 1 := by
    funext n
    rw [s10lUnit_of_pos p ε one_pos n]
    have e : (⟨(ε n).1 / 1, div_pos (ε n).2 one_pos⟩ : Scale) = ε n := Subtype.ext (div_one _)
    have ha : 0 < a p (ε n) := S11.a_pos (p := p) (ε n)
    rw [e, one_mul, div_self ha.ne']
  unfold s10lProfile
  rw [h, liminf_const]

/-- **The internal moment at scale one, uniformly over all canonical rules.** One order `q₀ > 0` such that for
every open connected `W ∋ x, y` and compact `K ⊇ W` there is ONE finite bound `M₀` for the `q₀`-th moment of the
internal distance in `K` between `x` and `y`, valid for every canonical rule. (`s19sv133_base_moment`'s proof,
where the bound is `c₁^{q₀}·M₀` with `c₁ = s10lProfile p ε 1 = 1/2` for every cutoff sequence `ε`.) -/
theorem o1fam_canonInternalMoment (p : Parameters) (hQ : 0 < Q p) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ W : TopologicalSpace.Opens (Space p.d), IsConnected (W : Set (Space p.d)) →
      ∀ x y : Space p.d, x ∈ W → y ∈ W → ∀ K : Set (Space p.d), IsCompact K →
        (W : Set (Space p.d)) ⊆ K → ∃ M₀ : ℝ≥0∞, M₀ ≠ ⊤ ∧ ∀ E' : Rule p, Canonical p E' →
          ∫⁻ g, (S19.pairInternal (E' g).toExtMetric K x y) ^ q₀
            ∂(HigherDimLQGMetric.normLGFLaw p.d) ≤ M₀ := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨-, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have est : UniformEstimates p := s09_uniformEstimates_holds p hQ
  obtain ⟨q, hq, hmom⟩ := S14.s10l_raw_upper_moment est
  refine ⟨q, hq, fun V hV x y hx hy K hK hVK => ?_⟩
  obtain ⟨M, hM, hbound⟩ := hmom V hV x y hx hy K hK hVK
  refine ⟨M, hM, fun E hcan => ?_⟩
  obtain ⟨hB, ε, C, hC, hEC⟩ := hcan
  set c₁ : ℝ := s10lProfile p ε 1 with hc₁def
  have hc₁v : c₁ = 1 / 2 := o1fam_s10lProfile_one p ε
  have hc₁0 : ENNReal.ofReal c₁ ≠ 0 := by
    rw [hc₁v]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hc₁1 : ENNReal.ofReal c₁ ^ q ≤ 1 :=
    ENNReal.rpow_le_one (by rw [hc₁v]; exact ENNReal.ofReal_le_one.2 (by norm_num)) hq.le
  have hbase := hbound ε C hC ⟨1, one_pos⟩ 0 K (by
    rintro _ ⟨u, hu, rfl⟩
    simpa using hu)
  have hxK : x ∈ K := hVK hx
  have hyK : y ∈ K := hVK hy
  have hmeasF := hC.2.2.2.1
  have hmapF : C.P.map C.field = HigherDimLQGMetric.normLGFLaw p.d := hC.2.2.2.2.1
  have hF : Measurable fun g : Distribution p.d => (S19.pairInternal (E g).toExtMetric K x y) ^ q :=
    (s19sv133_measurable_pairInternal hB hK x y).pow_const q
  have hsph : ∀ᵐ ω ∂C.P, HigherDimLQGMetric.sphereAvg (C.field ω) 1 0 = 0 := by
    refine ae_of_ae_map hmeasF.aemeasurable (p := fun g => HigherDimLQGMetric.sphereAvg g 1 0 = 0) ?_
    rw [hmapF]
    exact hnorm.2
  have hpt : ∀ᵐ ω ∂C.P, (S19.pairInternal (E (C.field ω)).toExtMetric K x y) ^ q =
      ENNReal.ofReal c₁ ^ q * ((C.metric ω).toExtMetric.weightedDistOn (fun _ => 1) K
        (0 + (⟨1, one_pos⟩ : Scale).1 • x, 0 + (⟨1, one_pos⟩ : Scale).1 • y) /
        ENNReal.ofReal (s10lProfile p ε (⟨1, one_pos⟩ : Scale).1 * Real.exp (p.ξ.1 *
          HigherDimLQGMetric.sphereAvg (C.field ω) (⟨1, one_pos⟩ : Scale).1 0))) ^ q := by
    filter_upwards [hEC, hsph] with ω hω hs
    have hs' : HigherDimLQGMetric.sphereAvg (C.field ω) (⟨1, one_pos⟩ : Scale).1 0 = 0 := hs
    rw [hs', mul_zero, Real.exp_zero, mul_one, ← ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    congr 1
    have hpi : S19.pairInternal (C.metric ω).toExtMetric K x y =
        (C.metric ω).toExtMetric.weightedDistOn (fun _ => 1) K (x, y) := by
      unfold S19.pairInternal
      simp only [hxK, hyK, and_self, dite_true]
      rw [weightedDistOn_one_eq_internalEDist]
      rfl
    have hc1 : s10lProfile p ε (⟨1, one_pos⟩ : Scale).1 = c₁ := rfl
    rw [hω, hpi, hc1, mul_comm, ENNReal.div_mul_cancel hc₁0 ENNReal.ofReal_ne_top]
    simp only [zero_add, one_smul]
  calc ∫⁻ g, (S19.pairInternal (E g).toExtMetric K x y) ^ q ∂(HigherDimLQGMetric.normLGFLaw p.d)
      = ∫⁻ ω, (S19.pairInternal (E (C.field ω)).toExtMetric K x y) ^ q ∂C.P := by
        rw [← hmapF, lintegral_map hF hmeasF]
    _ = ∫⁻ ω, ENNReal.ofReal c₁ ^ q * ((C.metric ω).toExtMetric.weightedDistOn (fun _ => 1) K
        (0 + (⟨1, one_pos⟩ : Scale).1 • x, 0 + (⟨1, one_pos⟩ : Scale).1 • y) /
        ENNReal.ofReal (s10lProfile p ε (⟨1, one_pos⟩ : Scale).1 * Real.exp (p.ξ.1 *
          HigherDimLQGMetric.sphereAvg (C.field ω) (⟨1, one_pos⟩ : Scale).1 0))) ^ q ∂C.P :=
        lintegral_congr_ae hpt
    _ = ENNReal.ofReal c₁ ^ q * ∫⁻ ω, ((C.metric ω).toExtMetric.weightedDistOn (fun _ => 1) K
        (0 + (⟨1, one_pos⟩ : Scale).1 • x, 0 + (⟨1, one_pos⟩ : Scale).1 • y) /
        ENNReal.ofReal (s10lProfile p ε (⟨1, one_pos⟩ : Scale).1 * Real.exp (p.ξ.1 *
          HigherDimLQGMetric.sphereAvg (C.field ω) (⟨1, one_pos⟩ : Scale).1 0))) ^ q ∂C.P :=
        lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top)
    _ ≤ ENNReal.ofReal c₁ ^ q * M := by gcongr
    _ ≤ 1 * M := by gcongr
    _ = M := one_mul M

/-- **The internal upper tail at scale one, uniformly over all canonical rules** (Markov on
`o1fam_canonInternalMoment`). -/
theorem o1fam_canonInternalTail (p : Parameters) (hQ : 0 < Q p)
    (W : TopologicalSpace.Opens (Space p.d)) (hW : IsConnected (W : Set (Space p.d)))
    {x y : Space p.d} (hx : x ∈ W) (hy : y ∈ W) {K : Set (Space p.d)} (hK : IsCompact K)
    (hWK : (W : Set (Space p.d)) ⊆ K) {q : ℝ} (hq : 0 < q) :
    ∃ M : ℝ, 0 < M ∧ ∀ E' : Rule p, Canonical p E' →
      i11Law p {g | ENNReal.ofReal M < S19.pairInternal (E' g).toExtMetric K x y} ≤
        ENNReal.ofReal q := by
  obtain ⟨q₀, hq₀, hmom⟩ := o1fam_canonInternalMoment p hQ
  obtain ⟨M₀, hM₀, hbound⟩ := hmom W hW x y hx hy K hK hWK
  set B : ℝ := M₀.toReal with hBdef
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  set M : ℝ := ((B + 1) / q) ^ (1 / q₀) with hMdef
  have hden : 0 < (B + 1) / q := by positivity
  have hM : 0 < M := Real.rpow_pos_of_pos hden _
  have hMq : M ^ q₀ = (B + 1) / q := by
    rw [hMdef, ← Real.rpow_mul hden.le, one_div_mul_cancel hq₀.ne', Real.rpow_one]
  refine ⟨M, hM, fun E' hE' => ?_⟩
  have hmeas : Measurable fun g : Distribution p.d =>
      (S19.pairInternal (E' g).toExtMetric K x y) ^ q₀ :=
    (s19sv133_measurable_pairInternal hE'.1 hK x y).pow_const q₀
  have hne : ENNReal.ofReal M ^ q₀ ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hM) ENNReal.ofReal_ne_top).ne'
  have hnt : ENNReal.ofReal M ^ q₀ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq₀.le ENNReal.ofReal_ne_top
  have hMq' : ENNReal.ofReal M ^ q₀ = ENNReal.ofReal ((B + 1) / q) := by
    rw [ENNReal.ofReal_rpow_of_pos hM, hMq]
  have hfin : M₀ ≤ ENNReal.ofReal q * ENNReal.ofReal ((B + 1) / q) := by
    rw [← ENNReal.ofReal_mul hq.le, show q * ((B + 1) / q) = B + 1 by field_simp]
    calc M₀ = ENNReal.ofReal B := (ENNReal.ofReal_toReal hM₀).symm
      _ ≤ ENNReal.ofReal (B + 1) := ENNReal.ofReal_le_ofReal (by linarith)
  calc i11Law p {g | ENNReal.ofReal M < S19.pairInternal (E' g).toExtMetric K x y}
      ≤ i11Law p {g | ENNReal.ofReal M ^ q₀ ≤ (S19.pairInternal (E' g).toExtMetric K x y) ^ q₀} :=
        measure_mono fun g hg => ENNReal.rpow_le_rpow (le_of_lt hg) hq₀.le
    _ ≤ (∫⁻ g, (S19.pairInternal (E' g).toExtMetric K x y) ^ q₀ ∂(i11Law p)) /
          ENNReal.ofReal M ^ q₀ :=
        meas_ge_le_lintegral_div hmeas.aemeasurable hne hnt
    _ ≤ M₀ / ENNReal.ofReal M ^ q₀ := ENNReal.div_le_div_right (hbound E' hE') _
    _ ≤ ENNReal.ofReal q := by
        rw [hMq', ENNReal.div_le_iff (by rw [hMq'.symm]; exact hne) ENNReal.ofReal_ne_top]
        exact hfin

/-! ## §3. Transport to scale `r` and centre `z` -/

/-- **The fixed-pair internal event** at `(r, z)`: the internal `E`-distance in the placed compact `z + r K` between
the placed points is at most `M · s_r(z)`. -/
def o1famIntEvent (p : Parameters) (E : Rule p) (c : ℝ → ℝ) (K : Set (Space p.d)) (M r : ℝ)
    (z u v : Space p.d) : Set (Distribution p.d) :=
  {h | S19.pairInternal (i11Metric E h) ((fun a => z + r • a) '' K) (z + r • u) (z + r • v) ≤
    ENNReal.ofReal (M * i11RawUnit p c r z h)}

/-- **At the origin**: the scale-one tail, uniform over canonical rules, transported by the rescaling identity. -/
theorem o1fam_intTail_zero (p : Parameters) {E : Rule p} {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) (K : Set (Space p.d)) (M : ℝ) (u v : Space p.d) {q : ℝ}
    (hunif : ∀ E' : Rule p, Canonical p E' →
      i11Law p {g | ENNReal.ofReal M < S19.pairInternal (E' g).toExtMetric K u v} ≤
        ENNReal.ofReal q)
    {r : ℝ} (hr : 0 < r) :
    i11Law p (o1famIntEvent p E c K M r 0 u v)ᶜ ≤ ENNReal.ofReal q := by
  obtain ⟨hcr, E', hE'c, -, hid⟩ := hc r hr
  have hTm := s19_measurable_normalizedDilation p r
  calc i11Law p (o1famIntEvent p E c K M r 0 u v)ᶜ
      ≤ i11Law p (s19NormalizedDilation p r ⁻¹'
          {g | ENNReal.ofReal M < S19.pairInternal (E' g).toExtMetric K u v}) := by
        refine measure_mono_ae (hid.mono fun h hh hbad => ?_)
        simp only [o1famIntEvent, mem_compl_iff, mem_ofPred_eq, not_le] at hbad
        simp only [mem_preimage, mem_ofPred_eq]
        set σ : ℝ := c r * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r 0) with hσ
        have hσ0 : 0 < σ := mul_pos hcr (Real.exp_pos _)
        let e : Space p.d ≃ Space p.d :=
          { toFun := fun a => 0 + r • a
            invFun := fun b => r⁻¹ • b
            left_inv := fun a => by
              simp only [zero_add, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
            right_inv := fun b => by
              simp only [zero_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul] }
        have hD : ∀ a b, (i11Metric E h) (e a, e b) =
            ENNReal.ofReal σ * (E' (s19NormalizedDilation p r h)).toExtMetric (a, b) := by
          intro a b
          have hab := hh a b
          change E h (0 + r • a, 0 + r • b) = _
          rw [zero_add, zero_add, hab, hσ, ENNReal.ofReal_mul hcr.le, mul_assoc]
          rfl
        have hle := s19sv133_pairInternal_le_of_similarity e hσ0 hD
          (subset_refl ((fun a => 0 + r • a) '' K)) u v
        have hunit : i11RawUnit p c r 0 h = σ := rfl
        rw [hunit, mul_comm M σ, ENNReal.ofReal_mul hσ0.le] at hbad
        have h2 := hbad.trans_le hle
        have hσ0' : ENNReal.ofReal σ ≠ 0 := by simpa using hσ0
        exact (ENNReal.mul_lt_mul_iff_right hσ0' ENNReal.ofReal_ne_top).mp h2
    _ ≤ (i11Law p).map (s19NormalizedDilation p r)
          {g | ENNReal.ofReal M < S19.pairInternal (E' g).toExtMetric K u v} :=
        Measure.le_map_apply hTm.aemeasurable _
    _ = i11Law p {g | ENNReal.ofReal M < S19.pairInternal (E' g).toExtMetric K u v} := by
        rw [s19_map_normalizedDilation p hr]
    _ ≤ ENNReal.ofReal q := hunif E' hE'c

/-- **One translation step for the internal event**: its failure probability at centre `z` is at most the one at
the origin. -/
theorem o1fam_intEvent_shift (p : Parameters) {E : Rule p} (hE : Canonical p E) (c : ℝ → ℝ)
    (K : Set (Space p.d)) (M : ℝ) {r : ℝ} (hr : 0 < r) (z u v : Space p.d) :
    i11Law p (o1famIntEvent p E c K M r z u v)ᶜ ≤ i11Law p (o1famIntEvent p E c K M r 0 u v)ᶜ := by
  have hsub : ∀ᵐ h ∂i11Law p, h ∈ (o1famIntEvent p E c K M r z u v)ᶜ →
      h ∈ tlShift z ⁻¹' (o1famIntEvent p E c K M r 0 u v)ᶜ := by
    filter_upwards [tl_canonical_shift p hE z, tl_ae_sphereAvg_shift p z z hr] with h hEh hu
    set l := Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h 1 z) with hl
    have hl0 : 0 < l := Real.exp_pos _
    have hunit : i11RawUnit p c r z h = l * i11RawUnit p c r 0 (tlShift z h) := by
      unfold i11RawUnit
      rw [hu, sub_self, mul_add, Real.exp_add]
      ring
    simp only [o1famIntEvent, mem_compl_iff, mem_preimage, mem_ofPred_eq, not_le]
    intro hbad
    let e : Space p.d ≃ Space p.d := Equiv.addRight z
    have hD : ∀ a b, (i11Metric E h) (e a, e b) =
        ENNReal.ofReal l * (i11Metric E (tlShift z h)) (a, b) := fun a b => hEh a b
    have himg : e '' ((fun a => 0 + r • a) '' K) ⊆ (fun a => z + r • a) '' K := by
      rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨a, ha, ?_⟩
      show z + r • a = (0 + r • a) + z
      rw [zero_add, add_comm]
    have hle := s19sv133_pairInternal_le_of_similarity e hl0 hD himg (0 + r • u) (0 + r • v)
    have heu : e (0 + r • u) = z + r • u := by
      show (0 + r • u) + z = z + r • u
      rw [zero_add, add_comm]
    have hev : e (0 + r • v) = z + r • v := by
      show (0 + r • v) + z = z + r • v
      rw [zero_add, add_comm]
    rw [heu, hev] at hle
    rw [hunit, show M * (l * i11RawUnit p c r 0 (tlShift z h)) =
      l * (M * i11RawUnit p c r 0 (tlShift z h)) by ring, ENNReal.ofReal_mul hl0.le] at hbad
    have h2 := hbad.trans_le hle
    have hl0' : ENNReal.ofReal l ≠ 0 := by simpa using hl0
    exact (ENNReal.mul_lt_mul_iff_right hl0' ENNReal.ofReal_ne_top).mp h2
  calc i11Law p (o1famIntEvent p E c K M r z u v)ᶜ
      ≤ i11Law p (tlShift z ⁻¹' (o1famIntEvent p E c K M r 0 u v)ᶜ) := measure_mono_ae hsub
    _ ≤ (i11Law p).map (tlShift z) (o1famIntEvent p E c K M r 0 u v)ᶜ :=
        Measure.le_map_apply (tl_measurable_shift z).aemeasurable _
    _ = i11Law p (o1famIntEvent p E c K M r 0 u v)ᶜ := by rw [tl_map_shift p z]

/-- **The fixed-pair internal tail, uniform in scale and centre.** -/
theorem o1fam_intTail (p : Parameters) (hQ : 0 < Q p) {E : Rule p} (hE : Canonical p E)
    {c : ℝ → ℝ} (hc : I11RescalingProfile p E c)
    (W : TopologicalSpace.Opens (Space p.d)) (hW : IsConnected (W : Set (Space p.d)))
    {x y : Space p.d} (hx : x ∈ W) (hy : y ∈ W) {K : Set (Space p.d)} (hK : IsCompact K)
    (hWK : (W : Set (Space p.d)) ⊆ K) {q : ℝ} (hq : 0 < q) :
    ∃ M : ℝ, 0 < M ∧ ∀ r : ℝ, 0 < r → ∀ z : Space p.d,
      i11Law p (o1famIntEvent p E c K M r z x y)ᶜ ≤ ENNReal.ofReal q := by
  obtain ⟨M, hM, hunif⟩ := o1fam_canonInternalTail p hQ W hW hx hy hK hWK hq
  exact ⟨M, hM, fun r hr z =>
    (o1fam_intEvent_shift p hE c K M hr z x y).trans (o1fam_intTail_zero p hc K M x y hunif hr)⟩

/-! ## §4. Routes and the fixed-pair tails (B2) -/

/-- **An internal distance below `L` gives a confined route.** -/
theorem o1fam_route_of_pairInternal {d : ℕ} (A : ExtMetric (Space d)) {K S : Set (Space d)}
    (hKS : K ⊆ S) {x y : Space d} {L : ℝ≥0∞} (h : S19.pairInternal A K x y < L) :
    O1Route A S x y L := by
  unfold S19.pairInternal at h
  split_ifs at h with hxy
  · unfold ExtMetric.internal LQGMetric.MetricGeometry.internalEDist at h
    obtain ⟨⟨γ, hγ⟩, hlen⟩ := iInf_lt_iff.mp h
    refine ⟨γ, fun t => ?_, hlen.le⟩
    obtain ⟨k, hk, hkt⟩ := hγ t
    rw [← hkt]
    exact hKS hk
  · exact absurd h (not_lt.2 le_top)

/-- **(B2) Fixed-pair upper tails, uniform in scale and centre** (`O1PairTails`, the split's exact statement). -/
theorem o1fam_pairTails (p : Parameters) (hQ : 0 < Q p) {E : Rule p} (hE : Canonical p E)
    {c : ℝ → ℝ} (hc : I11RescalingProfile p E c) : O1PairTails p E c := by
  intro L pr hpr q hq
  set q' : ℝ := q / (L + 1) with hq'def
  have hq' : 0 < q' := by positivity
  have key : ∀ l, ∃ M : ℝ, ∀ (J : ℤ) (w : Space p.d),
      i11Law p (o1PairEvent p E c (pr l).1 (pr l).2.1 (pr l).2.2 M J w)ᶜ ≤ ENNReal.ofReal q' := by
    intro l
    obtain ⟨hVo, hVc, -, hx, hy⟩ := hpr l
    obtain ⟨W, K, hW, hxW, hyW, hK, hWK, hKV⟩ := o1fam_buffer hVo hVc hx hy
    obtain ⟨M, hM, htail⟩ := o1fam_intTail p hQ hE hc W hW hxW hyW hK hWK hq'
    refine ⟨2 * M, fun J w => ?_⟩
    have hR : (0 : ℝ) < (64 : ℝ) ^ J := zpow_pos (by norm_num) J
    refine le_trans (measure_mono ?_) (htail _ hR w)
    intro h hh hbad
    apply hh
    have hcR : 0 < c ((64 : ℝ) ^ J) := (hc _ hR).1
    have hunit : 0 < i11RawUnit p c ((64 : ℝ) ^ J) w h := mul_pos hcR (Real.exp_pos _)
    have hlt : ENNReal.ofReal (M * i11RawUnit p c ((64 : ℝ) ^ J) w h) <
        ENNReal.ofReal (2 * M * i11RawUnit p c ((64 : ℝ) ^ J) w h) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith)
    exact o1fam_route_of_pairInternal (i11Metric E h) (image_mono hKV) (lt_of_le_of_lt hbad hlt)
  choose Ml hMl using key
  refine ⟨Ml, fun J w => ?_⟩
  rw [compl_iInter]
  calc i11Law p (⋃ l, (o1PairEvent p E c (pr l).1 (pr l).2.1 (pr l).2.2 (Ml l) J w)ᶜ)
      ≤ ∑ l, i11Law p (o1PairEvent p E c (pr l).1 (pr l).2.1 (pr l).2.2 (Ml l) J w)ᶜ :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _l : Fin L, ENNReal.ofReal q' := Finset.sum_le_sum fun l _ => hMl l J w
    _ = ENNReal.ofReal ((L : ℝ) * q') := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal q := by
        apply ENNReal.ofReal_le_ofReal
        rw [hq'def, mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.o1fam_buffer
#print axioms PositiveQMetric.o1fam_s10lProfile_one
#print axioms PositiveQMetric.o1fam_canonInternalMoment
#print axioms PositiveQMetric.o1fam_canonInternalTail
#print axioms PositiveQMetric.o1fam_intTail_zero
#print axioms PositiveQMetric.o1fam_intEvent_shift
#print axioms PositiveQMetric.o1fam_intTail
#print axioms PositiveQMetric.o1fam_route_of_pairInternal
#print axioms PositiveQMetric.o1fam_pairTails
