import GMCTilings.Voronoi.Conductance

/-!
# The facet Jacobian (T3, Proposition 4.2)

For a unit vector `n`, Lebesgue measure splits along `n`: `lintegral_decomp`. With W5's cylinder formula for the facet measure (`condF`), this gives `lintegral_cyl`: the integral over
the cylinder of height `ρ` over the slice at height `c`.

**The Jacobian.** `lintegral_facet_le`: for `κ ≤ d - 2` and `g ≥ 0` measurable,
`∫ dw |w-v|^{-2-κ} ∫_{t(x) ∈ [0,1]} g(foot(v,w,x)) dx ≤ 2^{d-1-κ} |S^{d-1}| ∫ g(y) |y-v|^{d-2-κ} dy`.
By the cylinder formula the inner integral is `|w-v|` times the integral of `g` over the bisector of `v, w`, so this is `∫ dw |w-v|^{-1-κ} ∫_{H_{v,w}} g dH^{d-1}`.

This replaces the blueprint's coordinates `(x, e, u, y)` and `(R, a, ζ)`: polar coordinates in `w` around `v`, then Fubini along the normal `e`. Its angular integral is bounded by `|S^{d-1}|`,
and the blueprint's Beta integral does not appear. (The blueprint's domain is `D₀`, so only an upper bound is needed.)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Metric Module
open scoped ENNReal NNReal RealInnerProductSpace

namespace GMCTilings.Normalizer

open BouRabeeGwynne GMCTilings.Voronoi

variable {d : ℕ}

/-! ### Slices along a unit vector -/

section Slice

variable {n : Euc d}

/-- The integral of `G` over the hyperplane `n^⊥ + c n`. -/
noncomputable def sliceB (G : Euc d → ℝ≥0∞) (n : Euc d) (c : ℝ) : ℝ≥0∞ := ∫⁻ p : ↥(ℝ ∙ n)ᗮ, G (p + c • n)

lemma measurable_sliceB {G : Euc d → ℝ≥0∞} (hG : Measurable G) (n : Euc d) : Measurable (sliceB G n) := by
  have : Measurable fun q : ℝ × ↥(ℝ ∙ n)ᗮ => G ((q.2 : Euc d) + q.1 • n) :=
    hG.comp ((measurable_subtype_coe.comp measurable_snd).add (measurable_fst.smul_const n))
  exact this.lintegral_prod_right'

/-- **Lebesgue measure along `n`.** -/
theorem lintegral_decomp (hn : ‖n‖ = 1) {G : Euc d → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y, G y = ∫⁻ u : ℝ, ∫⁻ p : ↥(ℝ ∙ n)ᗮ, G (u • n + p) := by
  set s : Submodule ℝ (Euc d) := ℝ ∙ n with hs
  have h1 : MeasurePreserving (s.measurableEquivProd (0 : Euc d)) (volume : Measure (Euc d)) (volume.prod volume) := by
    have h := s.measurePreserving_measurableEquivProd (0 : Euc d)
    rwa [finrank_euclideanSpace_fin, EuclideanSpace.euclideanHausdorffMeasure_eq_volume, Measure.volume_eq_prod] at h
  have h2 : ∫⁻ y, G y = ∫⁻ q : s × sᗮ, G ((q.1 : Euc d) + q.2) ∂(volume.prod volume) := by
    have h3 := h1.symm.lintegral_comp hG
    rw [← h3]
    refine lintegral_congr fun q => ?_
    simp [Submodule.measurableEquivProd_symm_apply]
  have hm : Measurable fun q : s × sᗮ => G ((q.1 : Euc d) + q.2) :=
    hG.comp ((measurable_subtype_coe.comp measurable_fst).add (measurable_subtype_coe.comp measurable_snd))
  rw [h2, lintegral_prod _ hm.aemeasurable]
  -- `ℝ ≃ₗᵢ ℝ ∙ n`
  have h4 := (LinearIsometryEquiv.toSpanUnitSingleton n hn).measurePreserving
  have hm' : Measurable fun a : s => ∫⁻ p : sᗮ, G ((a : Euc d) + p) := hm.lintegral_prod_right'
  rw [← h4.lintegral_comp hm']
  refine lintegral_congr fun u => ?_
  simp [LinearIsometryEquiv.toSpanUnitSingleton_apply]

lemma inner_smul_add_perp (hn : ‖n‖ = 1) (u : ℝ) (p : ↥(ℝ ∙ n)ᗮ) : ⟪n, u • n + (p : Euc d)⟫ = u := by
  have hp : ⟪n, (p : Euc d)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 p.2
  rw [inner_add_right, inner_smul_right, hp, real_inner_self_eq_norm_sq, hn]
  ring

/-- The cylinder of parameters `[a, b]` over the slice at height `c`. -/
theorem lintegral_cyl (hn : ‖n‖ = 1) {G : Euc d → ℝ≥0∞} (hG : Measurable G) (a b c : ℝ) :
    ∫⁻ x, {x : Euc d | ⟪n, x⟫ ∈ Icc a b}.indicator (fun x => G (x - ⟪n, x⟫ • n + c • n)) x =
      ENNReal.ofReal (b - a) * sliceB G n c := by
  have hset : MeasurableSet {x : Euc d | ⟪n, x⟫ ∈ Icc a b} :=
    (measurable_const.inner measurable_id) measurableSet_Icc
  have hm : Measurable ({x : Euc d | ⟪n, x⟫ ∈ Icc a b}.indicator fun x => G (x - ⟪n, x⟫ • n + c • n)) := by
    refine Measurable.indicator (hG.comp ?_) hset
    exact (measurable_id.sub ((measurable_const.inner measurable_id).smul_const n)).add_const _
  rw [lintegral_decomp hn hm]
  have hu : ∀ u : ℝ, ∫⁻ p : ↥(ℝ ∙ n)ᗮ, {x : Euc d | ⟪n, x⟫ ∈ Icc a b}.indicator (fun x => G (x - ⟪n, x⟫ • n + c • n)) (u • n + p) =
      (Icc a b).indicator (fun _ => sliceB G n c) u := by
    intro u
    by_cases h : u ∈ Icc a b
    · rw [indicator_of_mem h, sliceB]
      refine lintegral_congr fun p => ?_
      have hmem : (u • n + (p : Euc d)) ∈ {x : Euc d | ⟪n, x⟫ ∈ Icc a b} := by
        show ⟪n, u • n + (p : Euc d)⟫ ∈ Icc a b
        rwa [inner_smul_add_perp hn]
      rw [indicator_of_mem hmem, inner_smul_add_perp hn]
      congr 2
      abel
    · rw [indicator_of_notMem h]
      refine (lintegral_congr fun p => ?_).trans lintegral_zero
      have hmem : (u • n + (p : Euc d)) ∉ {x : Euc d | ⟪n, x⟫ ∈ Icc a b} := by
        show ¬ ⟪n, u • n + (p : Euc d)⟫ ∈ Icc a b
        rwa [inner_smul_add_perp hn]
      exact indicator_of_notMem hmem _
  simp_rw [hu]
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, mul_comm]

theorem lintegral_eq_lintegral_sliceB (hn : ‖n‖ = 1) {G : Euc d → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y, G y = ∫⁻ c : ℝ, sliceB G n c := by
  rw [lintegral_decomp hn hG]
  refine lintegral_congr fun u => lintegral_congr fun p => ?_
  rw [add_comm]

/-- The weight `⟪n,y⟫^a` under the slices. -/
theorem lintegral_rpow_sliceB_le (hn : ‖n‖ = 1) {G : Euc d → ℝ≥0∞} (hG : Measurable G) {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ c in Ioi (0 : ℝ), ENNReal.ofReal (c ^ a) * sliceB G n c ≤ ∫⁻ y, ENNReal.ofReal (‖y‖ ^ a) * G y := by
  set G' : Euc d → ℝ≥0∞ := fun y => {y : Euc d | 0 < ⟪n, y⟫}.indicator (fun y => ENNReal.ofReal (⟪n, y⟫ ^ a) * G y) y with hG'
  have hset : MeasurableSet {y : Euc d | 0 < ⟪n, y⟫} := measurableSet_lt measurable_const (measurable_const.inner measurable_id)
  have hG'm : Measurable G' := by
    refine Measurable.indicator ?_ hset
    refine (ENNReal.measurable_ofReal.comp ?_).mul hG
    exact (measurable_const.inner measurable_id).pow_const a
  have hinner : ∀ (c : ℝ) (p : ↥(ℝ ∙ n)ᗮ), ⟪n, (p : Euc d) + c • n⟫ = c := fun c p => by
    rw [add_comm, inner_smul_add_perp hn]
  have hs : ∀ c : ℝ, sliceB G' n c = (Ioi (0 : ℝ)).indicator (fun c => ENNReal.ofReal (c ^ a) * sliceB G n c) c := by
    intro c
    by_cases hc : c ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hc, sliceB, sliceB, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun p => ?_
      have hmem : ((p : Euc d) + c • n) ∈ {y : Euc d | 0 < ⟪n, y⟫} := by
        show 0 < ⟪n, (p : Euc d) + c • n⟫
        rw [hinner]
        exact hc
      simp only [hG']
      rw [indicator_of_mem hmem, hinner]
    · rw [indicator_of_notMem hc, sliceB]
      refine (lintegral_congr fun p => ?_).trans lintegral_zero
      have hmem : ((p : Euc d) + c • n) ∉ {y : Euc d | 0 < ⟪n, y⟫} := by
        show ¬ 0 < ⟪n, (p : Euc d) + c • n⟫
        rw [hinner]
        exact hc
      simp only [hG']
      exact indicator_of_notMem hmem _
  calc ∫⁻ c in Ioi (0 : ℝ), ENNReal.ofReal (c ^ a) * sliceB G n c
      = ∫⁻ c : ℝ, sliceB G' n c := by
        simp_rw [hs]
        rw [lintegral_indicator measurableSet_Ioi]
    _ = ∫⁻ y, G' y := (lintegral_eq_lintegral_sliceB hn hG'm).symm
    _ ≤ ∫⁻ y, ENNReal.ofReal (‖y‖ ^ a) * G y := by
        refine lintegral_mono fun y => ?_
        simp only [hG']
        by_cases hy : y ∈ {y : Euc d | 0 < ⟪n, y⟫}
        · rw [indicator_of_mem hy]
          have hy' : 0 < ⟪n, y⟫ := hy
          have h1 : ⟪n, y⟫ ≤ ‖y‖ := by
            have := real_inner_le_norm n y
            rwa [hn, one_mul] at this
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hy'.le h1 ha)) _
        · rw [indicator_of_notMem hy]
          exact zero_le

end Slice

/-! ### Polar coordinates -/

/-- **Polar coordinates**, in `ℝ≥0∞`. -/
theorem lintegral_polar (hd : 1 ≤ d) {F : Euc d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F w = ∫⁻ n : sphere (0 : Euc d) 1, (∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (finrank ℝ (Euc d) - 1)) * F (ρ • (n : Euc d)))
      ∂(volume : Measure (Euc d)).toSphere := by
  have hmp := (volume : Measure (Euc d)).measurePreserving_homeomorphUnitSphereProd
  have h0 : ∫⁻ w, F w = ∫⁻ w : ({0}ᶜ : Set (Euc d)), F w ∂(volume : Measure (Euc d)).comap (↑) := by
    have : NeZero d := ⟨by omega⟩
    have hae : ∀ᵐ x : Euc d, x ∈ ({0}ᶜ : Set (Euc d)) := compl_mem_ae_iff.2 (measure_singleton 0)
    rw [lintegral_subtype_comap (measurableSet_singleton (0 : Euc d)).compl, Measure.restrict_eq_self_of_ae_mem hae]
  have hsymm := hmp.symm (homeomorphUnitSphereProd (Euc d)).toMeasurableEquiv
  rw [h0]
  have hFm : Measurable fun w : ({0}ᶜ : Set (Euc d)) => F w := hF.comp measurable_subtype_coe
  rw [← hsymm.lintegral_comp hFm]
  have hm : Measurable fun q : sphere (0 : Euc d) 1 × Ioi (0 : ℝ) => F (q.2.1 • (q.1 : Euc d)) :=
    hF.comp ((measurable_subtype_coe.comp measurable_snd).smul (measurable_subtype_coe.comp measurable_fst))
  have hc : ∀ q : sphere (0 : Euc d) 1 × Ioi (0 : ℝ),
      F (((homeomorphUnitSphereProd (Euc d)).toMeasurableEquiv.symm q : ({0}ᶜ : Set (Euc d))) : Euc d) = F (q.2.1 • (q.1 : Euc d)) := by
    intro q
    rfl
  simp_rw [hc]
  rw [lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun n => ?_
  have hmn : Measurable fun ρ : ℝ => F (ρ • (n : Euc d)) := hF.comp (measurable_id.smul_const _)
  have hmn' : Measurable fun y : Ioi (0 : ℝ) => F ((y : ℝ) • (n : Euc d)) := hmn.comp measurable_subtype_coe
  show (∫⁻ y : Ioi (0 : ℝ), F ((y : ℝ) • (n : Euc d)) ∂(Measure.volumeIoiPow (finrank ℝ (Euc d) - 1))) = _
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hmn',
    ← lintegral_subtype_comap measurableSet_Ioi (fun ρ : ℝ => ENNReal.ofReal (ρ ^ (finrank ℝ (Euc d) - 1)) * F (ρ • (n : Euc d)))]
  rfl

/-! ### The cylinder of `v, w` and the Jacobian -/

/-- The parameter of `x` along the segment direction: the cylinder over the bisector of `v`, `w` is `{t ∈ [0,1]}`. -/
noncomputable def cylT (v w x : Euc d) : ℝ := ⟪w - v, x⟫ / ⟪w - v, w - v⟫

lemma measurable_cylT {P : Type*} [MeasurableSpace P] {V W X : P → Euc d} (hV : Measurable V) (hW : Measurable W)
    (hX : Measurable X) : Measurable fun p => cylT (V p) (W p) (X p) := by
  unfold cylT
  have he := hW.sub hV
  exact (he.inner hX).div (he.inner he)

/-- The foot point, and the cylinder, in the coordinates `w = v + ρ n`. -/
lemma footPoint_add_smul {v n : Euc d} (hn : ‖n‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) (x : Euc d) :
    footPoint v (v + ρ • n) x = (x - ⟪n, x⟫ • n + (ρ / 2) • n) + v := by
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have h1 : v + ρ • n - v = ρ • n := by abel
  have ht : ⟪ρ • n, x⟫ / ⟪ρ • n, ρ • n⟫ = ⟪n, x⟫ / ρ := by
    rw [inner_smul_left, inner_smul_left, inner_smul_right, hnn]
    simp only [conj_trivial, mul_one]
    field_simp
  unfold footPoint
  rw [h1, ht, smul_smul, div_mul_cancel₀ _ hρ.ne']
  have e : (1 / 2 : ℝ) • (v + (v + ρ • n)) = v + (ρ / 2) • n := by module
  rw [e]
  abel

lemma cylT_add_smul {v n : Euc d} (hn : ‖n‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) (x : Euc d) :
    cylT v (v + ρ • n) x ∈ Icc (0 : ℝ) 1 ↔ ⟪n, x⟫ ∈ Icc 0 ρ := by
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have h1 : v + ρ • n - v = ρ • n := by abel
  have ht : cylT v (v + ρ • n) x = ⟪n, x⟫ / ρ := by
    unfold cylT
    rw [h1, inner_smul_left, inner_smul_left, inner_smul_right, hnn]
    simp only [conj_trivial, mul_one]
    field_simp
  rw [ht, mem_Icc, mem_Icc, le_div_iff₀ hρ, div_le_iff₀ hρ, zero_mul, one_mul]

/-- The inner integral: the cylinder of height `ρ` over the bisector. -/
theorem lintegral_cylinder_eq {v n : Euc d} (hn : ‖n‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) {g : Euc d → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, {x | cylT v (v + ρ • n) x ∈ Icc (0 : ℝ) 1}.indicator (fun x => g (footPoint v (v + ρ • n) x)) x =
      ENNReal.ofReal ρ * sliceB (fun y => g (y + v)) n (ρ / 2) := by
  have hG : Measurable fun y => g (y + v) := hg.comp (measurable_id.add_const v)
  have h := lintegral_cyl hn hG 0 ρ (ρ / 2)
  rw [sub_zero] at h
  rw [← h]
  refine lintegral_congr fun x => ?_
  by_cases hx : ⟪n, x⟫ ∈ Icc 0 ρ
  · have h1 : x ∈ {x | cylT v (v + ρ • n) x ∈ Icc (0 : ℝ) 1} := (cylT_add_smul hn hρ x).2 hx
    rw [indicator_of_mem h1, indicator_of_mem (show x ∈ {x : Euc d | ⟪n, x⟫ ∈ Icc 0 ρ} from hx), footPoint_add_smul hn hρ]
  · have h1 : x ∉ {x | cylT v (v + ρ • n) x ∈ Icc (0 : ℝ) 1} := fun h' => hx ((cylT_add_smul hn hρ x).1 h')
    rw [indicator_of_notMem h1, indicator_of_notMem (show x ∉ {x : Euc d | ⟪n, x⟫ ∈ Icc 0 ρ} from hx)]

/-- **The facet Jacobian.** -/
theorem lintegral_facet_le (hd : 1 ≤ d) {κ : ℝ} (hκ : κ ≤ d - 2) {g : Euc d → ℝ≥0∞} (hg : Measurable g) (v : Euc d) :
    ∫⁻ w, ENNReal.ofReal (‖w - v‖ ^ (-2 - κ)) *
        ∫⁻ x, {x | cylT v w x ∈ Icc (0 : ℝ) 1}.indicator (fun x => g (footPoint v w x)) x ≤
      ENNReal.ofReal (2 ^ ((d : ℝ) - 1 - κ)) * (volume : Measure (Euc d)).toSphere univ *
        ∫⁻ y, ENNReal.ofReal (‖y - v‖ ^ ((d : ℝ) - 2 - κ)) * g y := by
  set a : ℝ := (d : ℝ) - 2 - κ with ha
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  set G : Euc d → ℝ≥0∞ := fun y => g (y + v) with hG
  have hGm : Measurable G := hg.comp (measurable_id.add_const v)
  -- the function of `w - v`
  set F : Euc d → ℝ≥0∞ := fun u => ENNReal.ofReal (‖u‖ ^ (-2 - κ)) *
      ∫⁻ x, {x | cylT v (v + u) x ∈ Icc (0 : ℝ) 1}.indicator (fun x => g (footPoint v (v + u) x)) x with hF
  have hFm : Measurable F := by
    refine (ENNReal.measurable_ofReal.comp (measurable_norm.pow_const _)).mul ?_
    have hA : MeasurableSet {q : Euc d × Euc d | cylT v (v + q.1) q.2 ∈ Icc (0 : ℝ) 1} :=
      (measurable_cylT measurable_const (measurable_const.add measurable_fst) measurable_snd) measurableSet_Icc
    have hm : Measurable fun q : Euc d × Euc d => {q : Euc d × Euc d | cylT v (v + q.1) q.2 ∈ Icc (0 : ℝ) 1}.indicator
        (fun q => g (footPoint v (v + q.1) q.2)) q :=
      Measurable.indicator (hg.comp (measurable_footPoint measurable_const (measurable_const.add measurable_fst) measurable_snd)) hA
    exact hm.lintegral_prod_right'
  have htr : ∫⁻ w, ENNReal.ofReal (‖w - v‖ ^ (-2 - κ)) *
      ∫⁻ x, {x | cylT v w x ∈ Icc (0 : ℝ) 1}.indicator (fun x => g (footPoint v w x)) x = ∫⁻ u, F u := by
    have := lintegral_sub_right_eq_self (μ := (volume : Measure (Euc d))) F v
    rw [← this]
    refine lintegral_congr fun w => ?_
    simp only [hF, add_sub_cancel]
  rw [htr, lintegral_polar hd hFm]
  have hdim : finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin
  -- one direction
  have hone : ∀ n : sphere (0 : Euc d) 1, ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (finrank ℝ (Euc d) - 1)) * F (ρ • (n : Euc d)) ≤
      ENNReal.ofReal (2 ^ ((d : ℝ) - 1 - κ)) * ∫⁻ y, ENNReal.ofReal (‖y‖ ^ a) * G y := by
    intro n
    have hn : ‖(n : Euc d)‖ = 1 := by simp
    have hpt : ∀ ρ ∈ Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (finrank ℝ (Euc d) - 1)) * F (ρ • (n : Euc d)) =
        ENNReal.ofReal (ρ ^ a) * sliceB G n (ρ / 2) := by
      intro ρ hρ
      have hρ0 : (0 : ℝ) < ρ := hρ
      simp only [hF]
      rw [lintegral_cylinder_eq hn hρ0 hg, norm_smul, hn, mul_one, Real.norm_of_nonneg hρ0.le, hdim, ← mul_assoc, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      have e1 : ρ ^ (d - 1) = ρ ^ ((d : ℝ) - 1) := by
        rw [← Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_one]
      nth_rewrite 3 [← Real.rpow_one ρ]
      rw [e1, ← Real.rpow_add hρ0, ← Real.rpow_add hρ0, ha]
      congr 1
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hpt]
    -- `ρ = 2c`
    have hd2 : ∀ c ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun c : ℝ => 2 * c) 2 (Ioi 0) c := fun c _ => by
      simpa using ((hasDerivAt_id c).const_mul (2 : ℝ)).hasDerivWithinAt
    have hinj : InjOn (fun c : ℝ => 2 * c) (Ioi 0) := fun x _ y _ h => by
      simpa using h
    have himg : (fun c : ℝ => 2 * c) '' Ioi 0 = Ioi 0 := by
      ext t
      constructor
      · rintro ⟨c, hc, rfl⟩
        exact mul_pos two_pos (show (0 : ℝ) < c from hc)
      · intro ht
        exact ⟨t / 2, half_pos (show (0 : ℝ) < t from ht), by simp only; ring⟩
    have hsub := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd2 hinj
      (fun ρ => ENNReal.ofReal (ρ ^ a) * sliceB G n (ρ / 2))
    rw [himg] at hsub
    rw [hsub]
    have hpt2 : ∀ c ∈ Ioi (0 : ℝ), ENNReal.ofReal |2| * (ENNReal.ofReal ((2 * c) ^ a) * sliceB G n (2 * c / 2)) =
        ENNReal.ofReal (2 ^ ((d : ℝ) - 1 - κ)) * (ENNReal.ofReal (c ^ a) * sliceB G n c) := by
      intro c hc
      have hc0 : (0 : ℝ) < c := hc
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        mul_div_cancel_left₀ c (two_ne_zero)]
      congr 2
      rw [Real.mul_rpow two_pos.le hc0.le, ← mul_assoc, abs_of_pos two_pos]
      congr 1
      nth_rewrite 1 [← Real.rpow_one (2 : ℝ)]
      rw [← Real.rpow_add two_pos, ha]
      congr 1
      ring
    have hmc : Measurable fun c : ℝ => ENNReal.ofReal (c ^ a) * sliceB G n c :=
      (by fun_prop : Measurable fun c : ℝ => ENNReal.ofReal (c ^ a)).mul (measurable_sliceB hGm n)
    rw [setLIntegral_congr_fun measurableSet_Ioi hpt2, lintegral_const_mul _ hmc]
    exact mul_le_mul_right (lintegral_rpow_sliceB_le hn hGm ha0) _
  have hy : ∫⁻ y, ENNReal.ofReal (‖y‖ ^ a) * G y = ∫⁻ y, ENNReal.ofReal (‖y - v‖ ^ a) * g y := by
    have hm : Measurable fun y => ENNReal.ofReal (‖y - v‖ ^ a) * g y :=
      (ENNReal.measurable_ofReal.comp ((measurable_id.sub_const v).norm.pow_const a)).mul hg
    have := lintegral_add_right_eq_self (μ := (volume : Measure (Euc d))) (fun y => ENNReal.ofReal (‖y - v‖ ^ a) * g y) v
    rw [← this]
    refine lintegral_congr fun y => ?_
    simp only [hG, add_sub_cancel_right]
  rw [← hy]
  calc _ ≤ ∫⁻ _ : sphere (0 : Euc d) 1, (ENNReal.ofReal (2 ^ ((d : ℝ) - 1 - κ)) * ∫⁻ y, ENNReal.ofReal (‖y‖ ^ a) * G y)
          ∂(volume : Measure (Euc d)).toSphere := lintegral_mono hone
    _ = _ := by
        rw [lintegral_const]
        ring

end GMCTilings.Normalizer
