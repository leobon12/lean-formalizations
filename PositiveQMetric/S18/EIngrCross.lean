import PositiveQMetric.S18.EscC7

/-!
# E-Ingr (1): a lower-crossing tail with a polynomial rate (`ecross_rate`)

Ingredient (1) of the escape-shell repair (AUD-KT-1 F1, AUD-KT-2 F1 §4.3; ruling Q69): the
`D`-lower crossing of the middle shell `[s, 2s]` around `z` is below `δ·c(s)·e^{ξ h_s(z)}` with
probability at most `C·δ^κ`, uniformly in the scale `s`, the centre `z` and `δ > 0`, for **every**
exponent `κ > 0` (Lemma 13.2's negative moments, paper 2818–2853, read as a rate).

The fixed-quantile forms in Lean (`c7r_crossD`, `s21sq_canonical_annulus_uniformA`) are
"`∀ q ∃ ℓ`". Their proof already runs through one Markov inequality on an inverse moment of order
one of the LFPP boundary crossing (`XferS11InputsA.I2c = S11InverseCrossingLFPP`, which gives
inverse moments of **every** order `κ > 0`, uniformly in the cutoff). Running the same proof at
order `κ` and keeping `ℓ` free gives the rate:

* `eingr_canonical_annulus_rate`: at radius one, uniformly over **every** canonical rule,
  `P(some pair on {ρ = a} × {ρ = b} has E'-distance < ℓ) ≤ K·ℓ^κ` for all `ℓ > 0`;
* `eingr_canonical_annulus_rate_of_profile`: at every radius `R`, in the unit `c_R e^{ξ h_R(0)}`
  of a rescaling profile (the rescaling identity and the invariance of the pinned law under
  `s19NormalizedDilation`, as `s21sq_canonical_annulus_of_profileA`);
* **`ecross_rateD`**: at every centre `z` (translation, `c7r_crossEvent_le`), for the middle shell
  `[s, 2s]`, in `D`'s own profile unit `i11RawUnit p c s z`;
* **`ecross_rateAll`**: in `E`'s profile unit, the crossing in `D` (the profile bridge
  `c7r_profileBridge_holds`, `c ≤ Kc·cD`; the constant becomes `C·Kc^κ`);
* **`ecross_rate`**: the literal target (some `κ > 0`, all `δ ∈ (0, 1]`);
* `ecross_rate_grid`, `ecross_rate_meso_grid`: the union over a finite family of centres, and at
  the mesoscopic shell `s = t18MesoRadius R (c7Nν ε ν)/2` of `S18/EscC7.lean`.
-/

set_option autoImplicit false
noncomputable section

namespace PositiveQMetric

open Set Filter Topology MeasureTheory
open scoped _root_.ENNReal
open Assembly Interfaces S11

attribute [local instance] epigraphBorel

variable {p : Parameters}

/-! ## §1. Radius one, uniformly over canonical rules, with a rate -/

/-- **Markov at order `κ` on an inverse moment** (ENNReal form): if `∫ X^{-κ} ≤ K₀` then
`P(X < ofReal (2ℓ)) ≤ ofReal (K₀.toReal · 2^κ · ℓ^κ)`. -/
theorem eingr_markov_inv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ≥0∞}
    (hX : Measurable X) {κ ℓ : ℝ} (hκ : 0 < κ) (hℓ : 0 < ℓ) {K₀ : ℝ≥0∞} (hK₀ : K₀ ≠ ∞)
    (hmom : ∫⁻ ω, X ω ^ (-κ) ∂μ ≤ K₀) :
    μ {ω | X ω < ENNReal.ofReal (2 * ℓ)} ≤
      ENNReal.ofReal (K₀.toReal * (2 : ℝ) ^ κ * ℓ ^ κ) := by
  set t : ℝ≥0∞ := ENNReal.ofReal (2 * ℓ) with ht_def
  have ht0 : t ≠ 0 := by
    rw [ht_def, ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have httop : t ≠ ∞ := ENNReal.ofReal_ne_top
  have hsub : {ω | X ω < t} ⊆ {ω | t ^ (-κ) ≤ X ω ^ (-κ)} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hω.le hκ.le)
  have hne0 : t ^ (-κ) ≠ 0 := by
    rw [ne_eq, ENNReal.rpow_eq_zero_iff]
    push Not
    exact ⟨fun h => absurd h ht0, fun h => absurd h httop⟩
  have hnetop : t ^ (-κ) ≠ ∞ := by
    rw [ne_eq, ENNReal.rpow_eq_top_iff]
    push Not
    exact ⟨fun h => absurd h ht0, fun _ => by linarith⟩
  calc μ {ω | X ω < t} ≤ μ {ω | t ^ (-κ) ≤ X ω ^ (-κ)} := measure_mono hsub
    _ ≤ (∫⁻ ω, X ω ^ (-κ) ∂μ) / t ^ (-κ) :=
        meas_ge_le_lintegral_div (hX.pow_const _).aemeasurable hne0 hnetop
    _ ≤ K₀ / t ^ (-κ) := by gcongr
    _ = K₀ * t ^ κ := by
        rw [div_eq_mul_inv, ENNReal.rpow_neg, inv_inv]
    _ = ENNReal.ofReal (K₀.toReal * (2 : ℝ) ^ κ * ℓ ^ κ) := by
        rw [ht_def, ENNReal.ofReal_rpow_of_nonneg (by positivity) hκ.le,
          ← ENNReal.ofReal_toReal hK₀, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hK₀, Real.mul_rpow (by norm_num) hℓ.le]
        ring_nf

/-- **Lemma 13.2's lower tail at radius one with a polynomial rate, uniform over every canonical
rule**, for any annulus `0 < a < b` and every order `κ > 0`: there is `K ≥ 0` such that for every
`ℓ > 0` and every canonical rule `E'`, outside probability `K·ℓ^κ` every pair on
`{ρ = a} × {ρ = b}` has `E'`-distance `≥ ℓ`. (The proof of `s21sq_canonical_annulus_uniformA`, run at
inverse-moment order `κ` with `ℓ` kept free.) -/
theorem eingr_canonical_annulus_rate (H : XferS11InputsA p) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) {κ : ℝ} (hκ : 0 < κ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ℓ : ℝ, 0 < ℓ → ∀ E' : Rule p, Canonical p E' →
      i11Law p {h | ¬ ∀ x y : Space p.d, cubicalRadius x = a → cubicalRadius y = b →
        ENNReal.ofReal ℓ ≤ i11Metric E' h (x, y)} ≤ ENNReal.ofReal (K * ℓ ^ κ) := by
  obtain ⟨a', ha'1, ha'2⟩ := exists_rat_btwn hab
  obtain ⟨b', hb'1, hb'2⟩ := exists_rat_btwn ha'2
  have ha'0 : (0 : ℚ) < a' := by exact_mod_cast ha.trans ha'1
  have hb'0 : (0 : ℚ) < b' := by exact_mod_cast (ha.trans ha'1).trans hb'1
  have hab' : a' < b' := by exact_mod_cast hb'1
  set V := s21sqCube p.d a' ha'0 with hV
  set W := s21sqCube p.d b' hb'0 with hW
  obtain ⟨K₀, hK₀, hev⟩ := H.I2c V W (s21sq_cube_closure_subset ha'0 hb'0 hab') κ hκ
  refine ⟨K₀.toReal * (2 : ℝ) ^ κ, by positivity, fun ℓ hℓ E' hE' => ?_⟩
  obtain ⟨hB, ε, C, hC, hEC⟩ := hE'
  obtain ⟨hε, hP, hfields, hfield, hlaw, _hmetric, hconv⟩ := hC
  -- the measurable superset defined by an open miss test of A.4
  set T : Set (Distribution p.d) := (fun h => epi (E' h)) ⁻¹'
    (Appendix.EpigraphFun.miss (s21sqTemplate p.d a b) (ENNReal.ofReal ℓ))ᶜ with hT_def
  have hTm : MeasurableSet T :=
    hB ((Appendix.EpigraphFun.isOpen_miss (s21sq_isCompact_template p.d a b) _).measurableSet.compl)
  have hsub : {h | ¬ ∀ x y : Space p.d, cubicalRadius x = a → cubicalRadius y = b →
      ENNReal.ofReal ℓ ≤ i11Metric E' h (x, y)} ⊆ T := by
    intro h hh hmiss
    apply hh
    intro x y hx hy
    exact (hmiss (x, y) ⟨hx, hy⟩).le
  -- the prelimit events
  set A : ℕ → Set C.Ω := fun n => {ω | S11.boundaryVal p (ε n) V W (C.fields n ω) <
    ENNReal.ofReal (2 * ℓ)} with hA_def
  have hev' := hε.eventually hev
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev'
  have hbound : ∀ n, n₀ ≤ n → C.P (A n) ≤ ENNReal.ofReal (K₀.toReal * (2 : ℝ) ^ κ * ℓ ^ κ) := by
    intro n hn
    have hmom := hn₀ n hn
    have hmeas : Measurable (S11.boundaryVal p (ε n) V W) := S11.measurable_boundaryVal p (ε n) _ _
    calc C.P (A n) = C.P (C.fields n ⁻¹' {h | S11.boundaryVal p (ε n) V W h <
          ENNReal.ofReal (2 * ℓ)}) := rfl
      _ ≤ (C.P.map (C.fields n)) {h | S11.boundaryVal p (ε n) V W h <
          ENNReal.ofReal (2 * ℓ)} := Measure.le_map_apply (hfields n).1.aemeasurable _
      _ = HigherDimLQGMetric.normLGFLaw p.d {h | S11.boundaryVal p (ε n) V W h <
          ENNReal.ofReal (2 * ℓ)} := by rw [(hfields n).2]
      _ ≤ ENNReal.ofReal (K₀.toReal * (2 : ℝ) ^ κ * ℓ ^ κ) :=
          eingr_markov_inv hmeas hκ hℓ hK₀ hmom
  -- almost surely, a bad limit forces the prelimit events eventually
  have hincl : ∀ᵐ ω ∂C.P, C.field ω ∈ T → ∃ N, ∀ n, N ≤ n → ω ∈ A n := by
    filter_upwards [hconv, hEC] with ω hω hEω hTω
    simp only [hT_def, mem_preimage, mem_compl_iff, Appendix.EpigraphFun.miss, mem_ofPred_eq,
      not_forall, not_lt, exists_prop, hEω] at hTω
    obtain ⟨z, ⟨hz1, hz2⟩, hzle⟩ := hTω
    obtain ⟨zs, hzs, hFz⟩ := hω.2.2 z
    have hlt : C.metric ω z < ENNReal.ofReal (2 * ℓ) :=
      lt_of_le_of_lt hzle ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
    have e1 := hFz.eventually (gt_mem_nhds hlt)
    have e2 : ∀ᶠ n in atTop, cubicalRadius (zs n).1 < (a' : ℝ) :=
      ((i11_cubicalRadius_continuous.comp continuous_fst).continuousAt.tendsto.comp hzs).eventually
        (gt_mem_nhds (by simp only [Function.comp_apply, hz1]; exact ha'1))
    have e3 : ∀ᶠ n in atTop, (b' : ℝ) < cubicalRadius (zs n).2 :=
      ((i11_cubicalRadius_continuous.comp continuous_snd).continuousAt.tendsto.comp hzs).eventually
        (lt_mem_nhds (by simp only [Function.comp_apply, hz2]; exact hb'2))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (e1.and (e2.and e3))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hN n hn
    exact lt_of_le_of_lt (s21sq_boundaryVal_le (ε n) (C.fields n ω) ha'0 hb'0 hab' h2 h3) h1
  have hmono : Monotone fun N : ℕ => ⋂ n, ⋂ (_ : N ≤ n), A n := by
    intro N N' hNN' ω hω
    simp only [mem_iInter] at hω ⊢
    exact fun n hn => hω n (hNN'.trans hn)
  calc i11Law p {h | ¬ ∀ x y : Space p.d, cubicalRadius x = a → cubicalRadius y = b →
        ENNReal.ofReal ℓ ≤ i11Metric E' h (x, y)}
      ≤ i11Law p T := measure_mono hsub
    _ = C.P (C.field ⁻¹' T) := by
        rw [show i11Law p = C.P.map C.field from hlaw.symm, Measure.map_apply hfield hTm]
    _ ≤ C.P (⋃ N, ⋂ n, ⋂ (_ : N ≤ n), A n) := by
        refine measure_mono_ae (hincl.mono fun ω hω h1 => ?_)
        obtain ⟨N, hN⟩ := hω h1
        exact mem_iUnion.mpr ⟨N, mem_iInter₂.mpr hN⟩
    _ = ⨆ N, C.P (⋂ n, ⋂ (_ : N ≤ n), A n) := hmono.measure_iUnion
    _ ≤ ENNReal.ofReal (K₀.toReal * (2 : ℝ) ^ κ * ℓ ^ κ) := by
        refine iSup_le fun N => ?_
        calc C.P (⋂ n, ⋂ (_ : N ≤ n), A n) ≤ C.P (A (max N n₀)) :=
              measure_mono (iInter₂_subset (max N n₀) (le_max_left _ _))
          _ ≤ ENNReal.ofReal (K₀.toReal * (2 : ℝ) ^ κ * ℓ ^ κ) := hbound _ (le_max_right _ _)

/-! ## §2. Every radius, in the rescaling-profile unit -/

/-- **The rate at every radius, in the rescaling-profile unit** `c_R e^{ξ h_R(0)}`: the radius-`R`
crossing of `{aR ≤ ρ ≤ bR}` of `E` is the radius-one crossing of the canonical rule `E^{(R)}` at
`T_R h`, which has the pinned law (the proof of `s21sq_canonical_annulus_of_profileA`). -/
theorem eingr_canonical_annulus_rate_of_profile (H : XferS11InputsA p) {E : Rule p}
    {c : ℝ → ℝ} (hc : I11RescalingProfile p E c) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ℓ : ℝ, 0 < ℓ → ∀ R : ℝ, 0 < R →
      i11Law p {h | ¬ ∀ x y : Space p.d, cubicalRadius x = a * R → cubicalRadius y = b * R →
        ENNReal.ofReal (ℓ * i11RawUnit p c R 0 h) ≤ i11Metric E h (x, y)} ≤
        ENNReal.ofReal (K * ℓ ^ κ) := by
  obtain ⟨K, hK, hunif⟩ := eingr_canonical_annulus_rate H ha hab hκ
  refine ⟨K, hK, fun ℓ hℓ R hR => ?_⟩
  obtain ⟨hcR, E', hE'c, -, hid⟩ := hc R hR
  have hTm := s19_measurable_normalizedDilation p R
  calc i11Law p {h | ¬ ∀ x y : Space p.d, cubicalRadius x = a * R → cubicalRadius y = b * R →
        ENNReal.ofReal (ℓ * i11RawUnit p c R 0 h) ≤ i11Metric E h (x, y)}
      ≤ i11Law p (s19NormalizedDilation p R ⁻¹'
          {g | ¬ ∀ x y : Space p.d, cubicalRadius x = a → cubicalRadius y = b →
            ENNReal.ofReal ℓ ≤ i11Metric E' g (x, y)}) := by
        refine measure_mono_ae (hid.mono fun h hh hbad => ?_)
        intro hgood
        apply hbad
        intro x y hx hy
        have hx' : cubicalRadius (R⁻¹ • x) = a := by
          rw [i11_cubicalRadius_smul, hx, abs_of_pos (inv_pos.mpr hR)]
          field_simp
        have hy' : cubicalRadius (R⁻¹ • y) = b := by
          rw [i11_cubicalRadius_smul, hy, abs_of_pos (inv_pos.mpr hR)]
          field_simp
        have hg := hgood (R⁻¹ • x) (R⁻¹ • y) hx' hy'
        have hxy := hh (R⁻¹ • x) (R⁻¹ • y)
        rw [smul_inv_smul₀ hR.ne', smul_inv_smul₀ hR.ne'] at hxy
        change ENNReal.ofReal (ℓ * i11RawUnit p c R 0 h) ≤ E h (x, y)
        rw [hxy, i11RawUnit,
          show ℓ * (c R * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h R 0)) =
            c R * (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h R 0) * ℓ) by ring,
          ENNReal.ofReal_mul hcR.le, ENNReal.ofReal_mul (Real.exp_pos _).le]
        gcongr
        exact hg
    _ ≤ (i11Law p).map (s19NormalizedDilation p R)
          {g | ¬ ∀ x y : Space p.d, cubicalRadius x = a → cubicalRadius y = b →
            ENNReal.ofReal ℓ ≤ i11Metric E' g (x, y)} :=
        Measure.le_map_apply hTm.aemeasurable _
    _ = i11Law p {g | ¬ ∀ x y : Space p.d, cubicalRadius x = a → cubicalRadius y = b →
            ENNReal.ofReal ℓ ≤ i11Metric E' g (x, y)} := by
        rw [s19_map_normalizedDilation p hR]
    _ ≤ ENNReal.ofReal (K * ℓ ^ κ) := hunif ℓ hℓ E' hE'c

/-! ## §3. The middle shell `[s, 2s]` at every centre -/

/-- **`ecross_rateD`: the lower-crossing tail with a polynomial rate, in `D`'s own profile unit.**
For a canonical rule `D` with `Q > 0`, a rescaling profile `c` of `D` and every order `κ > 0`, there
is `C ≥ 0` such that for every `δ > 0`, scale `s > 0` and centre `z`,
`P(the D-lower crossing of [s, 2s] around z is < δ·c(s)·e^{ξ h_s(z)}) ≤ C·δ^κ`. -/
theorem ecross_rateD (p : Parameters) (hQ : 0 < Q p) {D : Rule p} (hD : Canonical p D)
    {c : ℝ → ℝ} (hc : I11RescalingProfile p D c) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∀ s : ℝ, 0 < s → ∀ z : Space p.d,
      i11Law p {ω | ¬ MiddleShellLowerCrossing (D ω).toExtMetric z s
        (δ * i11RawUnit p c s z ω)} ≤ ENNReal.ofReal (C * δ ^ κ) := by
  obtain ⟨K, hK, hX⟩ := eingr_canonical_annulus_rate_of_profile (s21sq_xferA_of_pos p hQ) hc
    one_pos (by norm_num : (1 : ℝ) < 2) hκ
  refine ⟨K, hK, fun δ hδ s hs z => ?_⟩
  calc i11Law p {ω | ¬ MiddleShellLowerCrossing (D ω).toExtMetric z s
        (δ * i11RawUnit p c s z ω)}
      = i11Law p (c7rCrossEvent p D c z s s δ) := rfl
    _ ≤ i11Law p (c7rCrossEvent p D c 0 s s δ) := c7r_crossEvent_le p hD c (zero_add z) hs δ
    _ ≤ i11Law p {h | ¬ ∀ x y : Space p.d, cubicalRadius x = 1 * s →
          cubicalRadius y = 2 * s →
          ENNReal.ofReal (δ * i11RawUnit p c s 0 h) ≤ i11Metric D h (x, y)} := by
        refine measure_mono fun h hh hgood => hh ?_
        intro x y hx hy
        rw [sub_zero] at hx hy
        exact hgood x y (by rw [hx, one_mul]) hy
    _ ≤ ENNReal.ofReal (K * δ ^ κ) := hX δ hδ s hs

/-- **The polynomial-rate lower-crossing tail at `E`'s profile, every order** (the crossing is in
`D`; the unit uses a rescaling profile `c` of `E`): from `ecross_rateD` at `D`'s profile `cD` and the
profile bridge `c ≤ Kc·cD` (`c7r_profileBridge_holds`), with constant `C·Kc^κ`. -/
theorem ecross_rateAll (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∀ s : ℝ, 0 < s → ∀ z : Space p.d,
      i11Law p {ω | ¬ MiddleShellLowerCrossing (D ω).toExtMetric z s
        (δ * i11RawUnit p c s z ω)} ≤ ENNReal.ofReal (C * δ ^ κ) := by
  obtain ⟨cD, hcD, Kc, hKc1, hKc⟩ := c7r_profileBridge_holds p hQ hD hDpre hE hEpre c hc
  have hKc0 : 0 < Kc := lt_of_lt_of_le one_pos hKc1
  obtain ⟨C, hC, hX⟩ := ecross_rateD p hQ hD hcD hκ
  refine ⟨C * Kc ^ κ, by positivity, fun δ hδ s hs z => ?_⟩
  refine le_trans (measure_mono ?_) ((hX (δ * Kc) (by positivity) s hs z).trans_eq ?_)
  · intro ω hω hgood
    apply hω
    intro x y hx hy
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hgood x y hx hy)
    have hu := c7r_unit_le (hKc s hs).2 z ω
    calc δ * i11RawUnit p c s z ω ≤ δ * (Kc * i11RawUnit p cD s z ω) :=
          mul_le_mul_of_nonneg_left hu hδ.le
      _ = δ * Kc * i11RawUnit p cD s z ω := by ring
  · rw [Real.mul_rpow hδ.le hKc0.le]
    ring_nf

/-- **`ecross_rate` (the target, literal form)**: for canonical `PreStrong` rules `D, E` with
`Q > 0` and a rescaling profile `c` of `E`, there are `κ > 0` and `C ≥ 0` such that for every
`δ ∈ (0, 1]`, scale `s > 0` and centre `z`, the `D`-lower crossing of the middle shell `[s, 2s]`
around `z` is `< δ·c(s)·e^{ξ h_s(z)}` with probability `≤ C·δ^κ`. (`ecross_rateAll` gives it for
every `κ`; here `κ = 1`.) -/
theorem ecross_rate (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ s : ℝ, 0 < s →
      ∀ z : Space p.d,
        i11Law p {ω | ¬ MiddleShellLowerCrossing (D ω).toExtMetric z s
          (δ * i11RawUnit p c s z ω)} ≤ ENNReal.ofReal (C * δ ^ κ) := by
  obtain ⟨C, hC, hX⟩ := ecross_rateAll p hQ hD hDpre hE hEpre hc one_pos
  exact ⟨1, one_pos, C, hC, fun δ hδ _ s hs z => hX δ hδ s hs z⟩

/-! ## §4. Union over a finite family of centres; the mesoscopic shell -/

/-- **The rate over a finite family of centres** (union bound): with `C` from `ecross_rateAll`,
outside probability `|G|·C·δ^κ` every centre of `G` has `D`-lower crossing of `[s, 2s]` at least
`δ·c(s)·e^{ξ h_s(z)}`. -/
theorem ecross_rate_grid (p : Parameters) (hQ : 0 < Q p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E) {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∀ s : ℝ, 0 < s → ∀ G : Finset (Space p.d),
      i11Law p {ω | ∃ z ∈ G, ¬ MiddleShellLowerCrossing (D ω).toExtMetric z s
        (δ * i11RawUnit p c s z ω)} ≤ ENNReal.ofReal ((G.card : ℝ) * (C * δ ^ κ)) := by
  obtain ⟨C, hC, hX⟩ := ecross_rateAll p hQ hD hDpre hE hEpre hc hκ
  refine ⟨C, hC, fun δ hδ s hs G => ?_⟩
  have hsub : {ω | ∃ z ∈ G, ¬ MiddleShellLowerCrossing (D ω).toExtMetric z s
      (δ * i11RawUnit p c s z ω)} ⊆ ⋃ z ∈ G, {ω | ¬ MiddleShellLowerCrossing (D ω).toExtMetric z s
      (δ * i11RawUnit p c s z ω)} := by
    intro ω ⟨z, hz, hω⟩
    exact mem_iUnion₂.mpr ⟨z, hz, hω⟩
  calc i11Law p {ω | ∃ z ∈ G, ¬ MiddleShellLowerCrossing (D ω).toExtMetric z s
        (δ * i11RawUnit p c s z ω)}
      ≤ i11Law p (⋃ z ∈ G, {ω | ¬ MiddleShellLowerCrossing (D ω).toExtMetric z s
          (δ * i11RawUnit p c s z ω)}) := measure_mono hsub
    _ ≤ ∑ z ∈ G, i11Law p {ω | ¬ MiddleShellLowerCrossing (D ω).toExtMetric z s
          (δ * i11RawUnit p c s z ω)} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _z ∈ G, ENNReal.ofReal (C * δ ^ κ) := Finset.sum_le_sum fun z _ => hX δ hδ s hs z
    _ = ENNReal.ofReal ((G.card : ℝ) * (C * δ ^ κ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]

/-- **The rate at the mesoscopic shell of `S18/EscC7.lean`** (`s = t18MesoRadius R (c7Nν ε ν)/2`,
the shell `[s, 2s]` of `escC7_holds`), over a finite family of centres: for every order `κ`, outside
probability `|G|·C·δ^κ` every centre `z ∈ G` has `D`-lower crossing of the top shell at least
`δ·u(s, z)` (with `u = i11RawUnit p c`, `c` a profile of `E`). Uniform in `ε, ν, R, δ` and `G`. -/
theorem ecross_rate_meso_grid (p : Parameters) (hQ : 0 < Q p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    {c : ℝ → ℝ} (hc : I11RescalingProfile p E c) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ν R δ : ℝ, 0 < R → 0 < δ → ∀ G : Finset (Space p.d),
      i11Law p {ω | ∃ z ∈ G, ¬ MiddleShellLowerCrossing (D ω).toExtMetric z
        (t18MesoRadius R (c7Nν ε ν) / 2)
        (δ * i11RawUnit p c (t18MesoRadius R (c7Nν ε ν) / 2) z ω)} ≤
        ENNReal.ofReal ((G.card : ℝ) * (C * δ ^ κ)) := by
  obtain ⟨C, hC, hX⟩ := ecross_rate_grid p hQ hD hDpre hE hEpre hc hκ
  refine ⟨C, hC, fun ε ν R δ _hR hδ G => hX δ hδ _ ?_ G⟩
  unfold t18MesoRadius
  positivity

end PositiveQMetric

#print axioms PositiveQMetric.eingr_markov_inv
#print axioms PositiveQMetric.eingr_canonical_annulus_rate
#print axioms PositiveQMetric.eingr_canonical_annulus_rate_of_profile
#print axioms PositiveQMetric.ecross_rateD
#print axioms PositiveQMetric.ecross_rateAll
#print axioms PositiveQMetric.ecross_rate
#print axioms PositiveQMetric.ecross_rate_grid
#print axioms PositiveQMetric.ecross_rate_meso_grid
