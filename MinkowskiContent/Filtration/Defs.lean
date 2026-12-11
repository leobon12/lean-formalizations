import MinkowskiContent.Field.Filtration
import BouRabeeGwynne.BrownianContinuousLaw

/-!
# Heights, killing, band increment paths and the killed semigroup (blueprint C §C.0, §C.F)

Source: `source/minkowski-content-2026-11-24.pdf` ([MC]) §6.1, §10, §11; blueprint `blueprint/C.md` §C.0 ("Heights",
"Spatial objects") and §C.F. Packet MC-2 (blueprint packet P-C2), built on packet MA-1's field package
(`MinkowskiContent.Field`): the coarse field is ConformalDimension's band field `X_t(x) = bandField P W t x`
(jointly continuous in `(t, x)` for every `ω`, `X_t = 0` for `t ≤ 0`), the filtration is MA-1's `𝓕_t = filt P W t`
(noise of Euclidean scales `≥ e^{-t}`, completed; it contains blueprint C's band filtration, `bandFilt_le_filt`).

* `height P W Q a t x` — `Y^a_t(x) = a + Q t − X_t(x)`;
* `alive P W Q a t x` — the survival event `{t < τ_a(x)} = {Y^a_u(x) > 0 for all u ∈ [0, t]}`;
* `incrPath P W s x` — the band increment path `D^{s,x}_u = X_{s+u}(x) − X_s(x)` in `C([0,∞), ℝ)`;
* `survPath y Q r` — the path event `{w | ∀ u ≤ r, 0 < y + Q u + w_u}` (the same set as MC-1a's `survSet y Q r`);
* `killedOp d Q r f`, `killedOpR d Q r f` — the killed drifted semigroup with discount,
  `(P_r f)(y) = e^{dr} E[f(y + Qr + B_r); min_{u ≤ r}(y + Qu + B_u) > 0]` (`B` a standard Brownian motion, i.e. the
  canonical process under BouRabeeGwynne's `realWienerLaw`); by K2 (a) (packet MC-1a) it equals
  `∫_0^∞ f(z) e^{dr} p^{Q,+}_r(y,z) dz`;
* `stepVar P W Q a t f x` — `V^t_x = e^{dt} f(Y^a_t(x)) 1{t < τ_a(x)}`;
* `occ P W Q a t f w` — `∫ w(x) V^t_x dx`; for `f = h_δ` this is `H^a_t(w)` of blueprint C §C.0.

Measurability: `measurableSet_alive_of` (any σ-algebra making the heights on `[0, t]` measurable, e.g.
`measurableSet_alive_filt`: **`{s < τ_a(x)}` is `𝓕_t`-measurable for `s ≤ t`**, blueprint F2 (b), second sentence),
`measurable_height_filt`, the joint versions in `(x, ω)`, and the measurability of `killedOp`/`killedOpR` in `y`.

Path identities (blueprint F4, first line of the proof): `height_add_eq` (`Y^a_{s+u} = Y^a_s + Qu − D^{s,x}_u`) and
`mem_alive_iff` (`{t < τ} = {s < τ} ∩ {−D^{s,x} ∈ survPath (Y^a_s) Q (t − s)}`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warn.classDefReducibility false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open ConformalDimension.Chaos (bandField)

namespace MinkowskiContent.Filtration

variable {d : ℕ} {Ω : Type*}

/-! ## Positivity on a compact interval through countably many times -/

/-- A continuous `g` is positive on `[0, r]` (`r ≥ 0`) iff it is bounded below by some `1/(n+1)` at the countably many
clamped rationals `max 0 (min q r)`, `q ∈ ℚ`. -/
theorem forall_Icc_pos_iff {g : ℝ → ℝ} (hg : Continuous g) {r : ℝ} (hr : 0 ≤ r) :
    (∀ u ∈ Icc (0 : ℝ) r, 0 < g u) ↔
      ∃ n : ℕ, ∀ q : ℚ, 1 / ((n : ℝ) + 1) ≤ g (max 0 (min (q : ℝ) r)) := by
  constructor
  · intro h
    obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hr) hg.continuousOn
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (h u₀ hu₀)
    refine ⟨n, fun q => ?_⟩
    have hq : max 0 (min (q : ℝ) r) ∈ Icc (0 : ℝ) r :=
      ⟨le_max_left _ _, max_le hr (min_le_right _ _)⟩
    exact hn.le.trans (hmin hq)
  · rintro ⟨n, hn⟩ u hu
    have hc : Continuous fun v : ℝ => g (max 0 (min v r)) :=
      hg.comp (continuous_const.max (continuous_id.min continuous_const))
    have hclosed : IsClosed {v : ℝ | 1 / ((n : ℝ) + 1) ≤ g (max 0 (min v r))} :=
      isClosed_le continuous_const hc
    have hsub : closure (range ((↑) : ℚ → ℝ)) ⊆ {v : ℝ | 1 / ((n : ℝ) + 1) ≤ g (max 0 (min v r))} :=
      hclosed.closure_subset_iff.2 (by rintro _ ⟨q, rfl⟩; exact hn q)
    have hu' : u ∈ closure (range ((↑) : ℚ → ℝ)) := by
      rw [Rat.denseRange_cast.closure_range]; trivial
    have h1 := hsub hu'
    simp only [mem_ofPred_eq, min_eq_left hu.2, max_eq_right hu.1] at h1
    exact lt_of_lt_of_le (by positivity) h1

section Defs

variable [MeasurableSpace Ω]

/-! ## Definitions -/

/-- **The height** `Y^a_t(x) = a + Q t − X_t(x)` (blueprint C §C.0, "Heights"; `X_t = bandField P W t`). -/
def height (P : Measure Ω) (W : WN d → Ω → ℝ) (Q a t : ℝ) (x : Rd d) (ω : Ω) : ℝ :=
  a + Q * t - bandField P W t x ω

/-- **The survival event** `{t < τ_a(x)}`: the height `Y^a_u(x)` is positive for every `u ∈ [0, t]` (blueprint C
§C.0: `{t < τ_a(x)} = {min_{[0,t]} Y^a_·(x) > 0}`). -/
def alive (P : Measure Ω) (W : WN d → Ω → ℝ) (Q a t : ℝ) (x : Rd d) : Set Ω :=
  {ω | ∀ u ∈ Icc (0 : ℝ) t, 0 < height P W Q a u x ω}

theorem continuous_bandField_time (P : Measure Ω) (W : WN d → Ω → ℝ) (x : Rd d) (ω : Ω) :
    Continuous fun u : ℝ => bandField P W u x ω :=
  (MinkowskiContent.Field.continuous_bandField ω).comp (continuous_id.prodMk continuous_const)

theorem continuous_height_time (P : Measure Ω) (W : WN d → Ω → ℝ) (Q a : ℝ) (x : Rd d) (ω : Ω) :
    Continuous fun u : ℝ => height P W Q a u x ω :=
  (continuous_const.add (continuous_const.mul continuous_id)).sub (continuous_bandField_time P W x ω)

/-- **The band increment path** `D^{s,x}_u = X_{s+u}(x) − X_s(x)`, `u ≥ 0` (blueprint C, F1), as a random element of
`C([0,∞), ℝ)`. -/
def incrPath (P : Measure Ω) (W : WN d → Ω → ℝ) (s : ℝ) (x : Rd d) (ω : Ω) : C(ℝ≥0, ℝ) :=
  ⟨fun u => bandField P W (s + u) x ω - bandField P W s x ω,
    ((continuous_bandField_time P W x ω).comp (continuous_const.add NNReal.continuous_coe)).sub
      continuous_const⟩

@[simp] theorem incrPath_apply (P : Measure Ω) (W : WN d → Ω → ℝ) (s : ℝ) (x : Rd d) (ω : Ω) (u : ℝ≥0) :
    incrPath P W s x ω u = bandField P W (s + u) x ω - bandField P W s x ω := rfl

/-- **One-step path identity**: `Y^a_{s+u}(x) = Y^a_s(x) + Q u + (−D^{s,x})_u`. -/
theorem height_add_eq (P : Measure Ω) (W : WN d → Ω → ℝ) (Q a s : ℝ) (x : Rd d) (ω : Ω) (u : ℝ≥0) :
    height P W Q a (s + u) x ω = height P W Q a s x ω + Q * u + (-incrPath P W s x ω) u := by
  simp only [height, ContinuousMap.neg_apply, incrPath_apply]
  ring

end Defs

/-- Survival of the drifted path `y + Q u + w_u` on `[0, r]`, on the path space `C([0,∞), ℝ)` (literally the same set
as MC-1a's `MinkowskiContent.Killed.survSet y Q r`). -/
def survPath (y Q : ℝ) (r : ℝ≥0) : Set C(ℝ≥0, ℝ) := {w | ∀ u ≤ r, 0 < y + Q * u + w u}

theorem mem_survPath_iff (y Q : ℝ) (r : ℝ≥0) (w : C(ℝ≥0, ℝ)) :
    w ∈ survPath y Q r ↔ ∀ u ∈ Icc (0 : ℝ) r, 0 < y + Q * u + w u.toNNReal := by
  constructor
  · intro h u hu
    have h1 := h u.toNNReal (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu.1]; exact hu.2)
    rwa [Real.coe_toNNReal _ hu.1] at h1
  · intro h u hu
    have h1 := h u ⟨u.2, by exact_mod_cast hu⟩
    rwa [Real.toNNReal_coe] at h1

theorem measurableSet_survPath_uncurry (Q : ℝ) (r : ℝ≥0) :
    MeasurableSet {p : ℝ × C(ℝ≥0, ℝ) | p.2 ∈ survPath p.1 Q r} := by
  have e : {p : ℝ × C(ℝ≥0, ℝ) | p.2 ∈ survPath p.1 Q r} = ⋃ n : ℕ, ⋂ q : ℚ,
      {p : ℝ × C(ℝ≥0, ℝ) | 1 / ((n : ℝ) + 1) ≤
        p.1 + Q * max 0 (min (q : ℝ) r) + p.2 (max 0 (min (q : ℝ) r)).toNNReal} := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    rw [mem_survPath_iff]
    have hc : Continuous fun u : ℝ => p.1 + Q * u + p.2 u.toNNReal :=
      (continuous_const.add (continuous_const.mul continuous_id)).add
        (p.2.continuous.comp continuous_real_toNNReal)
    exact forall_Icc_pos_iff hc r.2
  rw [e]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun q => ?_
  refine measurableSet_le measurable_const ?_
  exact (measurable_fst.add measurable_const).add
    ((continuous_eval_const _).measurable.comp measurable_snd)

theorem measurableSet_survPath (y Q : ℝ) (r : ℝ≥0) : MeasurableSet (survPath y Q r) :=
  measurable_prodMk_left (measurableSet_survPath_uncurry Q r)

/-- **The killed drifted semigroup with discount** (blueprint C, F4):
`(P_r f)(y) = e^{dr} E[f(y + Qr + B_r); min_{u ≤ r}(y + Qu + B_u) > 0]`, `B` the canonical process under the Wiener law;
by K2 (a) (MC-1a) this is `∫_0^∞ f(z) e^{dr} p^{Q,+}_r(y,z) dz` for `r > 0`. Here for `f ≥ 0` (values in `ℝ≥0∞`). -/
def killedOp (d : ℕ) (Q r : ℝ) (f : ℝ → ℝ≥0∞) (y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (d * r)) *
    ∫⁻ w in survPath y Q r.toNNReal, f (y + Q * r + w r.toNNReal) ∂BouRabeeGwynne.realWienerLaw

/-- **The killed drifted semigroup with discount**, real version (for bounded measurable `f`). -/
def killedOpR (d : ℕ) (Q r : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  Real.exp (d * r) *
    ∫ w in survPath y Q r.toNNReal, f (y + Q * r + w r.toNNReal) ∂BouRabeeGwynne.realWienerLaw

theorem measurable_killedOp (d : ℕ) (Q r : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (killedOp d Q r f) := by
  refine measurable_const.mul ?_
  have hS := measurableSet_survPath_uncurry Q r.toNNReal
  have e : (fun y => ∫⁻ w in survPath y Q r.toNNReal, f (y + Q * r + w r.toNNReal)
      ∂BouRabeeGwynne.realWienerLaw) = fun y => ∫⁻ w, {p : ℝ × C(ℝ≥0, ℝ) | p.2 ∈ survPath p.1 Q r.toNNReal}.indicator
        (fun p => f (p.1 + Q * r + p.2 r.toNNReal)) (y, w) ∂BouRabeeGwynne.realWienerLaw := by
    funext y
    rw [← lintegral_indicator (measurableSet_survPath y Q r.toNNReal)]
    rfl
  rw [e]
  refine Measurable.lintegral_prod_right' (Measurable.indicator ?_ hS)
  exact hf.comp ((measurable_fst.add measurable_const).add
    ((continuous_eval_const _).measurable.comp measurable_snd))

theorem measurable_killedOpR (d : ℕ) (Q r : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (killedOpR d Q r f) := by
  refine measurable_const.mul ?_
  have hS := measurableSet_survPath_uncurry Q r.toNNReal
  have e : (fun y => ∫ w in survPath y Q r.toNNReal, f (y + Q * r + w r.toNNReal)
      ∂BouRabeeGwynne.realWienerLaw) = fun y => ∫ w, {p : ℝ × C(ℝ≥0, ℝ) | p.2 ∈ survPath p.1 Q r.toNNReal}.indicator
        (fun p => f (p.1 + Q * r + p.2 r.toNNReal)) (y, w) ∂BouRabeeGwynne.realWienerLaw := by
    funext y
    rw [← integral_indicator (measurableSet_survPath y Q r.toNNReal)]
    rfl
  rw [e]
  refine (StronglyMeasurable.integral_prod_right' (f := fun p : ℝ × C(ℝ≥0, ℝ) =>
    {p : ℝ × C(ℝ≥0, ℝ) | p.2 ∈ survPath p.1 Q r.toNNReal}.indicator
      (fun p => f (p.1 + Q * r + p.2 r.toNNReal)) p) ?_).measurable
  refine (Measurable.indicator ?_ hS).stronglyMeasurable
  exact hf.comp ((measurable_fst.add measurable_const).add
    ((continuous_eval_const _).measurable.comp measurable_snd))

/-- `|P_r f| ≤ e^{dr} M` for `|f| ≤ M`. -/
theorem abs_killedOpR_le (d : ℕ) (Q : ℝ) {r : ℝ} {f : ℝ → ℝ} {M : ℝ} (hM : ∀ y, |f y| ≤ M) (y : ℝ) :
    |killedOpR d Q r f y| ≤ Real.exp (d * r) * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rw [killedOpR, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have h := norm_setIntegral_le_of_norm_le_const (μ := BouRabeeGwynne.realWienerLaw)
    (s := survPath y Q r.toNNReal) (f := fun w => f (y + Q * r + w r.toNNReal)) (measure_lt_top _ _)
    (fun w _ => by rw [Real.norm_eq_abs]; exact hM _)
  rw [Real.norm_eq_abs] at h
  exact h.trans (mul_le_of_le_one_right hM0 measureReal_le_one)

section Field

variable [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **The one-point variable** `V^t_x = e^{dt} f(Y^a_t(x)) 1{t < τ_a(x)}` (blueprint C, F4–F5). -/
def stepVar (P : Measure Ω) (W : WN d → Ω → ℝ) (Q a t : ℝ) (f : ℝ → ℝ) (x : Rd d) (ω : Ω) : ℝ :=
  (alive P W Q a t x).indicator (fun ω => Real.exp (d * t) * f (height P W Q a t x ω)) ω

/-- **The spatial occupation** `∫ w(x) V^t_x dx`; for `f = h_δ` it is `H^a_t(w)` of blueprint C §C.0. -/
def occ (P : Measure Ω) (W : WN d → Ω → ℝ) (Q a t : ℝ) (f : ℝ → ℝ) (w : Rd d → ℝ) (ω : Ω) : ℝ :=
  ∫ x, w x * stepVar P W Q a t f x ω

/-! ## Measurability -/

theorem measurable_height (Q a t : ℝ) (x : Rd d) : Measurable (height P W Q a t x) :=
  measurable_const.sub (MinkowskiContent.Field.measurable_bandField t x)

/-- `Y^a_u(x)` is `𝓕_t`-measurable for `u ≤ t`. -/
theorem measurable_height_filt (hW : IsWhiteNoise P W) (Q a : ℝ) {u t : ℝ} (hut : u ≤ t) (x : Rd d) :
    Measurable[MinkowskiContent.Field.filt P W t] (height P W Q a u x) :=
  measurable_const.sub (MinkowskiContent.Field.measurable_bandField_filt hW hut x)

/-- Joint measurability of `(x, ω) ↦ Y^a_t(x)`. -/
theorem measurable_height_uncurry (Q a t : ℝ) :
    Measurable fun p : Rd d × Ω => height P W Q a t p.1 p.2 := by
  have h : Measurable (Function.uncurry fun (x : Rd d) (ω : Ω) => bandField P W t x ω) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω => (MinkowskiContent.Field.continuous_bandField ω).comp (continuous_const.prodMk continuous_id))
      fun x => MinkowskiContent.Field.measurable_bandField t x
  exact measurable_const.sub h

/-- `{t < τ_a(x)}` through countably many times (`t ≥ 0`). -/
theorem alive_eq (Q a : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : Rd d) :
    alive P W Q a t x = ⋃ n : ℕ, ⋂ q : ℚ,
      {ω | 1 / ((n : ℝ) + 1) ≤ height P W Q a (max 0 (min (q : ℝ) t)) x ω} := by
  ext ω
  simp only [alive, mem_ofPred_eq, mem_iUnion, mem_iInter]
  exact forall_Icc_pos_iff (continuous_height_time P W Q a x ω) ht

end Field

section GenericSigma

-- the sub-σ-algebra `m` is bound before the ambient instance, so that instance resolution picks the ambient one
variable {m : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- `{t < τ_a(x)}` is measurable for every σ-algebra making the heights `Y^a_u(x)`, `u ∈ [0, t]`, measurable. -/
theorem measurableSet_alive_of (Q a : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : Rd d)
    (h : ∀ u ∈ Icc (0 : ℝ) t, Measurable[m] (height P W Q a u x)) :
    MeasurableSet[m] (alive P W Q a t x) := by
  rw [alive_eq Q a ht x]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun q => ?_
  exact (h _ ⟨le_max_left _ _, max_le ht (min_le_right _ _)⟩) measurableSet_Ici

end GenericSigma

section Field

variable [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

theorem measurableSet_alive (Q a : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : Rd d) :
    MeasurableSet (alive P W Q a t x) :=
  measurableSet_alive_of Q a ht x fun u _ => measurable_height Q a u x

/-- **Blueprint F2 (b), second sentence**: `{s < τ_a(x)}` is `𝓕_t`-measurable for `0 ≤ s ≤ t`. -/
theorem measurableSet_alive_filt (hW : IsWhiteNoise P W) (Q a : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (x : Rd d) : MeasurableSet[MinkowskiContent.Field.filt P W t] (alive P W Q a s x) :=
  measurableSet_alive_of Q a hs x fun _ hu => measurable_height_filt hW Q a (hu.2.trans hst) x

/-- Joint measurability of `{(x, ω) : t < τ_a(x)(ω)}` (`t ≥ 0`). -/
theorem measurableSet_alive_uncurry (Q a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    MeasurableSet {p : Rd d × Ω | p.2 ∈ alive P W Q a t p.1} := by
  have e : {p : Rd d × Ω | p.2 ∈ alive P W Q a t p.1} = ⋃ n : ℕ, ⋂ q : ℚ,
      {p : Rd d × Ω | 1 / ((n : ℝ) + 1) ≤ height P W Q a (max 0 (min (q : ℝ) t)) p.1 p.2} := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    rw [alive_eq Q a ht p.1]
    simp only [mem_iUnion, mem_iInter, mem_ofPred_eq]
  rw [e]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun q => ?_
  exact measurableSet_le measurable_const (measurable_height_uncurry Q a _)

theorem measurable_incrPath (s : ℝ) (x : Rd d) : Measurable (incrPath P W s x) :=
  ContinuousMap.measurable_iff_eval.2 fun _ =>
    (MinkowskiContent.Field.measurable_bandField _ x).sub (MinkowskiContent.Field.measurable_bandField s x)

theorem measurable_stepVar (Q a : ℝ) {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ} (hf : Measurable f) (x : Rd d) :
    Measurable (stepVar P W Q a t f x) :=
  (measurable_const.mul (hf.comp (measurable_height Q a t x))).indicator (measurableSet_alive Q a ht x)

/-- Joint measurability of `(x, ω) ↦ V^t_x(ω)`. -/
theorem measurable_stepVar_uncurry (Q a : ℝ) {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable fun p : Rd d × Ω => stepVar P W Q a t f p.1 p.2 := by
  have e : (fun p : Rd d × Ω => stepVar P W Q a t f p.1 p.2) =
      {p : Rd d × Ω | p.2 ∈ alive P W Q a t p.1}.indicator
        (fun p => Real.exp (d * t) * f (height P W Q a t p.1 p.2)) := by
    funext p
    simp only [stepVar, indicator, mem_ofPred_eq]
  rw [e]
  exact (measurable_const.mul (hf.comp (measurable_height_uncurry Q a t))).indicator
    (measurableSet_alive_uncurry Q a ht)

/-- `V^s_x` is `𝓕_t`-measurable for `0 ≤ s ≤ t`. -/
theorem measurable_stepVar_filt (hW : IsWhiteNoise P W) (Q a : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {f : ℝ → ℝ} (hf : Measurable f) (x : Rd d) :
    Measurable[MinkowskiContent.Field.filt P W t] (stepVar P W Q a s f x) :=
  (measurable_const.mul (hf.comp (measurable_height_filt hW Q a hst x))).indicator
    (measurableSet_alive_filt hW Q a hs hst x)

theorem abs_stepVar_le (Q a t : ℝ) {f : ℝ → ℝ} {M : ℝ} (hM : ∀ y, |f y| ≤ M) (x : Rd d) (ω : Ω) :
    |stepVar P W Q a t f x ω| ≤ Real.exp (d * t) * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  by_cases h : ω ∈ alive P W Q a t x
  · rw [stepVar, indicator_of_mem h, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hM _) (Real.exp_pos _).le
  · rw [stepVar, indicator_of_notMem h, abs_zero]
    exact mul_nonneg (Real.exp_pos _).le hM0

/-! ## The one-step decomposition of the survival event -/

/-- **One-step survival identity** (blueprint F4): for `0 ≤ s ≤ t`,
`{t < τ_a(x)} = {s < τ_a(x)} ∩ {−D^{s,x} ∈ survPath (Y^a_s(x)) Q (t − s)}`. -/
theorem mem_alive_iff (Q a : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : Rd d) (ω : Ω) :
    ω ∈ alive P W Q a t x ↔ ω ∈ alive P W Q a s x ∧
      -incrPath P W s x ω ∈ survPath (height P W Q a s x ω) Q (t - s).toNNReal := by
  constructor
  · intro h
    refine ⟨fun u hu => h u ⟨hu.1, hu.2.trans hst⟩, fun v hv => ?_⟩
    rw [← height_add_eq]
    have hv' : (v : ℝ) ≤ t - s := by
      have := NNReal.coe_le_coe.2 hv
      rwa [Real.coe_toNNReal _ (sub_nonneg.2 hst)] at this
    exact h _ ⟨add_nonneg hs v.2, by linarith⟩
  · rintro ⟨h1, h2⟩ u hu
    rcases le_total u s with hus | hsu
    · exact h1 u ⟨hu.1, hus⟩
    · have hv : (u - s).toNNReal ≤ (t - s).toNNReal := Real.toNNReal_le_toNNReal (by linarith [hu.2])
      have h3 := h2 _ hv
      rw [← height_add_eq, Real.coe_toNNReal _ (sub_nonneg.2 hsu), add_sub_cancel] at h3
      exact h3

/-- The height at time `t` from the height at time `s ≤ t` and the increment path. -/
theorem height_eq_of_le (Q a : ℝ) {s t : ℝ} (hst : s ≤ t) (x : Rd d) (ω : Ω) :
    height P W Q a t x ω = height P W Q a s x ω + Q * (t - s) + (-incrPath P W s x ω) (t - s).toNNReal := by
  have h := height_add_eq P W Q a s x ω (t - s).toNNReal
  rwa [Real.coe_toNNReal _ (sub_nonneg.2 hst), add_sub_cancel] at h

end Field

/-! ## Joint measurability for a sub-σ-algebra (adaptedness of the spatial occupations) -/

section GenericSigmaJoint

-- the sub-σ-algebra `m` is bound before the ambient instance, so that instance resolution picks the ambient one
variable {m : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- Joint measurability of `(x, ω) ↦ Y^a_t(x)` for the product of the Borel σ-algebra and any σ-algebra `m` on `Ω` making
every `Y^a_t(x)` measurable. -/
theorem measurable_height_uncurry_of (Q a t : ℝ) (h : ∀ x, Measurable[m] (height P W Q a t x)) :
    Measurable[@Prod.instMeasurableSpace (Rd d) Ω _ m] fun p : Rd d × Ω => height P W Q a t p.1 p.2 :=
  measurable_uncurry_of_continuous_of_measurable (m := m) (u := fun x ω => height P W Q a t x ω)
    (fun ω => continuous_const.sub
      ((MinkowskiContent.Field.continuous_bandField ω).comp (continuous_const.prodMk continuous_id))) h

theorem measurableSet_alive_uncurry_of (Q a : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ u ∈ Icc (0 : ℝ) t, ∀ x, Measurable[m] (height P W Q a u x)) :
    MeasurableSet[@Prod.instMeasurableSpace (Rd d) Ω _ m] {p : Rd d × Ω | p.2 ∈ alive P W Q a t p.1} := by
  have e : {p : Rd d × Ω | p.2 ∈ alive P W Q a t p.1} = ⋃ n : ℕ, ⋂ q : ℚ,
      {p : Rd d × Ω | 1 / ((n : ℝ) + 1) ≤ height P W Q a (max 0 (min (q : ℝ) t)) p.1 p.2} := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    rw [alive_eq Q a ht p.1]
    simp only [mem_iUnion, mem_iInter, mem_ofPred_eq]
  rw [e]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun q => ?_
  exact (measurable_height_uncurry_of Q a _ (h _ ⟨le_max_left _ _, max_le ht (min_le_right _ _)⟩))
    measurableSet_Ici

theorem measurable_stepVar_uncurry_of (Q a : ℝ) {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ} (hf : Measurable f)
    (h : ∀ u ∈ Icc (0 : ℝ) t, ∀ x, Measurable[m] (height P W Q a u x)) :
    Measurable[@Prod.instMeasurableSpace (Rd d) Ω _ m] fun p : Rd d × Ω => stepVar P W Q a t f p.1 p.2 := by
  have e : (fun p : Rd d × Ω => stepVar P W Q a t f p.1 p.2) =
      {p : Rd d × Ω | p.2 ∈ alive P W Q a t p.1}.indicator
        (fun p => Real.exp (d * t) * f (height P W Q a t p.1 p.2)) := by
    funext p
    simp only [stepVar, indicator, mem_ofPred_eq]
  rw [e]
  exact (measurable_const.mul (hf.comp (measurable_height_uncurry_of Q a t (h t ⟨ht, le_rfl⟩)))).indicator
    (measurableSet_alive_uncurry_of Q a ht h)

/-- The spatial occupation `∫ w(x) V^t_x dx` is `m`-measurable for every σ-algebra `m` making the heights
`Y^a_u(x)`, `u ∈ [0, t]`, measurable. -/
theorem stronglyMeasurable_occ_of (Q a : ℝ) {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ} (hf : Measurable f)
    {w : Rd d → ℝ} (hwm : Measurable w) (h : ∀ u ∈ Icc (0 : ℝ) t, ∀ x, Measurable[m] (height P W Q a u x)) :
    StronglyMeasurable[m] (occ P W Q a t f w) :=
  @StronglyMeasurable.integral_prod_left (Rd d) Ω ℝ _ m volume _ _ _
    (fun x ω => w x * stepVar P W Q a t f x ω)
    ((hwm.comp (@measurable_fst (Rd d) Ω _ m)).mul (measurable_stepVar_uncurry_of Q a ht hf h)).stronglyMeasurable

end GenericSigmaJoint

section Adapted

variable [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **Adaptedness** of the spatial occupation: `∫ w(x) V^s_x dx` is `𝓕_t`-measurable for `0 ≤ s ≤ t` (e.g. `H^a_s(w)`;
blueprint C.10.1 (i)). -/
theorem stronglyMeasurable_occ_filt (hW : IsWhiteNoise P W) (Q a : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {f : ℝ → ℝ} (hf : Measurable f) {w : Rd d → ℝ} (hwm : Measurable w) :
    StronglyMeasurable[MinkowskiContent.Field.filt P W t] (occ P W Q a s f w) :=
  stronglyMeasurable_occ_of Q a hs hf hwm fun _ hu x => measurable_height_filt hW Q a (hu.2.trans hst) x

theorem measurable_occ (Q a : ℝ) {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ} (hf : Measurable f) {w : Rd d → ℝ}
    (hwm : Measurable w) : Measurable (occ P W Q a t f w) :=
  (stronglyMeasurable_occ_of Q a ht hf hwm fun u _ x => measurable_height Q a u x).measurable

end Adapted

end MinkowskiContent.Filtration
