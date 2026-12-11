import ConformalDimension.Radial.FreshStartMartingale

/-!
# Fresh start (blueprint B, §B3): the hitting times `τ(ℓ)` of the additive functional

Setting of §B3: `A_t = ∫_0^t e^{ξ V_s} ds` (PB12's `fwdA ξ V t`), `x(ℓ) = (e^{ξℓ} − 1)/(ξ² y)` and
`τ(ℓ) = inf {t ≥ 0 : ξ² y A_t ≥ e^{ξℓ} − 1}` (PB12's `fwdTau ξ y V ℓ`, `0` if the level is never reached),
`Y_ℓ = y e^{ξ (V_{τ(ℓ)} − ℓ)}` (`fwdY ξ y V ℓ`). This file proves, for `ξ > 0`, `y > 0`:

* `measurable_sInf_hit`: a general measurability lemma for first hitting times of `[0, ∞)`-levels of processes
  continuous in time; hence joint measurability `measurable_fwdTau_uncurry`, `measurable_fwdY_uncurry` in `(y, V, ℓ)`;
* the structure of the hitting set (`HitsLevel`: the level is reached): `fwdTau_le_iff`, `fwdTau_mem`,
  `fwdTau_eq` (`ξ² y A_{τ(ℓ)} = e^{ξℓ} − 1` for `ℓ ≥ 0`), `fwdA_lt_of_lt_fwdTau`;
* the stopping time `fwdTauE` (`ℝ≥0∞`-valued, `⊤` if the level is never reached): `isStoppingTime_fwdTauE`,
  `{τ ≤ t} = {ξ² y A_t ≥ e^{ξℓ} − 1}`;
* `ae_hitsLevel`: under `driftBMLaw a 0` with `a > 0`, a.s. `A_t → ∞`, so every level is reached.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace ConformalDimension.Radial

open LBMHigherDim LBMHigherDim.DMS

/-! ### Measurability of first hitting times -/

/-- Clamp of a real number into `[0, t]`. -/
noncomputable def clampI (t q : ℝ) : ℝ := min (max q 0) t

theorem clampI_mem {t : ℝ} (ht : 0 ≤ t) (q : ℝ) : clampI t q ∈ Icc 0 t :=
  ⟨le_min (le_max_right _ _) ht, min_le_right _ _⟩

theorem clampI_of_mem {t s : ℝ} (hs : s ∈ Icc 0 t) : clampI t s = s := by
  unfold clampI; rw [max_eq_left hs.1, min_eq_left hs.2]

theorem continuous_clampI (t : ℝ) : Continuous (clampI t) := by
  unfold clampI; fun_prop

/-- For `g` continuous and `t ≥ 0`: `∃ s ∈ [0, t], 0 ≤ g s` iff `∀ n, ∃ q ∈ ℚ, −1/(n+1) < g (clamp q)`. -/
theorem exists_nonneg_Icc_iff {g : ℝ → ℝ} (hg : Continuous g) {t : ℝ} (ht : 0 ≤ t) :
    (∃ s ∈ Icc 0 t, 0 ≤ g s) ↔ ∀ n : ℕ, ∃ q : ℚ, -(1 / ((n : ℝ) + 1)) < g (clampI t q) := by
  constructor
  · rintro ⟨s, hs, hgs⟩ n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hc : Continuous fun x => g (clampI t x) := hg.comp (continuous_clampI t)
    have hopen : IsOpen {x : ℝ | -(1 / ((n : ℝ) + 1)) < g (clampI t x)} := isOpen_lt continuous_const hc
    have hne : {x : ℝ | -(1 / ((n : ℝ) + 1)) < g (clampI t x)}.Nonempty :=
      ⟨s, by show -(1 / ((n : ℝ) + 1)) < g (clampI t s); rw [clampI_of_mem hs]; linarith⟩
    obtain ⟨q, hq⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open hopen hne
    exact ⟨q, hq⟩
  · intro h
    obtain ⟨s, hs, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_isMaxOn
      (nonempty_Icc.2 ht) hg.continuousOn
    refine ⟨s, hs, le_of_forall_pos_lt_add fun ε hε => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨q, hq⟩ := h n
    have := hmax (clampI_mem ht q)
    simp only [mem_ofPred_eq] at this
    linarith

/-- **Measurability of a hitting time**: for `g : Z → ℝ → ℝ` continuous in time and measurable in the parameter,
`z ↦ inf {t ≥ 0 : 0 ≤ g z t}` (`0` if empty) is measurable. -/
theorem measurable_sInf_hit {Z : Type*} [MeasurableSpace Z] {g : Z → ℝ → ℝ} (hgc : ∀ z, Continuous (g z))
    (hgm : ∀ t, Measurable fun z => g z t) :
    Measurable fun z => sInf {t | 0 ≤ t ∧ 0 ≤ g z t} := by
  set S : Z → Set ℝ := fun z => {t | 0 ≤ t ∧ 0 ≤ g z t}
  have hclosed : ∀ z, IsClosed (S z) := fun z =>
    (isClosed_le continuous_const continuous_id).inter (isClosed_le continuous_const (hgc z))
  have hnn : ∀ z, 0 ≤ sInf (S z) := fun z => Real.sInf_nonneg fun x hx => hx.1
  -- `E z t`: the level is reached on `[0, t]`
  set E : Z → ℝ → Prop := fun z t => ∀ n : ℕ, ∃ q : ℚ, -(1 / ((n : ℝ) + 1)) < g z (clampI t q)
  have hE : ∀ t, MeasurableSet {z | E z t} := by
    intro t
    have : {z | E z t} = ⋂ n : ℕ, ⋃ q : ℚ, {z | -(1 / ((n : ℝ) + 1)) < g z (clampI t q)} := by
      ext z; simp [E]
    rw [this]
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => measurableSet_lt measurable_const (hgm _)
  have hEiff : ∀ z, ∀ t, 0 ≤ t → (E z t ↔ ∃ s ∈ Icc 0 t, 0 ≤ g z s) := fun z t ht =>
    (exists_nonneg_Icc_iff (hgc z) ht).symm
  have hempty : ∀ z, S z = ∅ ↔ ∀ m : ℕ, ¬ E z m := by
    intro z
    constructor
    · intro h m hm
      obtain ⟨s, hs, hgs⟩ := (hEiff z m (Nat.cast_nonneg m)).1 hm
      have : s ∈ S z := ⟨hs.1, hgs⟩
      rw [h] at this; exact this
    · intro h
      refine eq_empty_iff_forall_notMem.2 fun s hs => ?_
      obtain ⟨m, hm⟩ := exists_nat_ge s
      exact h m ((hEiff z m (Nat.cast_nonneg m)).2 ⟨s, ⟨hs.1, hm⟩, hs.2⟩)
  refine measurable_of_Iic fun t => ?_
  by_cases ht : t < 0
  · have : (fun z => sInf (S z)) ⁻¹' Iic t = ∅ := by
      ext z; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact ht.trans_le (hnn z)
    rw [this]; exact MeasurableSet.empty
  push Not at ht
  have heq : (fun z => sInf (S z)) ⁻¹' Iic t = {z | ∀ m : ℕ, ¬ E z m} ∪ {z | E z t} := by
    ext z
    simp only [mem_preimage, mem_Iic, mem_union, mem_ofPred_eq]
    constructor
    · intro hz
      by_cases hS : S z = ∅
      · exact Or.inl ((hempty z).1 hS)
      · right
        have hne : (S z).Nonempty := nonempty_iff_ne_empty.2 hS
        have hmem := (hclosed z).csInf_mem hne ⟨0, fun x hx => hx.1⟩
        exact (hEiff z t ht).2 ⟨sInf (S z), ⟨hmem.1, hz⟩, hmem.2⟩
    · rintro (h | h)
      · rw [(hempty z).2 h, Real.sInf_empty]; exact ht
      · obtain ⟨s, hs, hgs⟩ := (hEiff z t ht).1 h
        exact (csInf_le (⟨0, fun x hx => hx.1⟩ : BddBelow (S z)) ⟨hs.1, hgs⟩).trans hs.2
  rw [heq]
  have h1 : {z | ∀ m : ℕ, ¬ E z m} = ⋂ m : ℕ, {z | E z m}ᶜ := by ext z; simp
  rw [h1]
  exact (MeasurableSet.iInter fun m : ℕ => (hE (m : ℝ)).compl).union (hE t)

/-! ### The additive functional is strictly increasing -/

theorem fwdA_strictMono (ξ : ℝ) (V : C(ℝ≥0, ℝ)) : StrictMono (fwdA ξ V) := by
  intro s t hst
  have h := fwdA_sub ξ V s t
  have hpos : 0 < ∫ r in s..t, Real.exp (ξ * V r.toNNReal) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on ((continuous_expFwd ξ V).intervalIntegrable _ _)
      (fun _ _ => Real.exp_pos _) hst
  linarith

theorem fwdA_pos (ξ : ℝ) (V : C(ℝ≥0, ℝ)) {t : ℝ} (ht : 0 < t) : 0 < fwdA ξ V t := by
  have := fwdA_strictMono ξ V ht
  rwa [fwdA_zero] at this

/-! ### The hitting set -/

/-- The level `e^{ξℓ} − 1` of `ξ² y A` is reached at some time `t ≥ 0`. -/
def HitsLevel (ξ y : ℝ) (V : C(ℝ≥0, ℝ)) (ℓ : ℝ) : Prop :=
  ∃ t, 0 ≤ t ∧ Real.exp (ξ * ℓ) - 1 ≤ ξ ^ 2 * y * fwdA ξ V t

section Structure

variable {ξ y : ℝ} {V : C(ℝ≥0, ℝ)} {ℓ : ℝ}

theorem fwdTau_nonneg : 0 ≤ fwdTau ξ y V ℓ := Real.sInf_nonneg fun _ hx => hx.1

theorem isClosed_hitSet (ξ y : ℝ) (V : C(ℝ≥0, ℝ)) (ℓ : ℝ) :
    IsClosed {t | 0 ≤ t ∧ Real.exp (ξ * ℓ) - 1 ≤ ξ ^ 2 * y * fwdA ξ V t} :=
  (isClosed_le continuous_const continuous_id).inter
    (isClosed_le continuous_const (continuous_const.mul (continuous_fwdA ξ V)))

theorem bddBelow_hitSet (ξ y : ℝ) (V : C(ℝ≥0, ℝ)) (ℓ : ℝ) :
    BddBelow {t | 0 ≤ t ∧ Real.exp (ξ * ℓ) - 1 ≤ ξ ^ 2 * y * fwdA ξ V t} := ⟨0, fun _ hx => hx.1⟩

/-- At a reached level, `τ(ℓ)` belongs to the hitting set. -/
theorem fwdTau_mem (h : HitsLevel ξ y V ℓ) :
    Real.exp (ξ * ℓ) - 1 ≤ ξ ^ 2 * y * fwdA ξ V (fwdTau ξ y V ℓ) := by
  obtain ⟨t, ht, hC⟩ := h
  exact ((isClosed_hitSet ξ y V ℓ).csInf_mem ⟨t, ht, hC⟩ (bddBelow_hitSet ξ y V ℓ)).2

theorem fwdTau_le_of_hit {t : ℝ} (ht : 0 ≤ t) (hC : Real.exp (ξ * ℓ) - 1 ≤ ξ ^ 2 * y * fwdA ξ V t) :
    fwdTau ξ y V ℓ ≤ t :=
  csInf_le (bddBelow_hitSet ξ y V ℓ) ⟨ht, hC⟩

/-- `τ(ℓ) ≤ t ⟺ ξ² y A_t ≥ e^{ξℓ} − 1` (`t ≥ 0`, the level being reached). -/
theorem fwdTau_le_iff (hξ : 0 < ξ) (hy : 0 < y) (h : HitsLevel ξ y V ℓ) {t : ℝ} (ht : 0 ≤ t) :
    fwdTau ξ y V ℓ ≤ t ↔ Real.exp (ξ * ℓ) - 1 ≤ ξ ^ 2 * y * fwdA ξ V t := by
  refine ⟨fun hle => (fwdTau_mem h).trans ?_, fwdTau_le_of_hit ht⟩
  have hc : 0 ≤ ξ ^ 2 * y := by positivity
  exact mul_le_mul_of_nonneg_left ((fwdA_strictMono ξ V).monotone hle) hc

theorem fwdA_lt_of_lt_fwdTau {t : ℝ} (ht : 0 ≤ t) (hlt : t < fwdTau ξ y V ℓ) :
    ξ ^ 2 * y * fwdA ξ V t < Real.exp (ξ * ℓ) - 1 := by
  by_contra hcon
  exact (fwdTau_le_of_hit ht (not_lt.1 hcon)).not_gt hlt

/-- At a reached level `ℓ ≥ 0`, `ξ² y A_{τ(ℓ)} = e^{ξℓ} − 1`. -/
theorem fwdTau_eq (hξ : 0 < ξ) (h : HitsLevel ξ y V ℓ) (hℓ : 0 ≤ ℓ) :
    ξ ^ 2 * y * fwdA ξ V (fwdTau ξ y V ℓ) = Real.exp (ξ * ℓ) - 1 := by
  refine le_antisymm ?_ (fwdTau_mem h)
  rcases eq_or_lt_of_le (fwdTau_nonneg (ξ := ξ) (y := y) (V := V) (ℓ := ℓ)) with h0 | hpos
  · rw [← h0, fwdA_zero, mul_zero, sub_nonneg]
    exact Real.one_le_exp (by positivity)
  · have hcont : ContinuousWithinAt (fun t => ξ ^ 2 * y * fwdA ξ V t) (Iio (fwdTau ξ y V ℓ))
        (fwdTau ξ y V ℓ) := (continuous_const.mul (continuous_fwdA ξ V)).continuousWithinAt
    refine le_of_tendsto hcont ?_
    filter_upwards [Ioo_mem_nhdsLT hpos] with t ht
    exact (fwdA_lt_of_lt_fwdTau ht.1.le ht.2).le

end Structure

/-! ### Joint measurability -/

theorem measurable_fwdTau_uncurry (ξ : ℝ) :
    Measurable fun p : ℝ × C(ℝ≥0, ℝ) × ℝ => fwdTau ξ p.1 p.2.1 p.2.2 := by
  have h := measurable_sInf_hit (Z := ℝ × C(ℝ≥0, ℝ) × ℝ)
    (g := fun p t => ξ ^ 2 * p.1 * fwdA ξ p.2.1 t - (Real.exp (ξ * p.2.2) - 1))
    (fun p => (continuous_const.mul (continuous_fwdA ξ p.2.1)).sub continuous_const)
    (fun t => ((measurable_const.mul measurable_fst).mul ((measurable_fwdA ξ t).comp
      (measurable_fst.comp measurable_snd))).sub
      ((Real.measurable_exp.comp (measurable_const.mul (measurable_snd.comp measurable_snd))).sub measurable_const))
  have e : (fun p : ℝ × C(ℝ≥0, ℝ) × ℝ => fwdTau ξ p.1 p.2.1 p.2.2) = fun z : ℝ × C(ℝ≥0, ℝ) × ℝ =>
      sInf {t | 0 ≤ t ∧ 0 ≤ ξ ^ 2 * z.1 * fwdA ξ z.2.1 t - (Real.exp (ξ * z.2.2) - 1)} := by
    funext p; simp only [fwdTau, sub_nonneg]
  rw [e]; exact h

theorem measurable_fwdY_uncurry (ξ : ℝ) :
    Measurable fun p : ℝ × C(ℝ≥0, ℝ) × ℝ => fwdY ξ p.1 p.2.1 p.2.2 := by
  have hpair : Measurable fun p : ℝ × C(ℝ≥0, ℝ) × ℝ => (p.2.1, fwdTau ξ p.1 p.2.1 p.2.2) :=
    (measurable_fst.comp measurable_snd).prodMk (measurable_fwdTau_uncurry ξ)
  have h1 : Measurable fun p : ℝ × C(ℝ≥0, ℝ) × ℝ => p.2.1 (fwdTau ξ p.1 p.2.1 p.2.2).toNNReal :=
    (measurable_eval_toNNReal_uncurry).comp hpair
  have h2 : Measurable fun p : ℝ × C(ℝ≥0, ℝ) × ℝ =>
      Real.exp (ξ * (p.2.1 (fwdTau ξ p.1 p.2.1 p.2.2).toNNReal - p.2.2)) :=
    Real.measurable_exp.comp (measurable_const.mul (h1.sub (measurable_snd.comp measurable_snd)))
  exact measurable_fst.mul h2

theorem measurable_fwdTau (ξ y ℓ : ℝ) : Measurable fun V : C(ℝ≥0, ℝ) => fwdTau ξ y V ℓ := by
  have hf : Measurable fun V : C(ℝ≥0, ℝ) => ((y, V, ℓ) : ℝ × C(ℝ≥0, ℝ) × ℝ) :=
    measurable_const.prodMk (measurable_id.prodMk measurable_const)
  exact (measurable_fwdTau_uncurry ξ).comp (f := fun V : C(ℝ≥0, ℝ) => ((y, V, ℓ) : ℝ × C(ℝ≥0, ℝ) × ℝ)) hf

theorem measurable_fwdY (ξ y ℓ : ℝ) : Measurable fun V : C(ℝ≥0, ℝ) => fwdY ξ y V ℓ := by
  have hf : Measurable fun V : C(ℝ≥0, ℝ) => ((y, V, ℓ) : ℝ × C(ℝ≥0, ℝ) × ℝ) :=
    measurable_const.prodMk (measurable_id.prodMk measurable_const)
  exact (measurable_fwdY_uncurry ξ).comp (f := fun V : C(ℝ≥0, ℝ) => ((y, V, ℓ) : ℝ × C(ℝ≥0, ℝ) × ℝ)) hf

theorem measurableSet_hitsLevel (ξ y ℓ : ℝ) : MeasurableSet {V : C(ℝ≥0, ℝ) | HitsLevel ξ y V ℓ} := by
  have h : {V : C(ℝ≥0, ℝ) | HitsLevel ξ y V ℓ} =
      {V | Real.exp (ξ * ℓ) - 1 ≤ ξ ^ 2 * y * fwdA ξ V (fwdTau ξ y V ℓ)} := by
    ext V
    exact ⟨fun h => fwdTau_mem h, fun h => ⟨_, fwdTau_nonneg, h⟩⟩
  rw [h]
  exact measurableSet_le measurable_const (measurable_const.mul ((measurable_fwdA_uncurry ξ).comp
    (measurable_id.prodMk (measurable_fwdTau ξ y ℓ))))

/-! ### The stopping time -/

open Classical in
/-- `τ(ℓ)` as an `ℝ≥0∞`-valued stopping time: `⊤` when the level is never reached. -/
noncomputable def fwdTauE (ξ y ℓ : ℝ) (V : C(ℝ≥0, ℝ)) : ℝ≥0∞ :=
  if HitsLevel ξ y V ℓ then ENNReal.ofReal (fwdTau ξ y V ℓ) else ⊤

theorem fwdTauE_of_hits {ξ y ℓ : ℝ} {V : C(ℝ≥0, ℝ)} (h : HitsLevel ξ y V ℓ) :
    fwdTauE ξ y ℓ V = ENNReal.ofReal (fwdTau ξ y V ℓ) := by
  simp [fwdTauE, h]

theorem fwdTauE_ne_top {ξ y ℓ : ℝ} {V : C(ℝ≥0, ℝ)} (h : HitsLevel ξ y V ℓ) : fwdTauE ξ y ℓ V ≠ ⊤ := by
  rw [fwdTauE_of_hits h]; exact ENNReal.ofReal_ne_top

theorem fwdTauE_toNNReal {ξ y ℓ : ℝ} {V : C(ℝ≥0, ℝ)} (h : HitsLevel ξ y V ℓ) :
    (fwdTauE ξ y ℓ V).toNNReal = (fwdTau ξ y V ℓ).toNNReal := by
  rw [fwdTauE_of_hits h]
  exact ENNReal.toNNReal_coe _

theorem fwdTauE_toReal {ξ y ℓ : ℝ} {V : C(ℝ≥0, ℝ)} (h : HitsLevel ξ y V ℓ) :
    (fwdTauE ξ y ℓ V).toReal = fwdTau ξ y V ℓ := by
  rw [fwdTauE_of_hits h, ENNReal.toReal_ofReal fwdTau_nonneg]

/-- `{τ(ℓ) ≤ t} = {ξ² y A_t ≥ e^{ξℓ} − 1}`. -/
theorem fwdTauE_le_iff {ξ y ℓ : ℝ} (hξ : 0 < ξ) (hy : 0 < y) (V : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    fwdTauE ξ y ℓ V ≤ t ↔ Real.exp (ξ * ℓ) - 1 ≤ ξ ^ 2 * y * fwdA ξ V t := by
  by_cases h : HitsLevel ξ y V ℓ
  · rw [fwdTauE_of_hits h, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal]
    exact fwdTau_le_iff hξ hy h t.2
  · simp only [fwdTauE, h, ite_false, top_le_iff, ENNReal.coe_ne_top, false_iff]
    exact fun hC => h ⟨t, t.2, hC⟩

/-- **`τ(ℓ)` is a stopping time** of the natural filtration (blueprint B §B3). -/
theorem isStoppingTime_fwdTauE {ξ y : ℝ} (hξ : 0 < ξ) (hy : 0 < y) (ℓ : ℝ) :
    IsStoppingTime realFilt (fwdTauE ξ y ℓ) := by
  intro t
  have e : {V : C(ℝ≥0, ℝ) | fwdTauE ξ y ℓ V ≤ t} =
      {V | Real.exp (ξ * ℓ) - 1 ≤ ξ ^ 2 * y * fwdA ξ V t} := by
    ext V; exact fwdTauE_le_iff hξ hy V t
  change MeasurableSet[realFilt t] {V : C(ℝ≥0, ℝ) | fwdTauE ξ y ℓ V ≤ t}
  rw [e]
  exact measurableSet_le measurable_const (measurable_const.mul (measurable_fwdA_realFilt ξ t))

/-! ### Almost surely every level is reached -/

/-- Pathwise: if `V_t ≥ 0` for `t ≥ T₀ ≥ 0` and `ξ > 0`, then `A_t ≥ t − T₀` for `t ≥ T₀`. -/
theorem fwdA_ge_sub {ξ : ℝ} (hξ : 0 < ξ) {V : C(ℝ≥0, ℝ)} {T₀ : ℝ} (hT₀ : 0 ≤ T₀)
    (hV : ∀ t, T₀ ≤ t → 0 ≤ V t.toNNReal) {t : ℝ} (ht : T₀ ≤ t) : t - T₀ ≤ fwdA ξ V t := by
  have h1 := fwdA_sub ξ V T₀ t
  have h2 : ∫ r in T₀..t, (1 : ℝ) ≤ ∫ r in T₀..t, Real.exp (ξ * V r.toNNReal) := by
    refine intervalIntegral.integral_mono_on ht intervalIntegrable_const
      ((continuous_expFwd ξ V).intervalIntegrable _ _) fun r hr => ?_
    exact Real.one_le_exp (mul_nonneg hξ.le (hV r hr.1))
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h2
  have h3 := fwdA_nonneg ξ V hT₀
  linarith

/-- **Almost surely `A_t → ∞`** under `driftBMLaw a 0` (`a > 0`, `ξ > 0`). -/
theorem ae_fwdA_unbounded {a ξ : ℝ} (ha : 0 < a) (hξ : 0 < ξ) :
    ∀ᵐ V ∂(driftBMLaw a 0), ∀ x : ℝ, ∃ t, 0 ≤ t ∧ x ≤ fwdA ξ V t := by
  set G : Set C(ℝ≥0, ℝ) := {V | ∀ n : ℕ, ∃ m : ℕ, (n : ℝ) ≤ fwdA ξ V m}
  have hG : MeasurableSet G := by
    have : G = ⋂ n : ℕ, ⋃ m : ℕ, {V | (n : ℝ) ≤ fwdA ξ V m} := by ext V; simp [G]
    rw [this]
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m =>
      measurableSet_le measurable_const (measurable_fwdA ξ _)
  have hGV : ∀ᵐ V ∂(driftBMLaw a 0), V ∈ G := by
    have hG' : MeasurableSet {V | V ∈ G} := hG
    rw [driftBMLaw]
    refine (ae_map_iff (measurable_driftPath a 0).aemeasurable hG').2 ?_
    filter_upwards [ae_tendsto_div_realWiener] with w hw
    -- eventually `|w_t| ≤ (a/2) t`
    have hev : ∀ᶠ t : ℝ in atTop, |w t.toNNReal / t| < a / 2 :=
      (hw.abs.eventually (gt_mem_nhds (by simpa using half_pos ha)))
    obtain ⟨T₁, hT₁⟩ := hev.exists_forall_of_atTop
    set T₀ := max T₁ 1
    have hT₀ : 0 ≤ T₀ := le_trans zero_le_one (le_max_right _ _)
    have hV : ∀ t, T₀ ≤ t → 0 ≤ driftPath a 0 w t.toNNReal := by
      intro t ht
      have ht1 : 1 ≤ t := le_trans (le_max_right _ _) ht
      have ht0 : 0 < t := by linarith
      have h1 := hT₁ t (le_trans (le_max_left _ _) ht)
      rw [abs_div, abs_of_pos ht0, div_lt_iff₀ ht0] at h1
      have h2 := (abs_lt.1 h1).1
      rw [driftPath_apply', Real.coe_toNNReal _ ht0.le]
      nlinarith
    intro n
    obtain ⟨m, hm⟩ := exists_nat_ge ((n : ℝ) + T₀)
    refine ⟨m, ?_⟩
    have := fwdA_ge_sub hξ hT₀ hV (show T₀ ≤ (m : ℝ) by linarith)
    linarith
  filter_upwards [hGV] with V hV x
  obtain ⟨n, hn⟩ := exists_nat_ge x
  obtain ⟨m, hm⟩ := hV n
  exact ⟨m, Nat.cast_nonneg m, hn.trans hm⟩

/-- **Almost surely every level is reached** (`a > 0`, `ξ > 0`, `y > 0`). -/
theorem ae_hitsLevel {a ξ y : ℝ} (ha : 0 < a) (hξ : 0 < ξ) (hy : 0 < y) :
    ∀ᵐ V ∂(driftBMLaw a 0), ∀ ℓ : ℝ, HitsLevel ξ y V ℓ := by
  filter_upwards [ae_fwdA_unbounded ha hξ] with V hV ℓ
  obtain ⟨t, ht, hx⟩ := hV ((Real.exp (ξ * ℓ) - 1) / (ξ ^ 2 * y))
  refine ⟨t, ht, ?_⟩
  have hc : 0 < ξ ^ 2 * y := by positivity
  rw [div_le_iff₀ hc] at hx
  linarith [mul_comm (fwdA ξ V t) (ξ ^ 2 * y)]

theorem ae_fwdTauE_ne_top {a ξ y : ℝ} (ha : 0 < a) (hξ : 0 < ξ) (hy : 0 < y) (ℓ : ℝ) :
    ∀ᵐ V ∂(driftBMLaw a 0), fwdTauE ξ y ℓ V ≠ ⊤ := by
  filter_upwards [ae_hitsLevel ha hξ hy] with V hV using fwdTauE_ne_top (hV ℓ)

end ConformalDimension.Radial
