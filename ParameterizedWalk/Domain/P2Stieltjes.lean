import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Integral.Layercake
import ParameterizedWalk.Brownian.QuadraticMartingale

/-!
# Lebesgue–Stieltjes integrals against continuous nondecreasing paths (packet PW2-P2)

Paper Lemma 9.10, (9.24): `E_x[∫_0^T e^{-A^µ_t} dA^ν_t]`. For a path `c : ℝ≥0 → ℝ≥0` (a path of the PCAF `A^ν`),
`pathStieltjes c` is the Stieltjes function `t ↦ c(t⁺)` on `ℝ` when `c` is nondecreasing and continuous (and `0`
otherwise, a junk value used only off a null set of paths), and

`stieltjesExpIntegral a c τ = ∫_{(0,τ]} e^{-a(t)} d(pathStieltjes c).measure(t)`

is the Lebesgue–Stieltjes integral `∫_0^τ e^{-a_t} dc_t` (Mathlib `StieltjesFunction.measure`; a continuous `c`
charges no point, so `(0, τ]` and `[0, τ]` give the same value).

* `stieltjesExpIntegral_nonneg`, `stieltjesExpIntegral_le`: `0 ≤ ∫ e^{-a} dc ≤ c(τ) - c(0)`;
* `abs_stieltjesExpIntegral_sub_le_left`: `|∫ e^{-a} dc - ∫ e^{-a'} dc| ≤ min(1, S) (c(τ) - c(0))` if
  `|a - a'| ≤ S` on `[0, τ]`;
* `abs_stieltjesExpIntegral_sub_le_right` (layer cake): `|∫ e^{-a} dc - ∫ e^{-a} dc'| ≤ 2S` if `|c - c'| ≤ S` on
  `[0, τ]` and `a` is nondecreasing (so `e^{-a}` is nonincreasing with values in `(0, 1]`);
* `stieltjesExpIntegral_timeIntegral`: for `c = ∫_0^· b`, `b ≥ 0` continuous, the integral is `∫_0^τ e^{-a} b`.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ParameterizedWalk

/-- The Stieltjes function `t ↦ c(t⁺)` of a nondecreasing continuous path `c` (`0` if `c` is not). -/
noncomputable def pathStieltjes (c : ℝ≥0 → ℝ≥0) : StieltjesFunction ℝ := by
  classical
  exact if h : Monotone c ∧ Continuous c then
    { toFun := fun t => (c t.toNNReal : ℝ)
      mono' := fun s t hst => NNReal.coe_le_coe.2 (h.1 (Real.toNNReal_le_toNNReal hst))
      right_continuous' := fun t =>
        (NNReal.continuous_coe.comp (h.2.comp continuous_real_toNNReal)).continuousWithinAt }
  else 0

/-- `∫_0^τ e^{-a_t} dc_t`: the Lebesgue–Stieltjes integral of `t ↦ e^{-a(t)}` over `(0, τ]` against `dc`. -/
noncomputable def stieltjesExpIntegral (a c : ℝ≥0 → ℝ≥0) (τ : ℝ≥0) : ℝ :=
  ∫ t in Ioc (0 : ℝ) τ, Real.exp (-(a t.toNNReal : ℝ)) ∂(pathStieltjes c).measure

section Basic

variable {c : ℝ≥0 → ℝ≥0}

theorem pathStieltjes_apply (hm : Monotone c) (hc : Continuous c) (t : ℝ) :
    pathStieltjes c t = c t.toNNReal := by
  simp [pathStieltjes, hm, hc]

theorem continuous_pathStieltjes (hm : Monotone c) (hc : Continuous c) : Continuous (pathStieltjes c) := by
  have : (pathStieltjes c : ℝ → ℝ) = fun t => (c t.toNNReal : ℝ) := funext (pathStieltjes_apply hm hc)
  rw [this]
  exact NNReal.continuous_coe.comp (hc.comp continuous_real_toNNReal)

theorem measure_pathStieltjes_Ioc (hm : Monotone c) (hc : Continuous c) (s t : ℝ) :
    (pathStieltjes c).measure (Ioc s t) = ENNReal.ofReal ((c t.toNNReal : ℝ) - c s.toNNReal) := by
  rw [StieltjesFunction.measure_Ioc, pathStieltjes_apply hm hc, pathStieltjes_apply hm hc]

theorem leftLim_pathStieltjes (hm : Monotone c) (hc : Continuous c) (t : ℝ) :
    Function.leftLim (pathStieltjes c) t = pathStieltjes c t :=
  (continuous_pathStieltjes hm hc).continuousWithinAt.leftLim_eq

theorem measure_pathStieltjes_Ioo (hm : Monotone c) (hc : Continuous c) (s t : ℝ) :
    (pathStieltjes c).measure (Ioo s t) = ENNReal.ofReal ((c t.toNNReal : ℝ) - c s.toNNReal) := by
  rw [StieltjesFunction.measure_Ioo, leftLim_pathStieltjes hm hc, pathStieltjes_apply hm hc,
    pathStieltjes_apply hm hc]

theorem measure_pathStieltjes_Ioc_lt_top (s t : ℝ) : (pathStieltjes c).measure (Ioc s t) < ⊤ := by
  rw [StieltjesFunction.measure_Ioc]
  exact ENNReal.ofReal_lt_top

instance isFiniteMeasure_restrict_pathStieltjes (s t : ℝ) :
    IsFiniteMeasure ((pathStieltjes c).measure.restrict (Ioc s t)) :=
  isFiniteMeasure_restrict.2 (measure_pathStieltjes_Ioc_lt_top s t).ne

theorem measureReal_pathStieltjes_Ioc_zero (hm : Monotone c) (hc : Continuous c) (τ : ℝ≥0) :
    (pathStieltjes c).measure.real (Ioc (0 : ℝ) τ) = (c τ : ℝ) - c 0 := by
  rw [measureReal_def, measure_pathStieltjes_Ioc hm hc, Real.toNNReal_coe, Real.toNNReal_zero,
    ENNReal.toReal_ofReal (sub_nonneg.2 (NNReal.coe_le_coe.2 (hm (zero_le : (0 : ℝ≥0) ≤ τ))))]

end Basic

section Bounds

variable {a a' c c' : ℝ≥0 → ℝ≥0} {τ : ℝ≥0}

/-- `|e^{-s} - e^{-t}| ≤ |s - t|` for `s, t ≥ 0`. -/
theorem abs_exp_neg_sub_exp_neg_le_of_nonneg {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |Real.exp (-s) - Real.exp (-t)| ≤ |s - t| := by
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm, abs_sub_comm s t]
    exact this ht hs (le_of_not_ge hst)
  have h1 : Real.exp (-t) ≤ Real.exp (-s) := Real.exp_le_exp.2 (by linarith)
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  have h2 : 1 - (t - s) ≤ Real.exp (-(t - s)) := by
    have := Real.add_one_le_exp (-(t - s))
    linarith
  have h3 : Real.exp (-t) = Real.exp (-s) * Real.exp (-(t - s)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h4 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h5 : 0 < Real.exp (-s) := Real.exp_pos _
  rw [h3]
  have ht' : 0 ≤ t - s := by linarith
  nlinarith

/-- `t ↦ e^{-a(t⁺)}` is measurable for nondecreasing `a`. -/
theorem measurable_exp_neg_path (ha : Monotone a) :
    Measurable fun t : ℝ => Real.exp (-(a t.toNNReal : ℝ)) := by
  have hmono : Monotone fun t : ℝ => (a t.toNNReal : ℝ) := fun s t hst =>
    NNReal.coe_le_coe.2 (ha (Real.toNNReal_le_toNNReal hst))
  exact Real.measurable_exp.comp hmono.measurable.neg

theorem integrableOn_exp_neg_path (ha : Monotone a) :
    IntegrableOn (fun t : ℝ => Real.exp (-(a t.toNNReal : ℝ))) (Ioc (0 : ℝ) τ) (pathStieltjes c).measure := by
  refine Integrable.of_bound (C := 1) (measurable_exp_neg_path ha).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  simp

theorem stieltjesExpIntegral_nonneg : 0 ≤ stieltjesExpIntegral a c τ :=
  integral_nonneg fun _ => (Real.exp_pos _).le

/-- `∫_0^τ e^{-a} dc ≤ c(τ) - c(0)`. -/
theorem stieltjesExpIntegral_le (hm : Monotone c) (hc : Continuous c) :
    stieltjesExpIntegral a c τ ≤ (c τ : ℝ) - c 0 := by
  rw [← measureReal_pathStieltjes_Ioc_zero hm hc τ, stieltjesExpIntegral]
  have := norm_setIntegral_le_of_norm_le_const (μ := (pathStieltjes c).measure) (s := Ioc (0 : ℝ) τ)
    (C := 1) (measure_pathStieltjes_Ioc_lt_top 0 τ) (f := fun t => Real.exp (-(a t.toNNReal : ℝ)))
    (fun t _ => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      simp)
  rw [one_mul] at this
  exact (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at this)

/-- **Change of the exponent**: `|∫ e^{-a} dc - ∫ e^{-a'} dc| ≤ min(1, S) (c(τ) - c(0))` if `|a - a'| ≤ S` on
`[0, τ]`. -/
theorem abs_stieltjesExpIntegral_sub_le_left (ha : Monotone a) (ha' : Monotone a') (hm : Monotone c)
    (hc : Continuous c) {S : ℝ} (hS : ∀ t ≤ τ, |(a t : ℝ) - a' t| ≤ S) :
    |stieltjesExpIntegral a c τ - stieltjesExpIntegral a' c τ| ≤ min 1 S * ((c τ : ℝ) - c 0) := by
  rw [stieltjesExpIntegral, stieltjesExpIntegral,
    ← integral_sub (integrableOn_exp_neg_path ha) (integrableOn_exp_neg_path ha')]
  have hb := norm_setIntegral_le_of_norm_le_const (μ := (pathStieltjes c).measure) (s := Ioc (0 : ℝ) τ)
    (C := min 1 S) (measure_pathStieltjes_Ioc_lt_top 0 τ)
    (f := fun t : ℝ => Real.exp (-(a t.toNNReal : ℝ)) - Real.exp (-(a' t.toNNReal : ℝ))) (fun t ht => by
      have htτ : t.toNNReal ≤ τ := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht.1.le]
        exact ht.2
      have h1 : |Real.exp (-(a t.toNNReal : ℝ)) - Real.exp (-(a' t.toNNReal : ℝ))| ≤
          |(a t.toNNReal : ℝ) - a' t.toNNReal| :=
        abs_exp_neg_sub_exp_neg_le_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
      have h2 : |Real.exp (-(a t.toNNReal : ℝ)) - Real.exp (-(a' t.toNNReal : ℝ))| ≤ 1 := by
        have e1 := Real.exp_pos (-(a t.toNNReal : ℝ))
        have e2 := Real.exp_pos (-(a' t.toNNReal : ℝ))
        have e3 : Real.exp (-(a t.toNNReal : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
        have e4 : Real.exp (-(a' t.toNNReal : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
        rw [abs_le]; constructor <;> linarith
      rw [Real.norm_eq_abs]
      exact le_min h2 (h1.trans (hS _ htτ)))
  rw [measureReal_pathStieltjes_Ioc_zero hm hc τ, Real.norm_eq_abs] at hb
  exact hb

end Bounds

section LayerCake

variable {a c c' : ℝ≥0 → ℝ≥0} {τ : ℝ≥0}

/-- The mass of a lower subset of `(0, τ]`: `c(σ) - c(0)`, `σ` its supremum (`σ = 0` for the empty set). -/
theorem measureReal_pathStieltjes_lowerSet (hm : Monotone c) (hc : Continuous c) {L : Set ℝ}
    (hL : IsLowerSet L) :
    (pathStieltjes c).measure.real (L ∩ Ioc (0 : ℝ) τ) =
      (c (sSup (L ∩ Ioc (0 : ℝ) τ)).toNNReal : ℝ) - c 0 := by
  set S := L ∩ Ioc (0 : ℝ) τ with hSdef
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Real.sSup_empty, Real.toNNReal_zero, sub_self, measureReal_empty]
  have hbdd : BddAbove S := ⟨τ, fun t ht => ht.2.2⟩
  set σ := sSup S with hσ
  have hsub₁ : Ioo (0 : ℝ) σ ⊆ S := by
    intro t ht
    obtain ⟨s, hs, hts⟩ := exists_lt_of_lt_csSup hS ht.2
    exact ⟨hL hts.le hs.1, ht.1, hts.le.trans hs.2.2⟩
  have hsub₂ : S ⊆ Ioc (0 : ℝ) σ := fun t ht => ⟨ht.2.1, le_csSup hbdd ht⟩
  have h₁ := measure_mono (μ := (pathStieltjes c).measure) hsub₁
  have h₂ := measure_mono (μ := (pathStieltjes c).measure) hsub₂
  rw [measure_pathStieltjes_Ioo hm hc] at h₁
  rw [measure_pathStieltjes_Ioc hm hc] at h₂
  have heq : (pathStieltjes c).measure S = ENNReal.ofReal ((c σ.toNNReal : ℝ) - c (0 : ℝ).toNNReal) :=
    le_antisymm h₂ h₁
  rw [measureReal_def, heq, Real.toNNReal_zero, ENNReal.toReal_ofReal
    (sub_nonneg.2 (NNReal.coe_le_coe.2 (hm (zero_le : (0 : ℝ≥0) ≤ σ.toNNReal))))]

/-- **Change of the integrator** (layer cake): for nondecreasing `a`, `|∫ e^{-a} dc - ∫ e^{-a} dc'| ≤ 2S` if
`|c - c'| ≤ S` on `[0, τ]`. -/
theorem abs_stieltjesExpIntegral_sub_le_right (ha : Monotone a) (hm : Monotone c) (hc : Continuous c)
    (hm' : Monotone c') (hc' : Continuous c') {S : ℝ} (hS : ∀ t ≤ τ, |(c t : ℝ) - c' t| ≤ S) :
    |stieltjesExpIntegral a c τ - stieltjesExpIntegral a c' τ| ≤ 2 * S := by
  set e : ℝ → ℝ := fun t => Real.exp (-(a t.toNNReal : ℝ)) with he
  have hem : Measurable e := measurable_exp_neg_path ha
  have hanti : Antitone e := fun s t hst => by
    simp only [he]
    exact Real.exp_le_exp.2 (neg_le_neg (NNReal.coe_le_coe.2 (ha (Real.toNNReal_le_toNNReal hst))))
  have he1 : ∀ t, e t ≤ 1 := fun t => Real.exp_le_one_iff.2 (by simp)
  have he0 : ∀ t, 0 ≤ e t := fun t => (Real.exp_pos _).le
  have hlower : ∀ s : ℝ, IsLowerSet {t | s < e t} := fun s x y hyx hx =>
    lt_of_lt_of_le hx (hanti hyx)
  have hmeasS : ∀ s : ℝ, MeasurableSet {t | s < e t} := fun s => measurableSet_lt measurable_const hem
  -- the layer-cake formula for both measures
  have hlayer : ∀ (b : ℝ≥0 → ℝ≥0), Monotone b → Continuous b →
      stieltjesExpIntegral a b τ = ∫ s in Ioc (0 : ℝ) 1,
        ((b (sSup ({t | s < e t} ∩ Ioc (0 : ℝ) τ)).toNNReal : ℝ) - b 0) := by
    intro b hbm hbc
    have hint : Integrable e ((pathStieltjes b).measure.restrict (Ioc (0 : ℝ) τ)) :=
      integrableOn_exp_neg_path ha
    rw [stieltjesExpIntegral, hint.integral_eq_integral_meas_lt (Eventually.of_forall he0)]
    have hzero : ∀ s ∈ Ioi (1 : ℝ),
        ((pathStieltjes b).measure.restrict (Ioc (0 : ℝ) τ)).real {t | s < e t} = 0 := by
      intro s hs
      have : {t | s < e t} = ∅ := by
        ext t
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        exact (he1 t).trans (le_of_lt hs)
      rw [this, measureReal_empty]
    have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    have hm0 : ∫ s in Ioi (1 : ℝ),
        ((pathStieltjes b).measure.restrict (Ioc (0 : ℝ) τ)).real {t | s < e t} = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero hzero
    have hint2 : IntegrableOn (fun s => ((pathStieltjes b).measure.restrict (Ioc (0 : ℝ) τ)).real {t | s < e t})
        (Ioc 0 1) := by
      refine Measure.integrableOn_of_bounded (M := (pathStieltjes b).measure.real (Ioc (0 : ℝ) τ))
        (by simp) ?_ (Eventually.of_forall fun s => ?_)
      · refine (Antitone.measurable fun s s' hss' => ?_).aestronglyMeasurable
        refine measureReal_mono (fun t ht => lt_of_le_of_lt hss' ht) (measure_ne_top _ _)
      · rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, measureReal_restrict_apply (hmeasS s)]
        exact measureReal_mono inter_subset_right (measure_pathStieltjes_Ioc_lt_top 0 τ).ne
    have hint3 : IntegrableOn (fun s => ((pathStieltjes b).measure.restrict (Ioc (0 : ℝ) τ)).real {t | s < e t})
        (Ioi 1) := by
      refine (integrableOn_zero).congr_fun (fun s hs => (hzero s hs).symm) measurableSet_Ioi
    rw [hsplit, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint2 hint3, hm0, add_zero]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
    rw [measureReal_restrict_apply (hmeasS s), measureReal_pathStieltjes_lowerSet hbm hbc (hlower s)]
  rw [hlayer c hm hc, hlayer c' hm' hc']
  have hbd : ∀ s, |((c (sSup ({t | s < e t} ∩ Ioc (0 : ℝ) τ)).toNNReal : ℝ) - c 0) -
      ((c' (sSup ({t | s < e t} ∩ Ioc (0 : ℝ) τ)).toNNReal : ℝ) - c' 0)| ≤ 2 * S := by
    intro s
    set σ := sSup ({t | s < e t} ∩ Ioc (0 : ℝ) τ)
    have hστ : σ.toNNReal ≤ τ := by
      rcases ({t | s < e t} ∩ Ioc (0 : ℝ) τ).eq_empty_or_nonempty with h | h
      · simp only [σ, h, Real.sSup_empty, Real.toNNReal_zero, zero_le]
      · rw [Real.toNNReal_le_iff_le_coe]
        exact csSup_le h fun t ht => ht.2.2
    have h1 := hS _ hστ
    have h2 := hS 0 (zero_le : (0 : ℝ≥0) ≤ τ)
    calc _ = |((c σ.toNNReal : ℝ) - c' σ.toNNReal) - ((c 0 : ℝ) - c' 0)| := by ring_nf
      _ ≤ |(c σ.toNNReal : ℝ) - c' σ.toNNReal| + |(c 0 : ℝ) - c' 0| := abs_sub _ _
      _ ≤ 2 * S := by linarith
  have hbm : ∀ (b : ℝ≥0 → ℝ≥0), Monotone b →
      Measurable fun s : ℝ => ((b (sSup ({t | s < e t} ∩ Ioc (0 : ℝ) τ)).toNNReal : ℝ) - b 0) := by
    intro b hbm'
    refine (Antitone.measurable fun s s' hss' => ?_).sub measurable_const
    refine NNReal.coe_le_coe.2 (hbm' (Real.toNNReal_le_toNNReal ?_))
    rcases ({t | s' < e t} ∩ Ioc (0 : ℝ) τ).eq_empty_or_nonempty with h | h
    · rw [h, Real.sSup_empty]
      rcases ({t | s < e t} ∩ Ioc (0 : ℝ) τ).eq_empty_or_nonempty with h' | h'
      · rw [h', Real.sSup_empty]
      · exact le_csSup_of_le ⟨τ, fun t ht => ht.2.2⟩ h'.some_mem h'.some_mem.2.1.le
    · exact csSup_le_csSup ⟨τ, fun t ht => ht.2.2⟩ h
        (fun t ht => ⟨lt_of_le_of_lt hss' ht.1, ht.2⟩)
  have hfi : ∀ (b : ℝ≥0 → ℝ≥0), Monotone b →
      IntegrableOn (fun s : ℝ => ((b (sSup ({t | s < e t} ∩ Ioc (0 : ℝ) τ)).toNNReal : ℝ) - b 0))
        (Ioc 0 1) := by
    intro b hbm'
    refine Measure.integrableOn_of_bounded (M := (b τ : ℝ) + b 0) (by simp)
      (hbm b hbm').aestronglyMeasurable (Eventually.of_forall fun s => ?_)
    set σ := sSup ({t | s < e t} ∩ Ioc (0 : ℝ) τ)
    have hστ : σ.toNNReal ≤ τ := by
      rcases ({t | s < e t} ∩ Ioc (0 : ℝ) τ).eq_empty_or_nonempty with h | h
      · simp only [σ, h, Real.sSup_empty, Real.toNNReal_zero, zero_le]
      · rw [Real.toNNReal_le_iff_le_coe]
        exact csSup_le h fun t ht => ht.2.2
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (NNReal.coe_nonneg _), abs_of_nonneg (NNReal.coe_nonneg _)]
    exact add_le_add (NNReal.coe_le_coe.2 (hbm' hστ)) le_rfl
  rw [← integral_sub (hfi c hm) (hfi c' hm'), ← Real.norm_eq_abs]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (0 : ℝ) 1) (C := 2 * S)
    (by simp) (fun s _ => by rw [Real.norm_eq_abs]; exact hbd s)
  rwa [Real.volume_real_Ioc_of_le zero_le_one, sub_zero, mul_one] at this

end LayerCake

section AbsolutelyContinuous

variable {b : ℝ≥0 → ℝ}

/-- The density `t ↦ b(t⁺) 1_{t > 0}` (as an `ℝ≥0`-valued function). -/
noncomputable def pathDensity (b : ℝ≥0 → ℝ) (t : ℝ) : ℝ≥0 :=
  ((Ioi (0 : ℝ)).indicator (fun t => b t.toNNReal) t).toNNReal

theorem measurable_pathDensity (hb : Continuous b) : Measurable (pathDensity b) :=
  ((hb.comp continuous_real_toNNReal).measurable.indicator measurableSet_Ioi).real_toNNReal

/-- The time integral `t ↦ ∫_0^t b` of a continuous `b ≥ 0`, as an `ℝ≥0`-valued path. -/
noncomputable def timeIntegralPath (b : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ≥0 := (timeIntegral b t).toNNReal

theorem timeIntegral_nonneg_of_forall (hb0 : ∀ t, 0 ≤ b t) (t : ℝ≥0) : 0 ≤ timeIntegral b t :=
  intervalIntegral.integral_nonneg t.coe_nonneg fun _ _ => hb0 _

theorem coe_timeIntegralPath (_hb : Continuous b) (hb0 : ∀ t, 0 ≤ b t) (t : ℝ≥0) :
    (timeIntegralPath b t : ℝ) = timeIntegral b t :=
  Real.coe_toNNReal _ (timeIntegral_nonneg_of_forall hb0 t)

theorem monotone_timeIntegralPath (hb : Continuous b) (hb0 : ∀ t, 0 ≤ b t) :
    Monotone (timeIntegralPath b) := fun s t hst => by
  rw [← NNReal.coe_le_coe, coe_timeIntegralPath hb hb0, coe_timeIntegralPath hb hb0]
  exact timeIntegral_mono_time hb hb0 hst

theorem continuous_timeIntegralPath (hb : Continuous b) : Continuous (timeIntegralPath b) :=
  continuous_real_toNNReal.comp (continuous_timeIntegral hb)

/-- The Stieltjes measure of `∫_0^· b` is `b(t⁺) 1_{t>0} dt`. -/
theorem pathStieltjes_timeIntegralPath_measure (hb : Continuous b) (hb0 : ∀ t, 0 ≤ b t) :
    (pathStieltjes (timeIntegralPath b)).measure = volume.withDensity fun t => (pathDensity b t : ℝ≥0∞) := by
  have hm := monotone_timeIntegralPath hb hb0
  have hc := continuous_timeIntegralPath hb
  refine Measure.ext_of_Ioc _ _ fun s t hst => ?_
  rw [measure_pathStieltjes_Ioc hm hc, withDensity_apply _ measurableSet_Ioc,
    coe_timeIntegralPath hb hb0, coe_timeIntegralPath hb hb0, timeIntegral_sub hb]
  have hcont : Continuous fun u : ℝ => b u.toNNReal := hb.comp continuous_real_toNNReal
  have hset : Ioc s t ∩ Ioi (0 : ℝ) = Ioc (s.toNNReal : ℝ) (t.toNNReal : ℝ) := by
    ext u
    simp only [mem_inter_iff, mem_Ioc, mem_Ioi, Real.coe_toNNReal']
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨max_lt h1 h3, le_max_of_le_left h2⟩
    · rintro ⟨h1, h2⟩
      have h3 : 0 < u := lt_of_le_of_lt (le_max_right _ _) h1
      exact ⟨⟨lt_of_le_of_lt (le_max_left _ _) h1, (le_max_iff.1 h2).resolve_right (not_le.2 h3)⟩, h3⟩
  have hle : (s.toNNReal : ℝ) ≤ t.toNNReal := NNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal hst.le)
  have hint : IntegrableOn (fun u => ((Ioi (0 : ℝ)).indicator (fun u => b u.toNNReal) u)) (Ioc s t) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := |t|)).exists_bound_of_continuousOn
      hcont.continuousOn
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, abs_nonneg t⟩)
    refine Measure.integrableOn_of_bounded (M := C) (by simp)
      ((hcont.measurable.indicator measurableSet_Ioi).aestronglyMeasurable) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun u hu => ?_
    by_cases hu0 : u ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hu0]
      exact hC u ⟨le_of_lt hu0, hu.2.trans (le_abs_self t)⟩
    · rw [indicator_of_notMem hu0, norm_zero]; exact hC0
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc s t)] fun u => ((Ioi (0 : ℝ)).indicator (fun u => b u.toNNReal) u) :=
    Eventually.of_forall fun u => by
      show (0 : ℝ) ≤ (Ioi (0 : ℝ)).indicator (fun u => b u.toNNReal) u
      by_cases hu0 : u ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hu0]; exact hb0 _
      · rw [indicator_of_notMem hu0]
  have hlin : ∫⁻ u in Ioc s t, (pathDensity b u : ℝ≥0∞) =
      ENNReal.ofReal (∫ u in Ioc s t, (Ioi (0 : ℝ)).indicator (fun u => b u.toNNReal) u) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
    rfl
  rw [hlin, setIntegral_indicator measurableSet_Ioi, hset, intervalIntegral.integral_of_le hle]

/-- **The Stieltjes integral against an absolutely continuous path**: for `c = ∫_0^· b`, `b ≥ 0` continuous,
`∫_0^τ e^{-a} dc = ∫_0^τ e^{-a(u)} b(u) du`. -/
theorem stieltjesExpIntegral_timeIntegralPath (hb : Continuous b) (hb0 : ∀ t, 0 ≤ b t) (a : ℝ≥0 → ℝ≥0)
    (τ : ℝ≥0) :
    stieltjesExpIntegral a (timeIntegralPath b) τ = timeIntegral (fun u => Real.exp (-(a u : ℝ)) * b u) τ := by
  rw [stieltjesExpIntegral, pathStieltjes_timeIntegralPath_measure hb hb0,
    setIntegral_withDensity_eq_setIntegral_smul (measurable_pathDensity hb) _ measurableSet_Ioc, timeIntegral,
    intervalIntegral.integral_of_le τ.coe_nonneg]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  have hu0 : u ∈ Ioi (0 : ℝ) := hu.1
  have hd : (pathDensity b u : ℝ) = b u.toNNReal := by
    simp only [pathDensity, indicator_of_mem hu0]
    exact Real.coe_toNNReal _ (hb0 _)
  rw [NNReal.smul_def, smul_eq_mul, hd, mul_comm]

end AbsolutelyContinuous

end ParameterizedWalk
