import NonposCharge.Proofs.S08MeanEne
import NonposCharge.Proofs.S08MeanHyp
import NonposCharge.Proofs.S08Occ

/-!
# Proposition 8.5 (`prop:conc`), part 15: the band energy at one scale

`dl f = min{F_κ/F - 1, 1}`. On the event of Proposition 8.2 the graph `G_ι` has `θ ≤ β + (C+1) dl f` (`theta_sel`). `lint_band`: the energy at the scale `σ`, integrated over the noise.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs.Mean

variable {d : ℕ} {K : NoiseKernel d}

variable [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable (S : Setup K P) (ξ η : ℝ) (a : ℕ) (M : MarkData d) (G : ℕ → Set (Space d)) (k : ℕ)

/-- `F` as a real function -/
def mF (f : Fld d) : ℝ := (S.markF ξ η a M (co f)).toReal

/-- `min{F_κ/F - 1, 1}` -/
def dl (f : Fld d) : ℝ := min (Fr S ξ η a M G k f / mF S ξ η a M f - 1) 1

variable {S ξ η a M G k}

theorem measurable_mF (hξ : 0 < ξ) (hM : M.Valid) : Measurable (mF S ξ η a M) := by
  have hl : 0 ≤ M.lam := zero_le_one.trans hM.one_le
  have hrat : ∀ f : Fld d, S.markF ξ η a M (co f) = ⨅ G ∈ ratSegGraphs d, S.markJ ξ η a M (co f) G := fun f =>
    markF_eq_rat S hξ η a M hl fun j => (f j).continuous
  refine ENNReal.measurable_toReal.comp ?_
  simp only [hrat]
  exact Measurable.biInf _ countable_ratSegGraphs fun G hG => (continuous_markJ S hξ η a M hl hM.le (ratSegGraphs_subset hG)).measurable

theorem two_envC_le_mF (hξ : 0 < ξ) (hM : M.Valid) (f : Fld d) : 2 * S.envC ξ η M.n ≤ mF S ξ η a M f :=
  (ENNReal.ofReal_le_iff_le_toReal (markF_lt_top S ξ η a M _).ne).1 (le_markF S hξ η a M (zero_le_one.trans hM.one_le) _)

theorem mF_pos (hξ : 0 < ξ) (hM : M.Valid) (f : Fld d) : 0 < mF S ξ η a M f :=
  (mul_pos two_pos (S.envC_pos hξ η M.n)).trans_le (two_envC_le_mF hξ hM f)

theorem mF_le_Jr (f : Fld d) {A : Set (Space d)} (hA : A ∈ segGraphs d) : mF S ξ η a M f ≤ Jr S ξ η a M f A :=
  ENNReal.toReal_mono (Jr_ne_top f hA) (iInf₂_le _ hA)

theorem mF_le_Fr (hG : ∀ l, G l ∈ segGraphs d) (f : Fld d) : mF S ξ η a M f ≤ Fr S ξ η a M G k f :=
  Finset.le_inf' _ _ fun l _ => mF_le_Jr f (hG l)

theorem dl_nonneg (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) (f : Fld d) : 0 ≤ dl S ξ η a M G k f :=
  le_min (sub_nonneg.2 ((one_le_div (mF_pos hξ hM f)).2 (mF_le_Fr hG f))) zero_le_one

theorem dl_le_one (f : Fld d) : dl S ξ η a M G k f ≤ 1 := min_le_right _ _

theorem measurable_dl (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) : Measurable (dl S ξ η a M G k) :=
  (((continuous_Fr hξ hM hG).measurable.div (measurable_mF hξ hM)).sub_const 1).min measurable_const

variable (S ξ η a M) in
/-- the event of Proposition 8.2 at the side length `r` -/
def Good (β C r : ℝ) (f : Fld d) : Prop :=
  ∀ δ ∈ Icc (0 : ℝ) 1, ∀ G ∈ S.nearMin ξ η a M (co f) δ, ∀ x : Space d, S.theta ξ η a M (co f) G (cbox x r) ≤ ENNReal.ofReal (β + C * δ)

theorem theta_sel (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) {β C r : ℝ} (hβ : 0 ≤ β) (hC : 0 ≤ C) {f : Fld d} (h : Good S ξ η a M β C r f)
    {l : ℕ} (hl : f ∈ sel S ξ η a M G k l) (x : Space d) : S.theta ξ η a M (co f) (G l) (cbox x r) ≤ ENNReal.ofReal (β + (C + 1) * dl S ξ η a M G k f) := by
  have hF := mF_pos hξ hM (S := S) (η := η) (a := a) f
  have hE := S.envC_pos hξ η M.n
  have hFr := Fr_pos (a := a) (k := k) hξ hM hG f (S := S) (η := η)
  have hd0 := dl_nonneg (S := S) (η := η) (a := a) (k := k) hξ hM hG f
  have hJ : S.markJ ξ η a M (co f) (G l) = ENNReal.ofReal (Fr S ξ η a M G k f) := by
    rw [← hl.2.1, Jr, ENNReal.ofReal_toReal (Jr_ne_top f (hG l))]
  rcases le_or_gt (Fr S ξ η a M G k f / mF S ξ η a M f - 1) 1 with h1 | h1
  · have e : dl S ξ η a M G k f = Fr S ξ η a M G k f / mF S ξ η a M f - 1 := min_eq_left h1
    refine (h (dl S ξ η a M G k f) ⟨hd0, dl_le_one f⟩ (G l) ⟨hG l, ?_, ?_⟩ x).trans (ENNReal.ofReal_le_ofReal (by nlinarith))
    · have hF' : S.markF ξ η a M (co f) = ENNReal.ofReal (mF S ξ η a M f) := (ENNReal.ofReal_toReal (markF_lt_top S ξ η a M _).ne).symm
      rw [hJ, hF', ← ENNReal.ofReal_mul (by linarith), e, add_sub_cancel, div_mul_cancel₀ _ hF.ne']
    · rw [hJ]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 := hl.1
      rw [gk, min_lt_iff] at h2
      rcases h2 with h2 | h2
      · rw [cap, Real.log_lt_iff_lt_exp (div_pos hFr hE), Real.exp_add, Real.exp_log two_pos, div_lt_iff₀ hE] at h2
        exact h2.le
      · exact absurd h2 (lt_irrefl _)
  · have e : dl S ξ η a M G k f = 1 := min_eq_right h1.le
    refine (Occ.theta_le_one S ξ η a M _ _ _).trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by rw [e]; linarith)

variable (S ξ η a M G k) in
/-- `𝖬` for `u ∈ C_1`, and `0` for the other `u` -/
def M0 (p : Space d × Fld d) (q : ℝ × Space d) : ℝ := (cbox (0 : Space d) 1).indicator (fun u => Mk S ξ η a M G k u p.2 q) p.1

theorem measurable_M0 (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) : Measurable fun p : (Space d × Fld d) × (ℝ × Space d) => M0 S ξ η a M G k p.1 p.2 := by
  have h : (fun p : (Space d × Fld d) × (ℝ × Space d) => M0 S ξ η a M G k p.1 p.2) =
      (Prod.fst ∘ Prod.fst ⁻¹' cbox (0 : Space d) 1).indicator fun p => Mk S ξ η a M G k p.1.1 p.1.2 p.2 := rfl
  rw [h]
  exact (measurable_Mk hξ hM hG).indicator (measurable_fst.fst (HigherDimLFPP.DGZ.isClosed_cbox _ _).measurableSet)

theorem M0_nonneg (hξ : 0 < ξ) (p : Space d × Fld d) (q : ℝ × Space d) : 0 ≤ M0 S ξ η a M G k p q := indicator_nonneg (fun _ _ => Mk_nonneg hξ _ _ _) _

theorem M0_le_Mk (hξ : 0 < ξ) (p : Space d × Fld d) (q : ℝ × Space d) : M0 S ξ η a M G k p q ≤ Mk S ξ η a M G k p.1 p.2 q :=
  indicator_le_self' (fun _ _ => Mk_nonneg hξ _ _ _) _

theorem M0_region {R : ℝ} (hR : IsKernelRadius K R) (hG : ∀ l, G l ∈ segGraphs d) (p : Space d × Fld d) {q : ℝ × Space d} (hq : q ∉ region d M.n R) :
    M0 S ξ η a M G k p q = 0 := by
  by_cases hu : p.1 ∈ cbox (0 : Space d) 1
  · rw [M0, indicator_of_mem hu, Mk_region hR hG hu _ hq]
  · rw [M0, indicator_of_notMem hu]

/-- **The band energy at the scale `σ`.** -/
theorem lint_band (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) {R : ℝ} (hR : IsKernelRadius K R) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x, K.1 x ≤ B)
    (ϖ : Measure (Space d)) [IsProbabilityMeasure ϖ] (Λ : Measure (Fld d)) [SFinite Λ] {T : Fld d → ℝ} (hT0 : ∀ f, 0 ≤ T f) {σ : ℝ} (hσ : σ ∈ Ioo ((2 : ℝ) ^ (-(M.n : ℝ))) 1)
    (hT : ∀ f, ∀ l ≤ k, f ∈ sel S ξ η a M G k l → ∀ x, S.theta ξ η a M (co f) (G l) (cbox x (R * σ)) ≤ ENNReal.ofReal (T f)) :
    ∫⁻ y, ∫⁻ p, ENNReal.ofReal (M0 S ξ η a M G k p (σ, y) ^ 2) ∂(ϖ.prod Λ) ≤ ENNReal.ofReal (ξ ^ 2 * (B * Ki K) / σ) * ∫⁻ f, ENNReal.ofReal (T f) ∂Λ := by
  have h0 : 0 < σ := (scale_pos _).trans hσ.1
  have hKi := Ki_nonneg K
  have hc : 0 ≤ ξ ^ 2 * (B * Ki K) / σ := by positivity
  rw [lintegral_lintegral_swap (f := fun y p => ENNReal.ofReal (M0 S ξ η a M G k p (σ, y) ^ 2))]
  · refine (lintegral_mono (g := fun p => ENNReal.ofReal (ξ ^ 2 * (B * Ki K) / σ) * ENNReal.ofReal (T p.2)) fun p => ?_).trans ?_
    · beta_reduce
      rw [← ENNReal.ofReal_mul hc]
      refine (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (M0_nonneg hξ p (σ, y)) (M0_le_Mk hξ p (σ, y)) 2)).trans ?_
      refine (lint_Mk_sq hξ hM hG hR hB0 hB p.1 p.2 hσ (hT0 p.2) (hT p.2)).trans_eq ?_
      congr 1; ring
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine mul_le_mul_right ((lintegral_prod_le _).trans ?_) _
      simp
  · have h1 : Measurable fun z : Space d × (Space d × Fld d) => (z.2, (σ, z.1)) := measurable_snd.prodMk (measurable_const.prodMk measurable_fst)
    exact (((measurable_M0 (S := S) (η := η) (a := a) (k := k) hξ hM hG).comp h1).pow_const 2).ennreal_ofReal.aemeasurable

open Classical in
variable (S ξ η a M G k) in
/-- the bound for `θ` at one scale -/
def Th (β C r : ℝ) (f : Fld d) : ℝ := if Good S ξ η a M β C r f then β + (C + 1) * dl S ξ η a M G k f else 1

theorem Th_nonneg (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) {β C : ℝ} (hβ : 0 ≤ β) (hC : 0 ≤ C) (r : ℝ) (f : Fld d) : 0 ≤ Th S ξ η a M G k β C r f := by
  have := dl_nonneg (S := S) (η := η) (a := a) (k := k) hξ hM hG f
  unfold Th; split_ifs <;> positivity

theorem theta_Th (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) {β C r r' : ℝ} (hr : r' ≤ r) (hβ : 0 ≤ β) (hC : 0 ≤ C) (f : Fld d) {l : ℕ}
    (hl : f ∈ sel S ξ η a M G k l) (x : Space d) : S.theta ξ η a M (co f) (G l) (cbox x r') ≤ ENNReal.ofReal (Th S ξ η a M G k β C r f) := by
  unfold Th; split_ifs with h
  · refine le_trans (ENNReal.div_le_div_right (lintegral_mono_set (inter_subset_inter_right _ fun z hz i => (hz i).trans hr)) _) (theta_sel hξ hM hG hβ hC h hl x)
  · rw [ENNReal.ofReal_one]; exact Occ.theta_le_one S ξ η a M _ _ _

theorem lint_Th (hξ : 0 < ξ) (hM : M.Valid) (hG : ∀ l, G l ∈ segGraphs d) [IsProbabilityMeasure P] {β C : ℝ} (hβ : 0 ≤ β) (hC : 0 ≤ C) (r : ℝ) :
    ∫⁻ f, ENNReal.ofReal (Th S ξ η a M G k β C r f) ∂(P.map (lev S)) ≤
      ENNReal.ofReal β + ENNReal.ofReal (C + 1) * ∫⁻ ω, ENNReal.ofReal (dl S ξ η a M G k (lev S ω)) ∂P + P {ω | ¬ Good S ξ η a M β C r (lev S ω)} := by
  have hm : Measurable fun ω => ENNReal.ofReal (dl S ξ η a M G k (lev S ω)) := ((measurable_dl (S := S) (η := η) (a := a) (k := k) hξ hM hG).comp (measurable_lev S)).ennreal_ofReal
  have hC1 : 0 ≤ C + 1 := by linarith
  refine (lintegral_map_le (μ := P) (fun f => ENNReal.ofReal (Th S ξ η a M G k β C r f)) (measurable_lev S).aemeasurable).trans ?_
  refine (lintegral_mono (g := fun ω => (ENNReal.ofReal β + ENNReal.ofReal (C + 1) * ENNReal.ofReal (dl S ξ η a M G k (lev S ω))) +
    {ω | ¬ Good S ξ η a M β C r (lev S ω)}.indicator (fun _ => 1) ω) fun ω => ?_).trans ?_
  · by_cases h : Good S ξ η a M β C r (lev S ω)
    · have h2 := dl_nonneg (S := S) (η := η) (a := a) (k := k) hξ hM hG (lev S ω)
      refine le_add_right ?_
      rw [Th, ite_eq_left h, ENNReal.ofReal_add hβ (by positivity), ENNReal.ofReal_mul hC1]
    · refine le_add_left ?_
      rw [Th, ite_eq_right h, indicator_of_mem h, ENNReal.ofReal_one]
  · have h1 : Measurable fun ω => ENNReal.ofReal β + ENNReal.ofReal (C + 1) * ENNReal.ofReal (dl S ξ η a M G k (lev S ω)) := measurable_const.add (hm.const_mul _)
    rw [lintegral_add_left h1, lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const, measure_univ, mul_one]
    exact add_le_add le_rfl ((lintegral_indicator_const_le _ _).trans_eq (one_mul _))

end NonposCharge.Proofs.Mean
