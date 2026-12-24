import ThickPoints.OpCount
import ThickPoints.DfMain
import ThickPoints.SkelRT5

/-!
# Steps D13a and D14: the upper bound in (1.3), and (1.3)

`dimH_limsup_le`: for one outcome with the two facts of `OpCount.lean`, `dimH {limsup H_n/t_n ≥ α} ≤ d - α²/2`. So D13a holds with the upper slope as well (`ae_dimH_upper_le`), for every kernel with a linear modulus.
`main_D13a : StD13a`. `main_D14 : StD10 → StD12 → StD14`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric
open HigherDimLFPP.Osc
open scoped ENNReal

namespace ThickPoints.Op

variable {d : ℕ}

/-- **`limsup_{n → ∞} H_n(x) / t_n`**, in `[-∞,∞]`. -/
def upperBandSlope (H : ℕ → Space d → ℝ) (x : Space d) : EReal := limsup (fun n : ℕ => ((H n x / bandTime n : ℝ) : EReal)) atTop

theorem bandSlope_le_upper (H : ℕ → Space d → ℝ) (x : Space d) : bandSlope H x ≤ upperBandSlope H x := liminf_le_limsup

/-- One outcome: the covering argument. -/
theorem dimH_limsup_le {Ω : Type*} (H : ℕ → Space d → Ω → ℝ) (ω : Ω)
    (h1 : ∀ (R : ℕ) (η : ℚ), 0 < η → ∀ᶠ n : ℕ in atTop, ∀ x ∈ box (0 : Space d) R, |H n x ω - H n (toNet R n x) ω| ≤ η * n)
    (h2 : ∀ (R : ℕ) (b s : ℚ), 0 < b → (d : ℝ) - (b : ℝ) ^ 2 / 2 < s → Summable fun n => ((high H R b ω n).card : ℝ) * ((1 / 2 : ℝ) ^ n) ^ (s : ℝ))
    {α : ℝ} (hα : 0 < α) (hα2 : α ^ 2 ≤ 2 * d) :
    dimH {x : Space d | (α : EReal) ≤ upperBandSlope (fun n z => H n z ω) x} ≤ ENNReal.ofReal (d - α ^ 2 / 2) := by
  set A := {x : Space d | (α : EReal) ≤ upperBandSlope (fun n z => H n z ω) x}
  have hcov : A ⊆ ⋃ R : ℕ, A ∩ box (0 : Space d) R := fun x hx => by
    obtain ⟨R, hR⟩ := exists_nat_ge ‖x‖
    refine mem_iUnion.2 ⟨R, hx, fun i => ?_⟩
    rw [PiLp.zero_apply, sub_zero, ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le x i).trans hR
  refine (dimH_mono hcov).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun R => ?_
  -- it is enough to have the bound `s` for every rational `s > d - α²/2`
  have key : ∀ s : ℚ, (d : ℝ) - α ^ 2 / 2 < s → dimH (A ∩ box (0 : Space d) R) ≤ ENNReal.ofReal s := by
    intro s hs
    have hs0 : (0 : ℝ) ≤ s := by linarith
    -- `b < b' < α` with `d - b²/2 < s`
    have hcont : ContinuousAt (fun b : ℝ => (d : ℝ) - b ^ 2 / 2) α := by fun_prop
    obtain ⟨l, hl, hl'⟩ := exists_Ioc_subset_of_mem_nhds (hcont.eventually_lt_const hs) ⟨0, hα⟩
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (max_lt hl hα)
    obtain ⟨b', hb3, hb4⟩ := exists_between hb2
    have hb0 : (0 : ℝ) < b := (le_max_right _ _).trans_lt hb1
    have hbs : (d : ℝ) - (b : ℝ) ^ 2 / 2 < s := hl' ⟨(le_max_left _ _).trans_lt hb1, hb2.le⟩
    have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
    obtain ⟨η, hη0, hη⟩ := exists_rat_btwn (mul_pos (sub_pos.2 hb3) hlog)
    refine Df.dimH_le_of_frequently_cover hs0 (Real.sqrt_nonneg (d : ℝ)) (high H R b ω) (h2 R b s (by exact_mod_cast hb0) hbs) fun x hx => ?_
    have hfr : ∃ᶠ n : ℕ in atTop, (b' : EReal) < ((H n x ω / bandTime n : ℝ) : EReal) := frequently_lt_of_lt_limsup (by isBoundedDefault) ((EReal.coe_lt_coe_iff.2 hb4).trans_le hx.1)
    refine (hfr.and_eventually ((h1 R η (by exact_mod_cast hη0)).and (eventually_gt_atTop 0))).mono fun n ⟨h3, h4, hn⟩ => ⟨toNet R n x, ?_, dist_toNet hx.2⟩
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have ht : 0 < bandTime n := mul_pos hn' hlog
    have h5 : b' * bandTime n < H n x ω := (lt_div_iff₀ ht).1 (EReal.coe_lt_coe_iff.1 h3)
    have h6 := (abs_le.1 (h4 x hx.2)).2
    have h7 : (η : ℝ) * n ≤ (b' - b) * bandTime n := by
      rw [bandTime]
      calc (η : ℝ) * n ≤ (b' - b) * Real.log 2 * n := mul_le_mul_of_nonneg_right hη.le hn'.le
        _ = _ := by ring
    refine Finset.mem_filter.2 ⟨toNet_mem hx.2, ?_⟩
    linarith [sub_mul b' (b : ℝ) (bandTime n)]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (lt_add_of_pos_right ((d : ℝ) - α ^ 2 / 2) (NNReal.coe_pos.2 hε))
  exact (key s hs1).trans ((ENNReal.ofReal_le_ofReal hs2.le).trans (ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])))

/-- **D13a for the upper slope**, for every kernel with a linear modulus, in every universe. -/
theorem ae_dimH_upper_le (hd : 1 ≤ d) {K : Space d → ℝ} (hK : IsBandKernel K) {C : ℝ} (hC0 : 0 < C) (hC : LinearModulus K C) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} {H : ℕ → Space d → Ω → ℝ} (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K H) :
    ∀ᵐ ω ∂P, ∀ α : ℝ, 0 < α → α ^ 2 ≤ 2 * d → dimH {x : Space d | (α : EReal) ≤ upperBandSlope (fun n z => H n z ω) x} ≤ ENNReal.ofReal (d - α ^ 2 / 2) := by
  have h1 : ∀ᵐ ω ∂P, ∀ (R : ℕ) (η : ℚ), 0 < η → ∀ᶠ n : ℕ in atTop, ∀ x ∈ box (0 : Space d) R, |H n x ω - H n (toNet R n x) ω| ≤ η * n :=
    ae_all_iff.2 fun R => ae_all_iff.2 fun η => eventually_imp_distrib_left.2 fun hη => ae_osc hd hK hC0 hC hW hH R (by exact_mod_cast hη)
  have h2 : ∀ᵐ ω ∂P, ∀ (R : ℕ) (b s : ℚ), 0 < b → (d : ℝ) - (b : ℝ) ^ 2 / 2 < s → Summable fun n => ((high H R b ω n).card : ℝ) * ((1 / 2 : ℝ) ^ n) ^ (s : ℝ) :=
    ae_all_iff.2 fun R => ae_all_iff.2 fun b => ae_all_iff.2 fun s => eventually_imp_distrib_left.2 fun hb => eventually_imp_distrib_left.2 fun hs =>
      ae_summable hK hW hH R (by exact_mod_cast hb.le) hs
  filter_upwards [h1, h2] with ω h3 h4 α hα hα2
  exact dimH_limsup_le H ω h3 h4 hα hα2

/-- **D13a.** -/
theorem main_D13a : RT5.StD13a := by
  intro d hd Ω _ P W H hW hH
  filter_upwards [ae_dimH_upper_le hd ST.isBandKernel_ballKernel (by positivity) ballKernel_linear hW hH] with ω hω α hα hα2
  exact (dimH_mono fun x (hx : (α : EReal) ≤ _) => hx.trans (bandSlope_le_upper _ x)).trans (hω α hα hα2)

/-- The upper bound in (1.3) for the field, from D10 alone. -/
theorem ae_dimH_thick_le (h10 : RT5.StD10) (hd : 2 ≤ d) (ρ : SmoothDensity d) :
    ∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw d, ∀ α : ℝ, 0 < α → α ^ 2 ≤ 2 * d → dimH (thick ρ g α) ≤ ENNReal.ofReal (d - α ^ 2 / 2) :=
  h10 hd (fun l => ∀ α : ℝ, 0 < α → α ^ 2 ≤ 2 * d → dimH {x : Space d | (α : EReal) ≤ l x} ≤ ENNReal.ofReal (d - α ^ 2 / 2))
    (fun P W H hW hH => main_D13a (by omega) P W H hW hH) ρ

/-- **D14**, from D10 and D12. -/
theorem main_D14 (h10 : RT5.StD10) (h12 : RT5.StD12) : RT5.StD14 := by
  intro d hd ρ
  filter_upwards [ae_dimH_thick_le h10 hd ρ, h12 hd ρ] with g h1 h2 α hα hα2 U hU hne
  refine le_antisymm ((dimH_mono inter_subset_left).trans (h1 α hα ?_)) (h2 α hα.le hα2 U hU hne)
  exact ((Real.lt_sqrt hα.le).1 hα2).le

end ThickPoints.Op
