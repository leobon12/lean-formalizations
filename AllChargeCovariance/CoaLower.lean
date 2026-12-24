import AllChargeCovariance.CoaZoom
import AllChargeCovariance.CerNoise
import AllChargeCovariance.PulDet

/-!
# (C2) for the pulled-back metric at one label

`window_mono`: enlarging the window gives a smaller metric, and off the window the metric is `∞`. `label_det`: at one outcome, the lower bound `u_ℓ ≤ M̂^{z,j}` follows from the oscillation bound and the escape bounds at the vertices
(translate the centre to `0` and use `Sys14.lower_det`). `labelTail`: `LabelTail` for every strong metric.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc
open scoped NNReal ENNReal Distributions

namespace AllChargeCovariance.Coa

variable {d : ℕ}

/-- The exponent `log 2/(400(1+ξ))·l` oscillation bound at the label `(z, j)` and level `l`. -/
def OscAt (ξ : ℝ) (f : ℕ → C(Space d, ℝ)) (z : Space d) (j l : ℕ) : Prop :=
  ∀ x ∈ cbox (0 : Space d) 17, ∀ y ∈ cbox (0 : Space d) 17, y ∈ cbox x ((2 : ℝ) ^ (-(l : ℝ))) →
    |labelEta (fun i => (f i : Space d → ℝ)) z j l x - labelEta (fun i => (f i : Space d → ℝ)) z j l y| ≤ Real.log 2 / (400 * (1 + ξ)) * l

/-- The escape bounds at the vertices of level `j + l` near `z`. -/
def EscNear (ξ χ : ℝ) (f : ℕ → C(Space d, ℝ)) (D : ExtMetric (Space d)) (z : Space d) (j l : ℕ) : Prop :=
  ∀ n ∈ boxF (0 : Zd d) (17 * 2 ^ l), ENNReal.ofReal (Real.exp (-(Real.log 2 / 100 * l))) ≤
    Sys14.esc (zoomMet ξ (twoPow (χ * ((j + l : ℕ) : ℝ))) (f (j + l)) (z + latPt ((2 : ℝ) ^ (-((j + l : ℕ) : ℝ))) n) (j + l) D)

/-- The lower bound at one outcome, at any centre. -/
theorem label_det {ξ q χ : ℝ} (hξ : 0 < ξ) (hχ : χ = 1 - ξ * q) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (f : ℕ → C(Space d, ℝ)) (z : Space d) {j l : ℕ}
    (hreg : OscAt ξ f z j l) (hesc : EscNear ξ χ f D z j l) {x y : Space d} (hx : x ∈ cbox (0 : Space d) 16) (hy : y ∉ obox x ((2 : ℝ) ^ (2 - (l : ℝ)))) :
    ENNReal.ofReal (uFun ξ q (labelEta (fun i => (f i : Space d → ℝ)) z j) l x) ≤
      labelMet ξ (fun i => twoPow (χ * i)) (fun i => (f i : Space d → ℝ)) D z j (x, y) := by
  set D₀ := affMet 1 1 z D with hD₀
  have hD₀r : IsLocallyRegular D₀ := affMet_isLocallyRegular hD 1 1 z
  let f₀ : ℕ → C(Space d, ℝ) := fun i => (f i).comp ⟨fun x => z + x, by fun_prop⟩
  have hf₀ : ∀ i x, f₀ i x = f i (z + x) := fun _ _ => rfl
  have eη : labelEta (fun i => (f₀ i : Space d → ℝ)) 0 j = labelEta (fun i => (f i : Space d → ℝ)) z j := by
    funext i u; simp only [labelEta, hf₀, zero_add, add_zero]
  have eD : ∀ u v, D₀ (u, v) = D (z + u, z + v) := fun u v => by
    change ENNReal.ofReal ((1 : PosReal) : ℝ) * D (z + ((1 : PosReal) : ℝ) • u, z + ((1 : PosReal) : ℝ) • v) = _
    have h1 : ((1 : PosReal) : ℝ) = 1 := rfl
    rw [h1, one_smul, one_smul, ENNReal.ofReal_one, one_mul]
  have key := Sys14.lower_det (q := q) hξ hχ hD₀r f₀ (b := j) (l := l) (by rw [eη]; exact hreg) (fun n hn => ?_) hx hy
  · rw [eη] at key
    refine key.trans_eq ?_
    rw [labelMet_apply, labelMet_apply, eD]
    simp only [zero_add, hf₀, add_zero]
  · refine (hesc n hn).trans_eq ?_
    congr 1
    refine ExtMetric.ext fun ⟨u, v⟩ => ?_
    have hw : Continuous fun x => Real.exp (-ξ * f (j + l) x) := by fun_prop
    have h1 := Sys.weyl_affMet hD 1 1 z hw fun x => Real.exp_pos _
    have h2 : (fun x => Real.exp (-ξ * f (j + l) x)) ∘ affE 1 z = fun x => Real.exp (-ξ * f₀ (j + l) x) := by
      funext x
      change Real.exp (-ξ * f (j + l) (z + ((1 : PosReal) : ℝ) • x)) = _
      rw [show ((1 : PosReal) : ℝ) = 1 from rfl, one_smul]; rfl
    rw [h2] at h1
    change ENNReal.ofReal _ * weylMet D _ _ = ENNReal.ofReal _ * weylMet (affMet 1 1 z D) _ _
    rw [h1]
    change _ = _ * (ENNReal.ofReal ((1 : PosReal) : ℝ) * weylMet D _ (z + ((1 : PosReal) : ℝ) • _, z + ((1 : PosReal) : ℝ) • _))
    rw [show ((1 : PosReal) : ℝ) = 1 from rfl, one_smul, one_smul, ENNReal.ofReal_one, one_mul, add_assoc, add_assoc]

/-- `(C2)` at one outcome: the escape bounds are needed for a metric `D ≤ M` only. -/
theorem labelLower_of [NeZero d] {ξ q χ : ℝ} (hξ : 0 < ξ) (hχ : χ = 1 - ξ * q) {D M : ExtMetric (Space d)} (hD : IsLocallyRegular D) (hDM : ∀ p, D p ≤ M p) (f : ℕ → C(Space d, ℝ)) (z : Space d) {j L : ℕ} (hL : 1 ≤ L)
    (hreg : ∀ l, L ≤ l → OscAt ξ f z j l) (hesc : ∀ l, L ≤ l → EscNear ξ χ f D z j l) :
    Ske.LabelLower ξ q (fun i => twoPow (χ * i)) (fun i => (f i : Space d → ℝ)) M L z j := by
  intro l hl x hx y _ hxy
  have h1 := label_det (q := q) hξ hχ hD f z (hreg l hl) (hesc l hl) hx.1 hxy
  have h2 : labelMet ξ (fun i => twoPow (χ * i)) (fun i => (f i : Space d → ℝ)) D z j (x, y) ≤ labelMet ξ (fun i => twoPow (χ * i)) (fun i => (f i : Space d → ℝ)) M z j (x, y) := by
    rw [labelMet_apply, labelMet_apply]; exact mul_le_mul' le_rfl (hDM _)
  refine (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left ?_ (inv_le_one_of_one_le₀ (by exact_mod_cast hL)))).trans ((h1.trans h2).trans (Plane.le_intDist_self _ _ _ _))
  exact mul_nonneg (two_pow_pos _).le (Real.exp_pos _).le

/-- `(C2)` is trivial if the metric is `∞` off the window and the label does not meet the window. -/
theorem labelLower_off {ξ q : ℝ} {κ : ℕ → PosReal} {f : ℕ → Space d → ℝ} {M : ExtMetric (Space d)} (hM : ∀ x y, x ≠ y → ¬(x ∈ cbox (0 : Space d) 1 ∧ y ∈ cbox (0 : Space d) 1) → M (x, y) = ∞) {z : Space d} {j L : ℕ}
    (hz : ∀ x ∈ cbox (0 : Space d) 16, z + (2 : ℝ) ^ (-(j : ℝ)) • x ∉ cbox (0 : Space d) 1) : Ske.LabelLower ξ q κ f M L z j := by
  intro l _ x hx y _ hxy
  refine le_trans ?_ (Plane.le_intDist_self _ _ _ _)
  have hne : z + (2 : ℝ) ^ (-(j : ℝ)) • x ≠ z + (2 : ℝ) ^ (-(j : ℝ)) • y := fun h => hxy (by
    have h1 : x = y := smul_right_injective _ (two_pow_pos (-(j : ℝ))).ne' (add_left_cancel h)
    subst h1
    intro i; rw [sub_self, abs_zero]; exact two_pow_pos _)
  rw [labelMet_apply, hM _ _ hne fun h => hz x hx.1 h.1, ENNReal.mul_top (by
    refine (ENNReal.ofReal_pos.2 (inv_pos.2 (mul_pos (mul_pos (two_pow_pos _) (κ j).2) (Real.exp_pos _)))).ne')]
  exact le_top

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {X : Distribution d → LSCMetric (Space d)}

/-- The metric of the window `C_3`: regular, below `M`; and `M = ∞` off `C_1`. -/
theorem window_mono (hd : 3 ≤ d) (T : Pul.PullTheory ξ (charge K ξ) X) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {p : Space d} (hp : p ≠ 0) (hpR : 4096 * (d : ℝ) ≤ ‖p‖)
    {M : Ω → ExtMetric (Space d)} (hM : Ske.IsChartMet X (charge K ξ) hp P S.Hfine M) :
    ∃ M' : Ω → ExtMetric (Space d), Pul.IsPullMet X (charge K ξ) (Cha.chart hp) (cbox 0 3) P S.Hfine M' ∧ (∀ ω, IsLocallyRegular (M' ω)) ∧
      ∀ᵐ ω ∂P, (∀ e, M' ω e ≤ M ω e) ∧ ∀ x y, x ≠ y → ¬(x ∈ cbox (0 : Space d) 1 ∧ y ∈ cbox (0 : Space d) 1) → M ω (x, y) = ∞ := by
  have := S.isProbabilityMeasure
  have hU := Cha.isPreconnected_away (by omega : 2 ≤ d) p
  have hW3 : cbox (0 : Space d) 3 ⊆ Cha.away p := fun x hx => cbox8_subset_away (by omega) hpR fun i => (hx i).trans (by norm_num)
  have h13 : cbox (0 : Space d) 1 ⊆ cbox (0 : Space d) 3 := fun x hx i => (hx i).trans (by norm_num)
  have hηA : IsAdmissible (E := Space d) S.Hfine P := (ST.isAdmissible_iff_LGF _ _).2 (isLGFPlusCont_Hfine hd S)
  obtain ⟨Φ, -, hΦr, hΦ⟩ := T.functional (Cha.chart hp) hU (isCompact_cbox _ _) hW3 (ι := Unit) (fun _ => P) (fun _ => S.Hfine) fun _ => hηA
  refine ⟨_, hΦ (), fun ω => hΦr _, ?_⟩
  obtain ⟨N, hWN, hNU, Q, f, -, hdesc, -, -, hrep⟩ := T.exists_rep (Cha.chart hp) hU (isCompact_cbox _ _) hW3 P _ hηA
  refine hdesc.2 _ ?_
  filter_upwards [hΦ () N hWN hNU Q _ _ hrep, hM N (h13.trans hWN) hNU Q _ _ hrep] with ω e1 e2
  have hinj : InjOn (Cha.chart hp).toFun (cbox (0 : Space d) 3) := fun x hx y hy e => by
    rw [← (Cha.chart hp).left_inv x (hW3 hx), ← (Cha.chart hp).left_inv y (hW3 hy), e]
  rw [e2]
  exact ⟨fun e => (congrArg (fun D : ExtMetric (Space d) => D e) e1).le.trans (Pul.pull_anti hinj _ h13 e), fun x y hne h => Pul.pull_of_ne _ hne h⟩

/-- **(C2) for the pulled-back metric at one label.** -/
theorem labelTail_of (hd : 3 ≤ d) (hξ : 0 < ξ) (T : Pul.PullTheory ξ (charge K ξ) X) (U : UnitTail K ξ X (4096 * d)) : LabelTail K ξ X (4096 * d) := by
  intro K' hK'
  obtain ⟨Cs, -, hFR⟩ := Cer.fieldReg_tail hd K hξ
  obtain ⟨C₁, hC₁, h1⟩ := hFR (K' + 1) (by linarith)
  have hL2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set a : ℝ := 100 * (d + K' + 1) with ha
  have ha0 : 0 ≤ a := by positivity
  obtain ⟨C₂, hC₂, h2⟩ := zoom_tail hd T U ha0
  refine ⟨C₁ + 35 ^ d * C₂ * 2, by positivity, fun {Ω _ P} S {p} hp hpR M hM z j L hj hL => ?_⟩
  have := S.isProbabilityMeasure
  obtain ⟨M', hM', hreg, hae⟩ := window_mono hd T S hp hpR hM
  have hr0 := two_pow_pos (-(j : ℝ))
  have hr8 : (2 : ℝ) ^ (-(j : ℝ)) ≤ 1 / 256 := by
    calc (2 : ℝ) ^ (-(j : ℝ)) ≤ (2 : ℝ) ^ (-(8 : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (by exact_mod_cast hj))
      _ = 1 / 256 := by norm_num [Real.rpow_neg]
  have hpow : (2 : ℝ) ^ (-((K' + 1) * L)) ≤ (2 : ℝ) ^ (-(K' * L)) := Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)])
  by_cases hz : ∀ x ∈ cbox (0 : Space d) 16, z + (2 : ℝ) ^ (-(j : ℝ)) • x ∉ cbox (0 : Space d) 1
  · refine (measure_mono_null_ae ?_ (measure_empty (μ := P))).le.trans zero_le
    filter_upwards [hae] with ω h h'
    exact h' (labelLower_off h.2 hz)
  push Not at hz
  obtain ⟨x₀, hx₀, hx₀'⟩ := hz
  let f : Ω → ℕ → C(Space d, ℝ) := fun ω i => S.sharp (i : ℝ≥0) ω
  have hf : ∀ ω, (fun i => (f ω i : Space d → ℝ)) = S.levels ω := fun ω => by
    funext i x
    change S.H 0 ((i : ℝ≥0) : ℝ) x ω = S.H 0 (i : ℝ) x ω
    rw [NNReal.coe_natCast]
  -- vertices
  have hvert : ∀ l : ℕ, ∀ n ∈ boxF (0 : Zd d) (17 * 2 ^ l), z + latPt ((2 : ℝ) ^ (-((j + l : ℕ) : ℝ))) n ∈ cbox (0 : Space d) 2 := by
    intro l n hn i
    have h3 : |((n i : ℤ) : ℝ)| ≤ 17 * 2 ^ l := by
      have h4 := mem_boxF.1 hn i
      simp only [Pi.zero_apply, sub_zero] at h4
      exact_mod_cast h4
    have h5 := hx₀ i; have h6 := hx₀' i
    rw [PiLp.zero_apply, sub_zero] at h5 h6 ⊢
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h6
    rw [PiLp.add_apply, HigherDimLFPP.DGZ.latPt_apply]
    have e : (2 : ℝ) ^ (-((j + l : ℕ) : ℝ)) * 2 ^ l = (2 : ℝ) ^ (-(j : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]; congr 1; push_cast; ring
    have h7 : |(2 : ℝ) ^ (-((j + l : ℕ) : ℝ)) * (n i : ℝ)| ≤ 17 / 256 := by
      rw [abs_mul, abs_of_pos (two_pow_pos _)]
      calc _ ≤ (2 : ℝ) ^ (-((j + l : ℕ) : ℝ)) * (17 * 2 ^ l) := mul_le_mul_of_nonneg_left h3 (two_pow_pos _).le
        _ = 17 * (2 : ℝ) ^ (-(j : ℝ)) := by rw [← e]; ring
        _ ≤ _ := by linarith
    have h8 : |(2 : ℝ) ^ (-(j : ℝ)) * x₀ i| ≤ 16 / 256 := by
      rw [abs_mul, abs_of_pos hr0]
      calc _ ≤ 1 / 256 * 16 := mul_le_mul hr8 h5 (abs_nonneg _) (by norm_num)
        _ = _ := by norm_num
    rw [abs_le] at h6 h7 h8 ⊢
    constructor <;> linarith [h6.1, h6.2, h7.1, h7.2, h8.1, h8.2]
  -- one level
  have hlev : ∀ l : ℕ, L ≤ l → P {ω | ¬ EscNear ξ (chi K ξ) (f ω) (M' ω) z j l} ≤ ENNReal.ofReal (35 ^ d * C₂ * (2 : ℝ) ^ (-(K' * L))) * ENNReal.ofReal ((1 / 2) ^ l) := by
    intro l hl
    have hv : 0 ≤ Real.log 2 / 100 * l := by positivity
    have e : {ω | ¬ EscNear ξ (chi K ξ) (f ω) (M' ω) z j l} ⊆ ⋃ n ∈ boxF (0 : Zd d) (17 * 2 ^ l),
        {ω | Sys14.esc (zoomMet ξ (Cer.kapX K ξ (j + l)) (S.levels ω (j + l)) (z + latPt ((2 : ℝ) ^ (-((j + l : ℕ) : ℝ))) n) (j + l) (M' ω)) < ENNReal.ofReal (Real.exp (-(Real.log 2 / 100 * l)))} := by
      intro ω hω
      by_contra hno
      refine hω fun n hn => not_lt.1 fun hlt => hno (mem_iUnion₂.2 ⟨n, hn, ?_⟩)
      change Sys14.esc (zoomMet ξ (Cer.kapX K ξ (j + l)) (S.levels ω (j + l)) _ (j + l) (M' ω)) < _
      rw [← hf ω]; exact hlt
    refine (measure_mono e).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun n hn => h2 S hp hpR M' hM' _ (hvert l n hn) (j + l) (by omega) _ hv).trans ?_))
    rw [card_boxF, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard : (((2 * (17 * 2 ^ l) + 1) ^ d : ℕ) : ℝ) ≤ 35 ^ d * (2 : ℝ) ^ ((d : ℝ) * l) := by
      have h4 : (2 * (17 * 2 ^ l) + 1) ^ d ≤ (35 * 2 ^ l) ^ d := Nat.pow_le_pow_left (by have := Nat.one_le_two_pow (n := l); omega) d
      have h5 : ((2 : ℝ) ^ l) ^ d = (2 : ℝ) ^ ((d : ℝ) * l) := by
        rw [← pow_mul, ← Real.rpow_natCast]; congr 1; push_cast; ring
      rw [← h5, ← mul_pow]
      exact_mod_cast h4
    have hexp : Real.exp (-(a * (Real.log 2 / 100 * l))) = (2 : ℝ) ^ (-((d + K' + 1) * (l : ℝ))) := by
      rw [Real.rpow_def_of_pos two_pos, ha]; congr 1; ring
    have hhalf : ((1 : ℝ) / 2) ^ l = (2 : ℝ) ^ (-(l : ℝ)) := by
      rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, one_div, inv_pow]
    have hll : (L : ℝ) ≤ l := by exact_mod_cast hl
    rw [hexp, hhalf]
    calc _ ≤ (35 ^ d * (2 : ℝ) ^ ((d : ℝ) * l)) * (C₂ * (2 : ℝ) ^ (-((d + K' + 1) * (l : ℝ)))) := mul_le_mul_of_nonneg_right hcard (mul_pos hC₂ (two_pow_pos _)).le
      _ = 35 ^ d * C₂ * (2 : ℝ) ^ (-(K' * l)) * (2 : ℝ) ^ (-(l : ℝ)) := by
        have : (2 : ℝ) ^ ((d : ℝ) * l) * (2 : ℝ) ^ (-((d + K' + 1) * (l : ℝ))) = (2 : ℝ) ^ (-(K' * l)) * (2 : ℝ) ^ (-(l : ℝ)) := by
          rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
        linear_combination (35 ^ d * C₂) * this
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (by positivity)) (two_pow_pos _).le
        nlinarith
  have hall : P {ω | ¬ ∀ l, L ≤ l → EscNear ξ (chi K ξ) (f ω) (M' ω) z j l} ≤ ENNReal.ofReal (35 ^ d * C₂ * 2 * (2 : ℝ) ^ (-(K' * L))) := by
    have e : {ω | ¬ ∀ l, L ≤ l → EscNear ξ (chi K ξ) (f ω) (M' ω) z j l} ⊆ ⋃ l : ℕ, {ω | L ≤ l ∧ ¬ EscNear ξ (chi K ξ) (f ω) (M' ω) z j l} := by
      intro ω hω
      simp only [mem_ofPred_eq, not_forall] at hω
      obtain ⟨l, hl, h⟩ := hω
      exact mem_iUnion.2 ⟨l, hl, h⟩
    refine (measure_mono e).trans ((measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum (g := fun l : ℕ => ENNReal.ofReal (35 ^ d * C₂ * (2 : ℝ) ^ (-(K' * L))) * ENNReal.ofReal ((1 / 2) ^ l)) fun l => ?_).trans ?_))
    · by_cases hl : L ≤ l
      · exact (measure_mono fun ω h => h.2).trans (hlev l hl)
      · refine (measure_mono (t := ∅) fun ω h => hl h.1).trans ?_
        rw [measure_empty]; exact zero_le
    · rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) summable_geometric_two, tsum_geometric_two, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  have h3 := (measure_union_le (μ := P) _ _).trans (add_le_add (h1 S z j L hL) hall)
  rw [← ENNReal.ofReal_add (mul_nonneg hC₁.le (two_pow_pos _).le) (by positivity)] at h3
  refine (measure_mono_ae ?_).trans (h3.trans (ENNReal.ofReal_le_ofReal ?_))
  · filter_upwards [hae] with ω h hw
    by_contra hno
    rw [mem_union, not_or] at hno
    have g1 := not_not.1 hno.1
    have g2 := not_not.1 hno.2
    refine hw ?_
    rw [← hf ω]
    refine labelLower_of (χ := chi K ξ) hξ rfl (hreg ω) h.1 (f ω) z hL (fun l hl => ?_) g2
    have h4 := (g1 l hl).2.1
    rw [← hf ω] at h4
    exact h4
  · have h5 := mul_le_mul_of_nonneg_left hpow hC₁.le
    linarith

theorem labelTail (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongMetric ξ (setCharge K ξ) X) (T : Pul.PullTheory ξ (charge K ξ) X) (E0 : Cer.InverseTail K X) : LabelTail K ξ X (4096 * d) :=
  labelTail_of hd hξ T (unitTail hd hξ hX T E0)

end AllChargeCovariance.Coa
