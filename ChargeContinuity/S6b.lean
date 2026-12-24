import ChargeContinuity.SkelS
import ChargeContinuity.B9
import ChargeContinuity.B10

/-!
# Good bands for all `s ∈ S` at once, (8.3) at infinitely many scales

`main (hd : 2 ≤ d) (hS6a : StS6a d) : StS6b d`. `StB7`(b), `StB9`, `StB10` are imported.

1. `place`: `StS6a` at the `β` of `StB7`(b) and `StB9` with `T = T' = S`, `ζ = 1`: one constant `C`, and at every place `(z,r)` an event `E` of the window `r/200 < |x-z| < 12r` with `P(E) ≤ p'`, off which `JoinBand (D_s^h) z r C` holds for all `s ∈ S`. The null set of `StB9` is put into `E`, so no countable union over places is needed.
2. `small_scales`: `StB10`(ii) on the window `[n,2n]`, `κ = 1/2`, `C₁ = 1`: for `|x| ≤ R₀` some `j ∈ [n,2n]` is good, off probability `C'e^{-n}`. "Some `j ≥ n₁` is good for every `|x| ≤ R₀`" fails with probability `≤ C'e^{-n}` for every `n ≥ n₁`, so with probability `0`.
3. Large scales: `Sep.frequently_good` with centres `0`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open HigherDimLQGMetric (ann)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.S6b
variable {d : ℕ}

theorem isOpen_win : IsOpen (ann (0 : Space d) (1 / 200) 12) :=
  (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).inter (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)

theorem pin_win (hd : 0 < d) : tsupport (pinA d).toFun ⊆ ann 0 (1 / 200) 12 := (tsupport_pinA hd).trans fun x hx => by
  have h1 : 31 / 10 < ‖x - 0‖ ∧ ‖x - 0‖ < 33 / 10 := hx
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

theorem buf_win : oband .round (0 : Space d) 1 (11 / 2) (15 / 2) ⊆ ann 0 (1 / 200) 12 := fun x hx => by
  have h1 : 1 * (11 / 2) < ‖x - 0‖ ∧ ‖x - 0‖ < 1 * (15 / 2) := hx
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-- the window at `(z,r)` -/
theorem mv_win (z : Space d) {r : ℝ} (hr : 0 < r) : mv z r (ann 0 (1 / 200) 12) ⊆ ann z (1 / 200 * r) (12 * r) := by
  rintro _ ⟨x, hx, rfl⟩
  have h1 : 1 / 200 < ‖x - 0‖ ∧ ‖x - 0‖ < 12 := hx
  rw [sub_zero] at h1
  change 1 / 200 * r < ‖z + r • x - z‖ ∧ ‖z + r • x - z‖ < 12 * r
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
  constructor <;> nlinarith [h1.1, h1.2]

theorem JoinBand.mono {E : ExtMetric (Space d)} {z : Space d} {r C C' : ℝ} (h : JoinBand E z r C) (hC : C ≤ C') : JoinBand E z r C' := fun P u v Q u' v' h1 h2 => by
  obtain ⟨x, hx, y, hy, h3⟩ := h P u v Q u' v' h1 h2
  exact ⟨x, hx, y, hy, h3.trans (by gcongr)⟩

variable [NeZero d]

theorem hB7 (K : NoiseKernel d) : StB7 d K :=
  have h5 : StB5 d K := B5.main (B3.main K)
  B7.main h5 (B6.main h5)

/-- **one place**: off an event of the window of probability `≤ p'` the band at `(z,r)` is good for all `s ∈ S`, with one constant `C` -/
theorem place (hd : 2 ≤ d) (hS6a : StS6a d) {K : NoiseKernel d} {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsFam K χ D) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hI : Incr K χ D (Icc a b))
    {S : Set ℝ} (hS : S.Countable) (hSI : S ⊆ Icc a b) {p' : ℝ} (hp' : 0 < p') : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → Distr d) (z : Space d) (r : ℝ), 0 < r → IsFld K P g r →
      ∃ E : Set Ω, Sep.Loc P (restrictionSigma g (ann z (1 / 200 * r) (12 * r))) E ∧ P E ≤ ENNReal.ofReal p' ∧ ∀ ω ∉ E, ∀ s ∈ S, JoinBand (D s (g ω)).toExtMetric z r C := by
  obtain ⟨⟨β, δ, hβ, hβ', hδ, hδβ, -⟩, -⟩ := (hB7 K hd χ D hD).2.2 a b ha hab.le
  obtain ⟨pm, hpm, h⟩ := B9.main K hd
  obtain ⟨θ, R, hdat⟩ := hS6a K χ D hD a b ha hab hI β δ hβ.le hβ' hδ hδβ S hS hSI pm pm hpm hpm
  obtain ⟨cI, hcI, h⟩ := h χ D a b hD ha hab.le
  obtain ⟨B, b₀, hB, hb₀, h⟩ := h .round (11 / 2) 6 7 (15 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (pinA d) _ isOpen_win buf_win (pin_win (by omega)) 1 p' θ one_pos hp' hdat.theta_pos hdat.theta_le
  refine ⟨max 1 (R * (1 + B / b₀)), le_max_left _ _, fun {Ω} _ P _ g z r hr hg => ?_⟩
  obtain ⟨G, ⟨F, hF, hGF⟩, hG, hgood⟩ := h β S S R R hβ.le hβ' hdat hdat P g z r hr hg
  set W : Set Ω := {ω | ω ∈ G → BandGood (fun t => (D t (g ω)).toExtMetric) (fun t => unitS (pinA d) χ t (g ω) z r) S S cI 1 B b₀ R .round z r (11 / 2) 6 7 (15 / 2)} with hW
  have hE : (G ∩ W)ᶜ =ᵐ[P] Gᶜ := by
    filter_upwards [hgood] with ω h1
    refine propext (not_congr ⟨fun h2 => h2.1, fun h2 => ⟨h2, h1⟩⟩)
  refine ⟨(G ∩ W)ᶜ, ⟨Fᶜ, (restrictionSigma_mono g (mv_win z hr) _ hF).compl, hE.trans hGF.compl⟩, (measure_congr hE).trans_le hG, fun ω hω s hs => ?_⟩
  obtain ⟨h1, h2⟩ := not_not.1 hω
  refine JoinBand.mono (C := R * (1 + B / b₀)) (fun Q u v Q' u' v' hQ hQ' => ?_) (le_max_right _ _)
  exact (h2 h1).same hs hs hcI.le (unitS_pos (pinA d) χ s (g ω) z hr) zero_le_one hB.le hb₀ (zero_le_one.trans hdat.one_le_R) hQ hQ'

/-- if not every level of `[n,2n]` fails too often, one level is good -/
theorem exists_level {n : ℕ} {Bad : ℤ → Prop} (h : (Nat.card {j : ℤ // j ∈ Finset.Icc (n : ℤ) (2 * n) ∧ Bad j} : ℝ) ≤ 1 / 2 * (Finset.Icc (n : ℤ) (2 * n)).card) : ∃ j ∈ Finset.Icc (n : ℤ) (2 * n), ¬ Bad j := by
  by_contra! hc
  have e : Nat.card {j : ℤ // j ∈ Finset.Icc (n : ℤ) (2 * n) ∧ Bad j} = (Finset.Icc (n : ℤ) (2 * n)).card := by
    classical rw [B10.natCard_eq, Finset.filter_true_of_mem hc]
  have h0 : (0 : ℝ) < (Finset.Icc (n : ℤ) (2 * n)).card := by
    exact_mod_cast Finset.card_pos.2 ⟨(n : ℤ), Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩
  rw [e] at h; linarith

/-- **`StS6b`**: from `StS6a` -/
theorem main (hd : 2 ≤ d) (hS6a : StS6a d) : StS6b d := by
  intro K χ D hD a b ha hab hI S hS hSI
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨s₀, A₀, hs₀, hA₀, h10⟩ := B10.main K hd (1 / 200) 12 (by norm_num) (by norm_num)
  obtain ⟨κ, A₁, hκ, hA₁, hlarge⟩ := Sep.frequently_good (d := d) (by omega) (a := 1 / 200) (b := 12) (by norm_num) (by norm_num)
  set A := max A₀ A₁ with hA
  have hA1 : 1 < A := hA₀.trans_le (le_max_left _ _)
  have hA0 : 0 < A := one_pos.trans hA1
  set sm := min s₀ (1 / d) with hsm
  have hsm0 : 0 < sm := lt_min hs₀ (by positivity)
  have hsmd : d * sm ≤ 1 := (mul_le_mul_of_nonneg_left (min_le_right _ _) hd0.le).trans_eq (by field_simp)
  obtain ⟨p, hp, h10⟩ := h10 sm A hsm0 (min_le_left _ _) (le_max_left _ _) (1 / 2) 1 (by norm_num) zero_le_one
  obtain ⟨C, hC, hpl⟩ := place hd hS6a hD ha hab hI hS hSI (p' := min p (1 / 2)) (lt_min hp (by norm_num))
  refine ⟨C, hC, fun {Ω} _ P N => ?_⟩
  have := N.isProbabilityMeasure
  have hw : AllChargeCovariance.IsWholeSpaceField N.h P := (A2.isSpherePinnedField_h hd N).field
  choose! E hE hEp hgood using fun (z : Space d) (r : ℝ) (hr : 0 < r) => hpl P N.h z r hr (Or.inl hw)
  have hpow : ∀ j : ℤ, 0 < A ^ (-j) := fun j => zpow_pos hA0 _
  -- small scales
  have hsmall : ∀ R₀ n₁ : ℕ, ∀ᵐ ω ∂P, ∀ x : Space d, ‖x‖ ≤ R₀ → ∃ j n₂ : ℤ, (n₁ : ℤ) ≤ j ∧ j ≤ n₂ ∧ ω ∉ E (Sep.site sm A n₂ j x) (A ^ (-j)) := by
    intro R₀ n₁
    obtain ⟨C', n₀, hC', -, h⟩ := h10 R₀ (Nat.cast_nonneg _)
    refine off_zero.1 (le_of_tendsto_of_tendsto (b := atTop (α := ℕ)) tendsto_const_nhds
      (g := fun n : ℕ => ENNReal.ofReal (C' * Real.exp (-1 * n))) (ENNReal.tendsto_ofReal ?_) ?_)
    · have h1 : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
      simpa using h1.const_mul C'
    · filter_upwards [eventually_ge_atTop (max (max n₀ n₁) 1)] with n hn
      have hn0 : n₀ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
      have hn1 : n₁ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
      have hn2 : 1 ≤ n := (le_max_right _ _).trans hn
      refine (h P N.h (Or.inl hw) n (fun z j => E z (A ^ (-j))) hn0 fun j _ z => ⟨hE z _ (hpow j), (hEp z _ (hpow j)).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))⟩).mono fun ω hω x hx => ?_
      obtain ⟨j, hj, hj'⟩ := exists_level (Bad := fun j => ω ∈ E (Sep.site sm A (2 * n) j x) (A ^ (-j))) (hω x hx n (2 * n) (by exact_mod_cast hn2) le_rfl (by
        have h1 : ((Finset.Icc (n : ℤ) (2 * n)).card : ℝ) = n + 1 := by rw [Int.card_Icc, show ((2 * n : ℤ) + 1 - n).toNat = n + 1 by omega]; push_cast; ring
        rw [h1]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
      have hj2 := Finset.mem_Icc.1 hj
      exact ⟨j, 2 * n, by omega, hj2.2, hj'⟩
  -- large scales
  have hbig : ∀ᵐ ω ∂P, ∃ᶠ i : ℕ in atTop, ω ∉ E 0 (A ^ i) := by
    refine hlarge A (fun _ => 0) (le_max_right _ _) (fun i => by rw [norm_zero]; positivity) (Pin.field_iff.1 hw) (fun i => E 0 (A ^ i)) (1 / 2) (by norm_num) (fun i => hE 0 _ (by positivity)) fun i => ?_
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) ((hEp 0 _ (by positivity)).trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
  filter_upwards [ae_all_iff.2 fun R₀ => ae_all_iff.2 (hsmall R₀), hbig] with ω h1 h2
  refine ⟨fun x ε hε => ?_, fun M => ?_⟩
  · obtain ⟨R₀, hR₀⟩ := exists_nat_ge ‖x‖
    obtain ⟨n₁, hn₁⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hA1)
    obtain ⟨j, n₂, hj, hj2, h3⟩ := h1 R₀ n₁ x hR₀
    refine ⟨_, _, hpow j, ?_, ?_, hgood _ _ (hpow j) ω h3⟩
    · refine le_trans ?_ hn₁.le
      rw [inv_pow, ← zpow_natCast, ← zpow_neg]
      exact zpow_le_zpow_right₀ hA1.le (by omega)
    · rw [norm_sub_rev]
      exact (Sep.norm_site_sub_le hsm0 hA1.le hj2 x).trans (mul_le_of_le_one_left (hpow j).le hsmd)
  · obtain ⟨i, h3, h4⟩ := (h2.and_eventually ((tendsto_pow_atTop_atTop_of_one_lt hA1).eventually_ge_atTop M)).exists
    exact ⟨A ^ i, h4, by positivity, hgood 0 _ (by positivity) ω h3⟩

end ChargeContinuity.S6b
