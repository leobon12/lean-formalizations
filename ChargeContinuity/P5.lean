import ChargeContinuity.P5Num
import ChargeContinuity.A4Pin
import ChargeContinuity.A6Ex
import ChargeContinuity.SkelB2
import ChargeContinuity.P3

/-!
# One improvement step, (5.9)

`main`: `Skel.StP5 K` from the statements of `StD6`, `StP4` and `StB7` (of `StB7` only (a), the Lipschitz bound of `χ`); `StP3` is imported. `main_of`: the same with `StP3` as a hypothesis.
The tests of `StD6` are `𝓗(b')` for the field pinned at the site, together with the almost sure transfer `StP3`(c) to the metrics of the working field; this changes the test only on a null set. `n = m`, `C₄ = 2`, `K₁ = 8`, list `{(1,2)}`, `σ = κ = ε/(48C₀)`, `c_* = min(1/2, b_*/M_*)`, `C₁₃ = C₅ + 2/b_*`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist)
open HigherDimLQGMetric (ann affineComp)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.P5
variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

omit [NeZero d] in
theorem affineComp_one_zero (g : Distr d) : affineComp 1 0 g = g := by
  have h2 := HigherDimLQGMetric.affineComp_inv_affineComp (r := 1) one_ne_zero (0 : Space d) g
  rw [HigherDimLQGMetric.affineComp_affineComp] at h2
  simpa only [inv_one, mul_one, smul_zero, neg_zero, add_zero, one_ne_zero] using h2

omit [NeZero d] in
/-- the field pinned at `(z,r)` does not see an earlier pin -/
theorem pinF_pinF (η η' : PinDensity (Space d)) (g : Distr d) (z : Space d) {r : ℝ} (hr : 0 < r) : pinF η (pinF η' g 0 1) z r = pinF η g z r := by
  have h : ∀ c : ℝ, Lfp.repin η (affineComp r z (addF g fun _ => c)) = Lfp.repin η (affineComp r z g) := fun c => by
    rw [Nrm.affineComp_addC hr, Lfp.repin_add_const]
  rw [pinF, pinF, pinF, affineComp_one_zero]
  exact h _

theorem pinF_work {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : Setup K μ} {g : Ω → Distr d} (hg : IsWorkField S g) (ω : Ω) (z : Space d) {r : ℝ} (hr : 0 < r) : pinF (pinA d) (g ω) z r = pinF (pinA d) (S.h ω) z r := by
  rcases hg with rfl | rfl
  exacts [rfl, pinF_pinF _ _ _ _ hr]

theorem ae_reg_work (hd : 2 ≤ d) {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsFam K χ D) {t : ℝ} (ht : 0 < t) {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {S : Setup K μ} {g : Ω → Distr d} (hg : IsWorkField S g) :
    ∀ᵐ ω ∂μ, Tkt.Reg (D t (g ω)).toExtMetric := by
  have := S.isProbabilityMeasure
  have h : AllChargeCovariance.IsAdmissible (E := Space d) S.h μ := ST.isAdmissible_of_field (A2.isSpherePinnedField_h hd S).field
  refine A7.ae_reg (hD t ht) μ g ?_
  rcases hg with rfl | rfl
  exacts [h, A4.isAdmissible_pinF (pinA d) 0 one_pos h]

omit [NeZero d] in
/-- the unit as an exponential -/
theorem unitS_eq (χ : ℝ → ℝ) (t : ℝ) (g : Distr d) (z : Space d) {A : ℝ} (hA : 0 < A) (i : ℕ) :
    unitS (pinA d) χ t g z (Lvl.rad A i) = Real.exp (t * pinM (pinA d) g z (Lvl.rad A i) - χ t * (i * Real.log A)) := by
  have hr : 0 < Lvl.rad A i := zpow_pos hA _
  have hl : Real.log (Lvl.rad A i) = -(i * Real.log A) := by rw [Lvl.rad, Real.log_zpow]; push_cast; ring
  rw [unitS, Real.rpow_def_of_pos hr, hl, ← Real.exp_add]; congr 1; ring

/-- **The tests for `StD6`**: `𝓗(b')` at the site, for the pinned field and, by `StP3`(c), for the metrics of the working field -/
theorem tests (h3 : StP3 K) {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsFam K χ D) {t s M b' p A : ℝ} (ht : 0 < t) (hs : 0 < s) (hA : 2 ≤ A) (hH : HProb K D t s M b' p)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Setup K μ) {g : Ω → Distr d} (hg : IsWorkField S g) (z : Space d) (i : ℕ) :
    ∃ T : Set Ω, Sep.Loc μ (restrictionSigma S.h (ann z (1 / 200 * Lvl.rad A i) (12 * Lvl.rad A i))) T ∧ μ Tᶜ ≤ ENNReal.ofReal p ∧
      ∀ ω ∈ T, ∀ κ : ℝ, unitS (pinA d) χ s (g ω) z (Lvl.rad A i) ≤ Real.exp κ * unitS (pinA d) χ t (g ω) z (Lvl.rad A i) →
        HTestAt (D t (g ω)).toExtMetric (D s (g ω)).toExtMetric z (Lvl.rad A i) (M * unitS (pinA d) χ t (g ω) z (Lvl.rad A i)) (b' * Real.exp κ) := by
  have hr : 0 < Lvl.rad A i := zpow_pos (by linarith) _
  obtain ⟨⟨F, hF, hFe⟩, h2⟩ := PJoin.tests_for_D6 h3 hD ht hs hA hH S z i
  have h1 := (h3 χ D hD s t hs ht S g hg z _ hr).2.2
  set T₀ := {ω | HTest (D t (pinF (pinA d) (S.h ω) z (Lvl.rad A i))).toExtMetric (D s (pinF (pinA d) (S.h ω) z (Lvl.rad A i))).toExtMetric M b'} with hT₀
  set G := {ω | ∀ M b' κ : ℝ, HTest (D t (pinF (pinA d) (g ω) z (Lvl.rad A i))).toExtMetric (D s (pinF (pinA d) (g ω) z (Lvl.rad A i))).toExtMetric M b' →
      unitS (pinA d) χ s (g ω) z (Lvl.rad A i) ≤ Real.exp κ * unitS (pinA d) χ t (g ω) z (Lvl.rad A i) →
        HTestAt (D t (g ω)).toExtMetric (D s (g ω)).toExtMetric z (Lvl.rad A i) (M * unitS (pinA d) χ t (g ω) z (Lvl.rad A i)) (b' * Real.exp κ)} with hG
  have hGe : ∀ᵐ ω ∂μ, ω ∈ G := h1
  have he : (T₀ ∩ G : Set Ω) =ᵐ[μ] T₀ := by
    filter_upwards [hGe] with ω hω
    exact propext ⟨fun h => h.1, fun h => ⟨h, hω⟩⟩
  refine ⟨T₀ ∩ G, ⟨F, hF, he.trans hFe⟩, (measure_congr he.compl).trans_le h2, fun ω hω κ hκ => hω.2 M b' κ ?_ hκ⟩
  have h4 : HTest (D t (pinF (pinA d) (S.h ω) z (Lvl.rad A i))).toExtMetric (D s (pinF (pinA d) (S.h ω) z (Lvl.rad A i))).toExtMetric M b' := hω.1
  rwa [← pinF_work hg ω z hr] at h4

omit [NeZero d] in
/-- the constant of `StD6` for both working fields -/
theorem exists_const {Q : Nm d → ℝ → Prop} (hQ : ∀ ν C C', C ≤ C' → Q ν C → Q ν C') (h : ∀ ν, ∃ C : ℝ, 0 < C ∧ Q ν C) : ∃ C : ℝ, 0 < C ∧ ∀ ν : Nm d, (ν = .sph ∨ ν = .pin (pinA d)) → Q ν C := by
  obtain ⟨C, hC, h1⟩ := h .sph
  obtain ⟨C', -, h2⟩ := h (.pin (pinA d))
  refine ⟨max C C', hC.trans_le (le_max_left _ _), fun ν hν => ?_⟩
  rcases hν with rfl | rfl
  exacts [hQ _ _ _ (le_max_left _ _) h1, hQ _ _ _ (le_max_right _ _) h2]

/-- `StP5` from the statements of `StD6`, `StP3`, `StP4`, `StB7` -/
theorem main_of (hd : 2 ≤ d) (hD6 : StD6 d) (hP3 : StP3 K) (hP4 : StP4 K) (hB7 : StB7 d K) : StP5 K := by
  obtain ⟨p₀, p₁, w₀, A, hp₀, hp₁, hw₀, hw₀', hA, h6⟩ := hD6 K
  obtain ⟨p₀', p₁', hp₀', hp₁', h4⟩ := hP4
  refine ⟨min p₀ p₀', min p₁ p₁', lt_min hp₀ hp₀', lt_min hp₁ hp₁', fun χ D a b β θ R hW => ?_⟩
  have hD := hW.fam
  have ha := hW.pos
  have hA0 : 0 < A := by linarith
  obtain ⟨ps, Ms, C₅, hps, hMs, hC₅, h6⟩ := h6 w₀ A hw₀ le_rfl le_rfl χ D a b β θ R (hW.mono (min_le_left _ _) (min_le_left _ _)) 2 8 (by norm_num) (by norm_num)
  obtain ⟨bs, c₆, hbs, hc₆, h6⟩ := h6 {(1, 2)} (by simp; norm_num)
  obtain ⟨b₁, hb₁, h4⟩ := h4 χ D a b β θ R (hW.mono (min_le_right _ _) (min_le_right _ _))
  have hχ := (hB7 hd χ D hD).1
  refine ⟨A, min ps (1 / 2), max 1 Ms, b₁, hA, lt_min hps (by norm_num), (min_le_right _ _).trans_lt (by norm_num), le_max_left _ _, hb₁, fun C₀ hC₀ U w p Pl Kc hU hbp => ?_⟩
  obtain ⟨δ₀, C₁₀, C₄, c₄, -, -, hC₁₀, hC₄, hc₄, h4⟩ := h4 (pinA d) U w p Pl Kc hU hbp
  obtain ⟨hUo, hUb⟩ := A6.isDom_isOpen hU.dom
  have hp : 0 < p := hb₁.trans hbp
  obtain ⟨Cw, hCw, hosc⟩ := A6.log_weight_lip hUo hUb hU.weight hp
  obtain ⟨ρ, hρ, hUρ⟩ := hUb.subset_closedBall_lt 0 0
  obtain ⟨C₆, hC₆, h6⟩ := exists_const (fun ν C C' hCC h => fun {Ω} [MeasurableSpace Ω] {P} S t ht n Tst h1 h2 => (h S t ht n Tst h1 h2).le (mul_le_mul_of_nonneg_right hCC (Real.exp_pos _).le)) fun ν => h6 ν ρ hρ
  -- the constants
  set L := √(2 * d) with hL
  set lA := Real.log A with hlA
  have hlA0 : 0 ≤ lA := Real.log_nonneg (by linarith)
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  set Λ := |χ a| + L * (b - a) with hΛ
  have hΛt : ∀ t ∈ Icc a b, |χ t| ≤ Λ := fun t ht => by
    have h1 := hχ a t ha (ha.trans_le ht.1)
    rw [abs_of_nonneg (sub_nonneg.2 ht.1)] at h1
    have h2 : L * (t - a) ≤ L * (b - a) := by gcongr; exact ht.2
    have h3 := abs_sub_abs_le_abs_sub (χ t) (χ a)
    linarith
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans (hΛt a ⟨le_rfl, hW.le⟩)
  set C₇ := 2 * L * lA + (C₅ + 2 * Λ * lA) / a with hC₇
  have hC₇0 : 0 ≤ C₇ := by positivity
  set c := min (min c₆ c₄) (1 / (48 * C₀ * (C₇ + 1))) with hc
  have hc0 : 0 < c := lt_min (lt_min hc₆ hc₄) (by positivity)
  refine ⟨min (1 / 2) (bs / Ms), 3 * (C₁₀ + 432 * Cw * C₀ + 2), C₅ + 2 / bs, max 1 (max C₆ C₄), c, lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num), ?_, by positivity, one_pos.trans_le (le_max_left _ _), hc0, ?_⟩
  · have : 0 ≤ Cw * C₀ := by positivity
    linarith
  intro t ht s hs ε b' hε hε' hb hb' hH N m hN hm hts Ω _ μ S g hg
  have ht0 := hW.pos_of_mem ht
  have hs0 := hW.pos_of_mem hs
  have hN' : 1 + Real.log (1 / ε) ≤ N := by
    have : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (one_le_one_div hε (by linarith))
    exact (le_mul_of_one_le_left (by linarith) (le_max_left _ _)).trans hN
  obtain ⟨hm1, n1, n2, n3⟩ := num hCw hC₀ hε hε' hN' hm hC₁₀
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  set σ := ε / (48 * C₀) with hσ
  have hσ0 : 0 < σ := by positivity
  have hσ' : σ ≤ 1 / 4 := (div_le_self hε.le (by linarith)).trans hε'.le
  have hts1 : |t - s| ≤ c₄ := by
    have h1 : |t - s| ≤ |t - s| * m := le_mul_of_one_le_right (abs_nonneg _) hm1'
    have h2 : c * ε ≤ c := mul_le_of_le_one_right hc0.le (by linarith)
    exact h1.trans (hts.trans (h2.trans ((min_le_left _ _).trans (min_le_right _ _))))
  have hκ : C₇ * (|t - s| * m) ≤ σ := by
    have h1 : c * ε ≤ 1 / (48 * C₀ * (C₇ + 1)) * ε := mul_le_mul_of_nonneg_right (min_le_right _ _) hε.le
    calc C₇ * (|t - s| * m) ≤ (C₇ + 1) * (1 / (48 * C₀ * (C₇ + 1)) * ε) := mul_le_mul (by linarith) (hts.trans h1) (by positivity) (by linarith)
      _ = σ := by rw [hσ]; field_simp
  obtain ⟨ν, hν, hgν⟩ := hg.exists_nf
  -- the events
  choose T hT1 hT2 hT3 using fun z i => tests hP3 hD ht0 hs0 hA (hH.mono (le_max_right 1 Ms) le_rfl (min_le_left ps (1 / 2))) S hg z i
  have e6 := h6 ν hν S t ht m T (fun z i _ => hT1 z i) fun z i _ => hT2 z i
  rw [← hgν] at e6
  have e4 := h4 S g hg t ht s hs hts1 N
  have hreg := ae_reg_work hd hD ht0 hg
  refine ((e6.and e4 (by positivity) (by positivity)).of_ae (B := _) (hreg.mono fun ω hD' hω => ?_)).le ?_
  swap
  · have hcm : c ≤ c₆ := (min_le_left _ _).trans (min_le_left _ _)
    have hcn : c ≤ c₄ := (min_le_left _ _).trans (min_le_right _ _)
    have k6 : C₆ ≤ max 1 (max C₆ C₄) := (le_max_left _ _).trans (le_max_right _ _)
    have k4 : C₄ ≤ max 1 (max C₆ C₄) := (le_max_right _ _).trans (le_max_right _ _)
    gcongr
  obtain ⟨g6, g4⟩ := hω
  intro P u v u' v' hP hu hv hcost hfar htr q e hq hqe he hqe'
  have hqI : q ∈ Icc u v := ⟨htr.left.trans hq, hqe.trans (he.trans htr.right)⟩
  have hPq : P q ∈ U := hP.mapsTo hqI
  obtain ⟨I, hI, hcard, hgood⟩ := g6 (P q) (hUρ hPq)
  obtain ⟨i, hi⟩ : I.Nonempty := Finset.card_pos.1 (by
    have : (0 : ℝ) < I.card := by linarith
    exact_mod_cast this)
  obtain ⟨t1, t2, t3, t4, t5⟩ := hgood i hi
  have hi2 := (Finset.mem_Icc.1 (hI hi)).2
  set z := ctr w₀ A m i (P q)
  set Sg := unitS (pinA d) χ t (g ω) z (Lvl.rad A i) with hSg
  have hSg0 : 0 < Sg := (Real.exp_pos _).trans_le t2
  have hratio : unitS (pinA d) χ s (g ω) z (Lvl.rad A i) ≤ Real.exp σ * Sg := by
    rw [hSg, unitS_eq _ _ _ _ hA0, unitS_eq _ _ _ _ hA0, ← Real.exp_add]
    rw [hSg, unitS_eq _ _ _ _ hA0, Real.exp_le_exp] at t2 t3
    exact Real.exp_le_exp.2 (num_unit ha ht.1 hlA0 hi2 hL0 (hΛt t ht) (hχ s t hs0 ht0) t2 t3 hκ)
  have hlam : 1 ≤ w (P q) := hU.weight.one_le _ hPq
  have hlam0 : 0 < w (P q) := by linarith
  obtain ⟨q₁, s₁, s₂, r1, r2, r3, r4, r5, r6, r7, r8⟩ := one_omega (E := (D s (g ω)).toExtMetric) hU.weight hD' hCw hosc hw₀ hw₀' hA hσ0 hσ' n1 n2 n3 hP hcost
    (g4 P u v hP hu hv hcost hfar).1 htr hq hqe he hqe' (hI hi) (t4 (1, 2) (by simp)) t5 (hT3 z i ω (t1 hm1) σ hratio)
  have hhalf : 1 / 2 ≤ Real.exp (-σ) := by linarith [Real.add_one_le_exp (-σ)]
  have hbS : 0 < bs * Sg := by positivity
  refine ⟨q₁, s₁, s₂, r1, r2, r3, r4, ?_, ?_, ?_⟩
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (r7.trans r6)
    have h1 : Real.exp (-(2 / bs)) ≤ bs / 2 := by
      rw [Real.exp_neg, show bs / 2 = (2 / bs)⁻¹ by rw [inv_div]]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (2 / bs)])
    have h2 : Real.exp (-(2 / bs * m)) ≤ Real.exp (-(2 / bs)) := Real.exp_le_exp.2 (neg_le_neg (le_mul_of_one_le_right (by positivity) hm1'))
    calc Real.exp (-((C₅ + 2 / bs) * m)) = Real.exp (-(2 / bs * m)) * Real.exp (-(C₅ * m)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ bs / 2 * Sg := mul_le_mul (h2.trans h1) t2 (Real.exp_pos _).le (by positivity)
      _ = 1 / 2 * 1 * (bs * Sg) := by ring
      _ ≤ _ := by gcongr
  · refine le_trans ?_ r7
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (min_le_right _ _)) r5).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc bs / Ms * (w (P q) / 2 * (Ms * Sg)) = 1 / 2 * w (P q) * (bs * Sg) := by field_simp
      _ ≤ _ := by gcongr
  · refine r8.trans ?_
    gcongr
    exact num_coef hC₀ hε hε' hb hb'

/-- **`StP5`.** Used: `StD6`, `StP4`, and `StB7`(a). -/
theorem main (hd : 2 ≤ d) (hD6 : StD6 d) (hP4 : StP4 K) (hB7 : StB7 d K) : StP5 K := main_of hd hD6 (P3.main hd K) hP4 hB7

end ChargeContinuity.P5
