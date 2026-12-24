import ChargeContinuity.Q2bDet
import ChargeContinuity.Q2bProb
import ChargeContinuity.SkelQ
import ChargeContinuity.B3
import ChargeContinuity.B5Main
import ChargeContinuity.B6Main
import ChargeContinuity.B7
import ChargeContinuity.P4

/-!
# The experiment in the interior

`main (hd : 2 ≤ d) (hD9 : Skel.StD9 d) : Skel.StQ2b K`. `StB7`(a) (the bound of `|χ|` on `[a,b]`, which `StD9` asks for) is imported (`main_of` has it as a hypothesis).
`StD9` is applied to the centre `z₀ = (0,1/3,0)`, the radius `1/100`, the working field `gA S`, and one orthogonal map for each frame. With `F` the function of `StD9`: `Λ = c₀ x F(x)² + F(x)^{2+P}`, `W_m = C (10Λ)^p` at `x = 1/v`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal RealInnerProductSpace

namespace ChargeContinuity.Q2b
open A1 (InT)
variable {d : ℕ} [NeZero d]

theorem main_of (hd : 2 ≤ d) {K : NoiseKernel d} (hB7 : StB7 d K) (hD9 : StD9 d) : StQ2b K := by
  classical
  obtain ⟨p₀, p₁, h0, h1, hD9⟩ := hD9 K
  refine ⟨p₀, p₁, h0, h1, fun χ a b => ?_⟩
  obtain ⟨b₁, hb₁, hD9⟩ := hD9 a b (|χ a| + √(2 * d) * (b - a))
  refine ⟨b₁, fun D β θ R hW wB Pw pw η hC hC' φ _ 𝓕 h𝓕 p' hp' => ?_⟩
  obtain ⟨δ₁, hδ, -, hD9⟩ := hD9 wB Pw pw η hC χ D β θ R hW (P4.chi_bound hd hB7 hW.fam hW.pos) hC'
  let i₁ : Fin d := ⟨1, hd⟩
  have hi : (0 : Fin d) ≠ i₁ := fun h => by have := congrArg Fin.val h; simp [i₁] at this
  -- one orthogonal map for each frame
  have hO : ∀ e : Space d × Space d, ∃ O : Space d ≃ₗᵢ[ℝ] Space d, e ∈ 𝓕 → O (EuclideanSpace.single 0 1) = e.1 ∧ O (EuclideanSpace.single i₁ 1) = e.2 := fun e => by
    by_cases he : e ∈ 𝓕
    · obtain ⟨O, hO⟩ := exists_iso hi e (h𝓕 e he); exact ⟨O, fun _ => hO⟩
    · exact ⟨LinearIsometryEquiv.refl ℝ _, fun h => absurd h he⟩
  choose O hO using hO
  obtain ⟨F, iF, hD9⟩ := hD9 (.pin (pinA d)) φ ((1 / 3 : ℝ) • EuclideanSpace.single i₁ 1) (1 / 100) (by norm_num) (𝓕.image O) p' hp'
  have hPw : 1 ≤ Pw := by linarith [hC.lower]
  have hpw : 0 < pw := by linarith [hC.upper]
  obtain ⟨C, hC1, hwt⟩ := weight_depth hC.weight hpw
  -- the numbers
  have h2P : 0 < (2 : ℝ) ^ Pw := Real.rpow_pos_of_pos two_pos _
  have hδi := inv_pos.2 hδ
  set c₀ : ℝ := 100 + 2 * Pw + 2 ^ Pw + δ₁⁻¹ with hc₀
  have hc1 : 1 ≤ c₀ := by linarith
  let Φ : ℝ → ℝ := fun x => c₀ * (x * F x ^ 2) + F x ^ 2 * F x ^ Pw
  have iΦ : InT Φ := ((InT.id.mul (iF.pow 2)).const_mul hc1).add ((iF.pow 2).mul (iF.rpow (by linarith)))
  have big : ∀ x, 1 ≤ x → ∀ c, 0 ≤ c → c ≤ c₀ → c * (x * F x ^ 2) ≤ Φ x := fun x hx c hc hcc => by
    have h3 := iF.pos hx
    have h4 : 0 ≤ F x ^ 2 * F x ^ Pw := by positivity
    have h5 : c * (x * F x ^ 2) ≤ c₀ * (x * F x ^ 2) := by gcongr
    exact h5.trans (le_add_of_nonneg_right h4)
  have one : ∀ x, 1 ≤ x → F x ≤ x * F x ^ 2 ∧ F x ^ 2 ≤ x * F x ^ 2 ∧ 1 ≤ x * F x ^ 2 := fun x hx => by
    have h3 := iF.one_le x hx
    have h4 : F x ≤ F x ^ 2 := by nlinarith
    have h5 : F x ^ 2 ≤ x * F x ^ 2 := le_mul_of_one_le_left (by positivity) hx
    exact ⟨h4.trans h5, h5, h3.trans (h4.trans h5)⟩
  have hΦc : ∀ x, 1 ≤ x → ∀ c, 0 ≤ c → c ≤ c₀ → c ≤ Φ x := fun x hx c hc hcc => (le_mul_of_one_le_right hc (one x hx).2.2).trans (big x hx c hc hcc)
  refine ⟨Φ, fun x => C * (10 * Φ x) ^ pw, iΦ, ((iΦ.const_mul (by norm_num)).rpow hpw.le).const_mul hC1, fun x hx => hΦc x hx 100 (by norm_num) (by linarith), fun v hv hv1 t ht s hs hts Ω _ μ S => ?_⟩
  have hx : 1 ≤ v⁻¹ := (one_le_inv₀ hv).2 (by linarith)
  obtain ⟨J, k, o, -, hk, hoB, -, hD9⟩ := hD9 v hv (by linarith)
  simp only [one_div v] at hk hD9
  set f := F v⁻¹
  have hf1 : 1 ≤ f := iF.one_le _ hx
  have hf : 0 < f := one_pos.trans_le hf1
  have hfΦ : f ≤ Φ v⁻¹ := (one _ hx).1.trans ((one_mul (v⁻¹ * f ^ 2)).symm.le.trans (big _ hx 1 zero_le_one hc1))
  have hr := msh_pos k
  have hts' : |s - t| ≤ 1 / f := by
    rw [abs_sub_comm, one_div]; exact hts.trans (inv_anti₀ hf hfΦ)
  have hballs : ∀ l, ‖o l - (1 / 3 : ℝ) • EuclideanSpace.single i₁ 1‖ + msh k ≤ 1 / 100 := fun l => ball_center hr.le (hoB l)
  -- the similarity, for all trials at once
  have hg := D9.field_nf hd S (.pin (pinA d))
  have hP : IsProbabilityMeasure μ := S.whiteNoise.isProbabilityMeasure
  have sim : ∀ u ∈ Icc a b, ∀ᵐ ω ∂μ, ∀ e ∈ 𝓕, ∀ l, ∀ x y : Space d, (D u (nf S (.pin (pinA d)) ω)).toExtMetric (O e (o l + msh k • x), O e (o l + msh k • y)) =
      ENNReal.ofReal (unitS η χ u (rotF (O e) (nf S (.pin (pinA d)) ω)) (o l) (msh k)) * (D u (pinF η (rotF (O e) (nf S (.pin (pinA d)) ω)) (o l) (msh k))).toExtMetric (x, y) := fun u hu =>
    (Finset.eventually_all 𝓕).2 fun e _ => ae_all_iff.2 fun l => ae_sim (hW.fam u (hW.pos_of_mem hu)) η μ hg (O e) (o l) hr
  refine (hD9 S s hs t ht hts').of_ae ?_
  filter_upwards [sim t ht, sim s hs] with ω st ss hω e he
  obtain ⟨⟨l, hl⟩, hall⟩ := hω (O e) (Finset.mem_image_of_mem O he)
  obtain ⟨hT, hlog⟩ := hall l
  have T1 := hT t (by simp)
  have T2 := hT s (by simp)
  obtain ⟨γ, u, w, hγ⟩ := T2.exists_opt
  obtain ⟨hdisp, hpt⟩ := T2.opt γ u w hγ
  have u1 := unitS_pos η χ t (rotF (O e) (nf S (.pin (pinA d)) ω)) (o l) hr
  have u2 := unitS_pos η χ s (rotF (O e) (nf S (.pin (pinA d)) ω)) (o l) hr
  have huu : unitS η χ s (rotF (O e) (nf S (.pin (pinA d)) ω)) (o l) (msh k) ≤ Real.exp (v / 10) * unitS η χ t (rotF (O e) (nf S (.pin (pinA d)) ω)) (o l) (msh k) := by
    rw [← div_le_iff₀ u1, ← Real.log_le_iff_le_exp (div_pos u2 u1)]; exact (abs_le.1 hlog).2
  have hn : Nums v Pw pw C f (msh k) (Φ v⁻¹) (C * (10 * Φ v⁻¹) ^ pw) :=
    { v_pos := hv, v_lt := hv1, P_ge := hPw, p_pos := hpw, F_ge := hf1, r_ge := hk, r_le := msh_le_one k, wt := le_rfl
      slab := le_trans (le_of_eq (by ring)) (big _ hx (2 * Pw) (by linarith) (by linarith))
      up := (mul_le_mul_of_nonneg_left (one _ hx).2.1 h2P.le).trans (big _ hx (2 ^ Pw) h2P.le (by linarith))
      lo := le_add_of_nonneg_left (by positivity) }
  have hinv : (Φ v⁻¹)⁻¹ ≤ δ₁ := inv_le_of_inv_le₀ hδ (hΦc _ hx _ hδi.le (by linarith))
  obtain ⟨L, γ', hTr⟩ := trial_of (reg := Reg2 φ (nf S (.pin (pinA d)) ω) χ t s (Φ v⁻¹)) hn hC.weight hC.radial hwt (hO e he).1 (hO e he).2 (hballs l) T1.unit u2 huu (st e he l) (ss e he l) T1.scalar hl hγ hdisp
    fun z hz => ⟨(hpt z hz).1, (hpt z hz).2.2.mono hinv hfΦ hfΦ, (hpt z hz).2.1.mono hinv hfΦ hfΦ⟩
  exact ⟨_, _, _, _, L, γ', hTr⟩

/-- **`Q2b`(b)**, from `StD9` -/
theorem main (hd : 2 ≤ d) {K : NoiseKernel d} (hD9 : StD9 d) : StQ2b K :=
  main_of hd (B7.main (B5.main (B3.main K)) (B6.main (B5.main (B3.main K)))) hD9

end ChargeContinuity.Q2b
