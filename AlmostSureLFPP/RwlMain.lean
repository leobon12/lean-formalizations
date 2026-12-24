import AlmostSureLFPP.RwlLim
import AlmostSureLFPP.MnwMain

/-!
# Step C6 (local limits): statement and proof

Limits of rows are taken at depths `t n` far above the first depth `vk (ρ (m n))` at which the member `m n` is local: `vk (ρ (m n)) / t n → 0`, in `rowSet` and in the hypothesis of the first clause. (Below this depth `World.Seq` contains no information.)

`main : StB1F d → StB1N d → StB6b d → StB5u d → Rwl.StC6 d`. The same statement in the words of `RwsDef.lean` is `Rws.StC6`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open NonposCharge.Proofs.S10Lim (EnvL noiseLaw)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Rwl
variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-! ### The statement -/

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- all limits of rows of members `m n → ∞` at depths `t n → ∞`, `t n ≤ v (m n)`, `vk (ρ (m n)) / t n → 0` -/
def rowSet (S : Setup K P) (θ : Bool) (ψ : ℝ) (D : Distribution d → LSCMetric (Space d)) (o : ℕ → Option (Mollifier d)) (a : ℕ → Scale → ℝ) (ρ v : ℕ → ℝ) : Set (Env d) :=
  {e | ∃ (m : ℕ → ℕ) (t : ℕ → ℝ≥0), Tendsto m atTop atTop ∧ Tendsto t atTop atTop ∧ Tendsto (fun n => vk (ρ (m n)) / t n) atTop (𝓝 0) ∧ (∀ n, (t n : ℝ) ≤ v (m n)) ∧
    Tendsto (fun n => row S θ ψ D (o (m n)) (a (m n)) (t n)) atTop (𝓝 e)}

theorem vk_mono {r s : ℝ} (h : r ≤ s) : vk r ≤ vk s := by
  have := le_max_right r 0
  exact Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith [max_le_max_right 0 h])

theorem rad_of_bounded {ρ : ℕ → ℝ} {R : ℝ} (hρ : ∀ n, ρ n ≤ R) {m : ℕ → ℕ} {t : ℕ → ℝ≥0} (ht : Tendsto t atTop atTop) : Tendsto (fun n => vk (ρ (m n)) / t n) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => div_nonneg (by linarith [four_le_vk (ρ (m n))]) (t n).2) (fun n => div_le_div_of_nonneg_right (vk_mono (hρ (m n))) (t n).2) ?_
  exact (NNReal.tendsto_coe_atTop.2 ht).const_div_atTop (vk R)

end

/-- **C6 (local limits)**: rows of members `m n → ∞` at depths `t n → ∞`, `t n ≤ v (m n)`, `vk (ρ (m n)) / t n → 0`, have a convergent subsequence. For every limit `e` and every `j`, almost surely for the `j`-th law: the infima over polycubes of both families are locally regular extended metrics `D`, `E`, the families are their outer limits, and `C⁻¹D ≤ E ≤ CD`. -/
def StC6 (d : ℕ) [NeZero d] : Prop :=
  ∀ (hd : 3 ≤ d) (K : NoiseKernel d), ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)) (s : ℝ), 0 < ψ → IsCh d ψ q → q ≤ 0 → IsLQGMetric ψ q D → 0 < s → s < 1 / (100 * √d) → IsNormalized s D → ∀ Λ : ℝ, 1 ≤ Λ → ∃ C : ℝ, 1 ≤ C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (S : Setup K P) (hS : HasJointSharpField S) (θ : Bool) (o : ℕ → Option (Mollifier d)) (ρ v : ℕ → ℝ),
      let a := fun n => (wld S hd hS θ).med (o n) ψ s
      (wld S hd hS θ).Seq o ψ a D Λ p₀ ρ v →
      (∀ (m : ℕ → ℕ) (t : ℕ → ℝ≥0), Tendsto m atTop atTop → Tendsto t atTop atTop → Tendsto (fun n => vk (ρ (m n)) / t n) atTop (𝓝 0) → (∀ n, (t n : ℝ) ≤ v (m n)) →
        ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ e ∈ rowSet S θ ψ D o a ρ v, Tendsto (fun n => row S θ ψ D (o (m (r n))) (a (m (r n))) (t (r n))) atTop (𝓝 e)) ∧
      ∀ e ∈ rowSet S θ ψ D o a ρ v, ∀ j : ℕ, ∀ᵐ p ∂(e.2.2 j).toMeasure, SupercriticalLQGUniqueness.IsExtMetric (famInf p.2.1) ∧ SupercriticalLQGUniqueness.IsExtMetric (famInf p.2.2) ∧ IsLocallyRegular (famMet p.2.1) ∧ IsLocallyRegular (famMet p.2.2) ∧
        IsOuterLimit (famMet p.2.1) p.2.1 ∧ IsOuterLimit (famMet p.2.2) p.2.2 ∧ ∀ x, famMet p.2.2 x ≤ ENNReal.ofReal C * famMet p.2.1 x ∧ famMet p.2.1 x ≤ ENNReal.ofReal C * famMet p.2.2 x

/-! ### The depths of a coordinate -/

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : World (d := d) P} {o : ℕ → Option (Mollifier d)} {ψ q : ℝ} {a : ℕ → Scale → ℝ} {D : Distribution d → LSCMetric (Space d)} {Λ p : ℝ} {ρ v : ℕ → ℝ}

theorem seq_shift (h : W.Seq o ψ a D Λ p ρ v) (hΛ : 0 < Λ) {m : ℕ → ℕ} {t : ℕ → ℝ≥0} (ht : Tendsto t atTop atTop) (hr : Tendsto (fun n => vk (ρ (m n)) / t n) atTop (𝓝 0)) (hv : ∀ n, (t n : ℝ) ≤ v (m n)) (j : ℕ) :
    W.Seq (fun n => o (m n)) ψ (fun n => a (m n)) D Λ p (fun n => ρ (m n)) (fun n => ((t n - j : ℝ≥0) : ℝ)) := by
  have hs : Tendsto (fun n => t n - (j : ℝ≥0)) atTop atTop :=
    (tendsto_atTop_atTop.2 fun b => ⟨b + j, fun a ha => le_tsub_of_add_le_right ha⟩ : Tendsto (fun x : ℝ≥0 => x - j) atTop atTop).comp ht
  refine ⟨NNReal.tendsto_coe_atTop.2 hs, ?_, fun n => (h.fam (m n)).mono hΛ le_rfl le_rfl ((NNReal.coe_le_coe.2 tsub_le_self).trans (hv n))⟩
  have h2 := hr.const_mul 2
  rw [mul_zero] at h2
  refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (by linarith [four_le_vk (ρ (m n))]) (NNReal.coe_nonneg _)) ?_ h2
  filter_upwards [(NNReal.tendsto_coe_atTop.2 ht).eventually_ge_atTop (2 * j + 1 : ℝ)] with n hn
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  have h3 : ((t n - j : ℝ≥0) : ℝ) = t n - j := by rw [NNReal.coe_sub (by exact_mod_cast (by linarith : (j : ℝ) ≤ t n))]; simp
  have h4 : 0 ≤ vk (ρ (m n)) := by linarith [four_le_vk (ρ (m n))]
  rw [h3, ← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem seq_zero (h : W.Seq o ψ a D Λ p ρ v) (hΛ : 0 < Λ) {m : ℕ → ℕ} {t : ℕ → ℝ≥0} (ht : Tendsto t atTop atTop) (hr : Tendsto (fun n => vk (ρ (m n)) / t n) atTop (𝓝 0)) (hv : ∀ n, (t n : ℝ) ≤ v (m n)) :
    W.Seq (fun n => o (m n)) ψ (fun n => a (m n)) D Λ p (fun n => ρ (m n)) (fun n => (t n : ℝ)) := by simpa using seq_shift h hΛ ht hr hv 0
end

/-! ### The ratios -/

/-- a sequence in `(0,∞)` which is eventually in a compact interval is in a compact set -/
theorem exists_compact {x : ℕ → PosReal} {c C : ℝ} (hc : 0 < c) (h : ∀ᶠ n in atTop, c ≤ (x n : ℝ) ∧ (x n : ℝ) ≤ C) : ∃ A : Set PosReal, IsCompact A ∧ ∀ n, x n ∈ A := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have hC : 0 < C := hc.trans_le ((hN N le_rfl).1.trans (hN N le_rfl).2)
  refine ⟨Icc ⟨c, hc⟩ ⟨C, hC⟩ ∪ x '' Iio N, (S10Lim.isCompact_Icc_posReal _ _).union ((finite_Iio N).image x).isCompact, fun n => ?_⟩
  rcases lt_or_ge n N with h | h
  · exact Or.inr (mem_image_of_mem _ h)
  · exact Or.inl ⟨(hN n h).1, (hN n h).2⟩

theorem ratios (hd : 3 ≤ d) (hB : StB5u d) (k : Option (NoiseKernel d)) : ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (ψ q : ℝ) (D : Distribution d → LSCMetric (Space d)) (Λ : ℝ), IsLQGMetric ψ q D → 1 ≤ Λ →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := d) P), W.ker = k → ∀ (o : ℕ → Option (Mollifier d)) (a : ℕ → Scale → ℝ) (ρ : ℕ → ℝ) (t : ℕ → ℝ≥0), W.Seq o ψ a D Λ p₀ ρ (fun n => (t n : ℝ)) →
      ∀ j : ℕ, ∃ A : Set PosReal, IsCompact A ∧ ∀ n, toPos (a n (dep (t n - j : ℝ≥0))) * (toPos (a n (dep (t n))))⁻¹ ∈ A := by
  obtain ⟨p₀, hp₀, H⟩ := hB (by omega) k
  refine ⟨p₀, hp₀, fun ψ q D Λ hD hΛ => ?_⟩
  obtain ⟨A₁, v₁, hA₁, hv₁, H⟩ := H ψ q D hD Λ hΛ
  intro Ω _ P _ W hW o a ρ t hS j
  have hr : (0 : ℝ) < rad j := (rad j).2
  refine exists_compact (c := A₁⁻¹ * (2 : ℝ) ^ (-(A₁ * j)) / rad j) (C := A₁ * (2 : ℝ) ^ (A₁ * j) / rad j) (by positivity) ?_
  filter_upwards [seq_large hS (zero_lt_one.trans_le hv₁) 0, hS.top.eventually_ge_atTop (2 * (j : ℝ))] with n h1 h2
  obtain ⟨h3, h4⟩ := H P W hW (o n) (ρ n) (a n) (t n) (hS.fam n) (by linarith) j h2
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  have e1 : ((t n - j : ℝ≥0) : ℝ) = t n - j := by rw [NNReal.coe_sub (by exact_mod_cast (by linarith : (j : ℝ) ≤ t n))]; simp
  have e2 : ((toPos (a n (dep (t n - j : ℝ≥0))) * (toPos (a n (dep (t n))))⁻¹ : PosReal) : ℝ) = sT (a n) (t n) j / rad j := by
    rw [Positive.val_mul, Positive.coe_inv, coe_toPos ((hS.fam n).nrm _), coe_toPos ((hS.fam n).nrm _), e1, sT]
    field_simp
  rw [e2]
  exact ⟨div_le_div_of_nonneg_right h3 hr.le, div_le_div_of_nonneg_right h4 hr.le⟩

/-! ### Subsequences of rows -/

theorem exists_row {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hd : 3 ≤ d) {ψ q : ℝ} (hψ : 0 < ψ) {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) (S : Setup K P) (θ : Bool) (o : ℕ → Option (Mollifier d)) (a : ℕ → Scale → ℝ) (t : ℕ → ℝ≥0)
    (h : ∀ j : ℕ, ∃ A : Set PosReal, IsCompact A ∧ ∀ n, toPos (a n (dep (t n - j : ℝ≥0))) * (toPos (a n (dep (t n))))⁻¹ ∈ A) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ e : Env d, Tendsto (fun n => row S θ ψ D (o (r n)) (a (r n)) (t (r n))) atTop (𝓝 e) := by
  obtain ⟨u, N, hc⟩ := S10Lim.exists_isCoded S
  have := (S10Lim.lawL_compact_metrizable hc).1
  have := (S10Lim.lawL_compact_metrizable hc).2
  choose A hA hA' using h
  let x : ℕ → EnvL (noiseLaw S) := fun n => (fun j => twoPow (chi K ψ * j), fun j => toPos (a n (dep (t n - j : ℝ≥0))) * (toPos (a n (dep (t n))))⁻¹,
    fun j => ⟨S.lawWith fun ω => ((S.barMet D ω).fam, (Tb S θ ψ (o n) (a n) (t n - j) ω).fam), S10Lim.lawWith_mem S ((measurable_bar S hd hD).prodMk (measurable_finFam S hψ θ (o n) _ _))⟩)
  have hK : IsCompact (({fun j : ℕ => twoPow (chi K ψ * j)} : Set (ℕ → PosReal)) ×ˢ (univ.pi A) ×ˢ (univ : Set (ℕ → S10Lim.LawL (noiseLaw S)))) := isCompact_singleton.prod ((isCompact_univ_pi hA).prod isCompact_univ)
  obtain ⟨e, -, r, hr, hlim⟩ := hK.tendsto_subseq (x := x) fun n => ⟨rfl, fun j _ => hA' j n, mem_univ _⟩
  exact ⟨r, hr, e.toEnv, (S10Lim.isEmbedding_toEnv.continuous.tendsto e).comp hlim⟩

/-! ### C6 -/

/-- from MANY; of MANY only the test `pkg` is used -/
theorem main_of_many (d : ℕ) [NeZero d] (hM : StMANY d) (h6 : StB6b d) (h5 : StB5u d) : StC6 d := by
  intro hd K
  obtain ⟨p₁, hp₁, H1⟩ := coord hd hM h6 K
  obtain ⟨p₂, hp₂, H2⟩ := ratios hd h5 none
  obtain ⟨p₃, hp₃, H3⟩ := ratios hd h5 (some K)
  refine ⟨min p₁ (min p₂ p₃), lt_min hp₁ (lt_min hp₂ hp₃), fun ψ q D s hψ _ _ hD _ _ _ Λ hΛ => ?_⟩
  obtain ⟨C, hC, H1⟩ := H1 ψ q D Λ hψ hD hΛ
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ S hS θ o ρ v a hSeq
  have hΛ0 : 0 < Λ := by linarith
  refine ⟨fun m t hm ht hr hv => ?_, ?_⟩
  · have h0 := seq_zero hSeq hΛ0 ht hr hv
    have hrat : ∀ j : ℕ, ∃ A : Set PosReal, IsCompact A ∧ ∀ n, toPos (a (m n) (dep (t n - j : ℝ≥0))) * (toPos (a (m n) (dep (t n))))⁻¹ ∈ A := by
      cases θ with
      | true => exact H2 ψ q D Λ hD hΛ P _ rfl _ _ _ t (h0.mono hΛ0 ((min_le_right _ _).trans (min_le_left _ _)))
      | false => exact H3 ψ q D Λ hD hΛ P _ rfl _ _ _ t (h0.mono hΛ0 ((min_le_right _ _).trans (min_le_right _ _)))
    obtain ⟨r, hrm, e, he⟩ := exists_row hd hψ hD S θ (fun n => o (m n)) (fun n => a (m n)) t hrat
    have hrt := hrm.tendsto_atTop
    exact ⟨r, hrm, e, ⟨m ∘ r, t ∘ r, hm.comp hrt, ht.comp hrt, hr.comp hrt, fun n => hv _, he⟩, he⟩
  · rintro e ⟨m, t, -, ht, hr, hv, he⟩ j
    have h1 : Tendsto (fun n => (row S θ ψ D (o (m n)) (a (m n)) (t n)).2.2 j) atTop (𝓝 (e.2.2 j)) :=
      ((continuous_apply j).tendsto _).comp ((continuous_snd.tendsto _).comp ((continuous_snd.tendsto e).comp he))
    exact H1 P S hS θ _ _ _ (fun n => t n - j) ((seq_shift hSeq hΛ0 ht hr hv j).mono hΛ0 (min_le_left _ _)) _ h1

/-- **C6**, from B1 (both models), B6b, B5u. -/
theorem main (d : ℕ) [NeZero d] (hF : StB1F d) (hN : StB1N d) (h6 : StB6b d) (h5 : StB5u d) : StC6 d :=
  main_of_many d (many_of (Mnw.main d) hF hN) h6 h5

end AlmostSureLFPP.Rwl
