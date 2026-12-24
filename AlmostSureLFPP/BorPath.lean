import AlmostSureLFPP.BorCan

/-! # Step C11: the relations along one sample, for a general cutoff (after `L6Err`, `L6Path`) -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory ProbabilityTheory Filter Topology Metric TopologicalSpace
open scoped ENNReal

namespace AlmostSureLFPP.Bor

open SupercriticalLQGUniqueness SupercriticalLQGUniqueness.B2 SupercriticalLQGUniqueness.B2.PfeLocal
open LQGMetric LQGMetric.Blueprint LQGMetric.DFGPS LQGMetric.DFGPS.L217 LQGMetric.GM.Bilip
open LQGMetric.LFPP PfeWeyl
open Uniqueness.Toolkit.CompactPathInfimum

/-- Subsequences. -/
theorem Cutoff.comp {J : ℕ → DistC → C(ℂ, ℝ)} {e : ℕ → Set.Ioi (0 : ℝ)} (hJ : Cutoff J e) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    Cutoff (fun n => J (ψ n)) fun n => e (ψ n) :=
  ⟨fun n => hJ.meas _, fun n => hJ.sub _, fun n => hJ.const _, fun n => hJ.loc _, fun w => (hJ.conv w).comp hψ⟩

/-- The A-side comparison error is zero: `J n` is exactly additive. -/
theorem cut_ren {J : ℕ → DistC → C(ℂ, ℝ)} {e : ℕ → Set.Ioi (0 : ℝ)} (hJ : Cutoff J e) (S : L6Geo) (n : ℕ) (g : DistC) :
    J n (S.ren g) = J n g + ContinuousMap.const ℂ (-S.cA g) := hJ.const n g _

/-- The B-side comparison error on `B̄_R(0)`: the smoothing error of the harmonic part. -/
def b6ErrB (S : L6Geo) (J : ℕ → DistC → C(ℂ, ℝ)) (n : ℕ) (g₀ : L6S → DistC) (g : DistC) : ℝ :=
  ‖l6Res S.R (J n (S.N2 g₀ g) - (J n g - ContinuousMap.const ℂ (S.cA g) - S.Fb g₀ g))‖

theorem measurable_b6ErrB (S : L6Geo) {J : ℕ → DistC → C(ℂ, ℝ)} (n : ℕ) (hJ : Measurable (J n)) {g₀ : L6S → DistC}
    (hg₀ : Measurable g₀) (hN2 : Measurable (S.N2 g₀)) : Measurable (b6ErrB S J n g₀) := by
  have hF : Measurable fun g => J n (S.N2 g₀ g) - (J n g - ContinuousMap.const ℂ (S.cA g) - S.Fb g₀ g) :=
    ContinuousMap.measurable_iff_eval.2 fun z => by
      simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply]
      exact ((continuous_eval_const z).measurable.comp (hJ.comp hN2)).sub
        ((((continuous_eval_const z).measurable.comp hJ).sub S.measurable_cA).sub ((continuous_eval_const z).measurable.comp (S.measurable_Fb hg₀)))
  exact continuous_norm.measurable.comp ((continuous_l6Res S.R).measurable.comp hF)

/-- **B-side error `→ 0`**, for every sample. -/
theorem b6_errB_tendsto {J : ℕ → DistC → C(ℂ, ℝ)} {e : ℕ → Set.Ioi (0 : ℝ)} (hJ : Cutoff J e) (S : L6Geo) (g₀ : L6S → DistC) (g : DistC) :
    Tendsto (fun n => b6ErrB S J n g₀ g) atTop (𝓝 0) := by
  have e1 : ∀ n, J n (S.N2 g₀ g) - (J n g - ContinuousMap.const ℂ (S.cA g) - S.Fb g₀ g) = S.Fb g₀ g - J n (ofCont (S.Fb g₀ g)) := by
    intro n
    rw [L6Geo.N2, hJ.sub, cut_ren hJ]
    ext x; simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.const_apply]; ring
  simp only [b6ErrB, e1]
  have h := ((continuous_l6Res S.R).tendsto _).comp ((tendsto_const_nhds (x := S.Fb g₀ g)).sub (hJ.conv (S.Fb g₀ g)))
  have h0 : l6Res S.R (S.Fb g₀ g - S.Fb g₀ g) = 0 := by ext x; simp [l6Res]
  rw [h0] at h
  simpa using h.norm

/-- The upper half of the Cauchy sandwich for the observables: recovery inside slightly larger rectangles. -/
def Sand (T : ℕ → SupercriticalLQGUniqueness.LSCMetric) (L : SupercriticalLQGUniqueness.LSCMetric) : Prop :=
  ∀ (c : L5Code) (m₁ m₂ : ℕ), m₁ < m₂ → limsup (fun n => l5Obs (T n) (l6Enlarge c m₁)) atTop ≤ l5Obs L (l6Enlarge c m₂)

theorem limsup_sub (u : ℕ → ℝ≥0∞) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) : limsup (fun n => u (ψ n)) atTop ≤ limsup u atTop := by
  refine le_of_forall_gt fun c hc => ?_
  obtain ⟨c', h2, h3⟩ := exists_between hc
  exact (limsup_le_of_le (by isBoundedDefault) ((hψ.eventually (eventually_lt_of_limsup_lt h2)).mono fun _ h => h.le)).trans_lt h3

theorem Sand.comp {T : ℕ → SupercriticalLQGUniqueness.LSCMetric} {L : SupercriticalLQGUniqueness.LSCMetric} (h : Sand T L) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) : Sand (fun n => T (ψ n)) L := fun c m₁ m₂ hm =>
  (limsup_sub (fun n => l5Obs (T n) (l6Enlarge c m₁)) hψ).trans (h c m₁ m₂ hm)

section Sample

variable {ξ : ℝ} (hξ : 0 ≤ ξ) {a : ℕ → Set.Ioi (0 : ℝ)} {J : ℕ → DistC → C(ℂ, ℝ)} {e : ℕ → Set.Ioi (0 : ℝ)}
  (hJ : Cutoff J e) (he : Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0)) (S : L6Geo) {f : ℕ → DistC} {L : LSCMetric}
  (hconv : Tendsto (fun n => normalizedLFPPMetric ξ (a n) (J n (f n))) atTop (𝓝 L))
  (hsmall : Sand (fun n => normalizedLFPPMetric ξ (a n) (J n (f n))) L)

include hconv in
theorem b6_sample_liminf (d : L5Code) :
    l5Obs L d ≤
      liminf (fun n => l5Obs (normalizedLFPPMetric ξ (a n) (J n (f n))) d) atTop :=
  compactPathInf_seq_liminf hconv (l5Rect_isCompact _) (l5Ball_isCompact _) (l5Ball_isCompact _)

include hJ in
/-- A-side finite-stage identity: `Aₙ(d) = e^{-ξ cₙ} obs_{Gₙ}(d)`. -/
theorem b6_cmpA {n : ℕ} {d : L5Code} (hact : l6Act S.V₁ (e n) d) (g : DistC) :
    b6An ξ a J e S n g d = ENNReal.ofReal (Real.exp (-(ξ * S.cA g))) * l5Obs (normalizedLFPPMetric ξ (a n) (J n g)) d := by
  rw [b6An_apply hact, add_zero, cut_ren hJ, l6_obs_add_const, mul_neg]

include hξ in
/-- B-side finite-stage comparison. -/
theorem b6_cmpB {g₀ : L6S → DistC} {n : ℕ} {d : L5Code} (hact : l6Act S.U₁ (e n) d) (j : ℕ)
    (g : DistC) :
    b6Bn ξ a J e S g₀ n g (d, j) ≤ ENNReal.ofReal (Real.exp (ξ * (b6ErrB S J n g₀ g +
        ‖l6Res S.R (l6W S.R j) - S.u g₀ g‖))) *
        l5Obs (normalizedLFPPMetric ξ (a n) (J n g)) d ∧
      l5Obs (normalizedLFPPMetric ξ (a n) (J n g)) d ≤
        ENNReal.ofReal (Real.exp (ξ * (b6ErrB S J n g₀ g +
          ‖l6Res S.R (l6W S.R j) - S.u g₀ g‖))) * b6Bn ξ a J e S g₀ n g (d, j) := by
  have hd : l5Rect d.1 ⊆ (S.U₁ : Set ℂ) := (self_subset_cthickening _).trans hact
  set δ := b6ErrB S J n g₀ g + ‖l6Res S.R (l6W S.R j) - S.u g₀ g‖ with hδ
  have hb : ∀ x ∈ (S.U₁ : Set ℂ),
      |(J n (S.N2 g₀ g) + l6W S.R j) x - J n g x| ≤ δ := by
    intro x hx
    have hxR := S.hU₁R hx
    have h1 := l6_abs_le_norm_res (R := S.R) (J n (S.N2 g₀ g) -
      (J n g - ContinuousMap.const ℂ (S.cA g) - S.Fb g₀ g)) hxR
    have h2 := ContinuousMap.norm_coe_le_norm (l6Res S.R (l6W S.R j) - S.u g₀ g) ⟨x, hxR⟩
    simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.const_apply,
      Real.norm_eq_abs, l6Res_apply, L6Geo.u] at h1 h2 ⊢
    have e1 : J n (S.N2 g₀ g) x + l6W S.R j x - J n g x =
        (J n (S.N2 g₀ g) x - (J n g x - S.cA g - S.Fb g₀ g x)) +
          (l6W S.R j x - (S.Fb g₀ g x + S.cA g)) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    show _ ≤ b6ErrB S J n g₀ g + _
    exact add_le_add h1 h2
  have hb' : ∀ x ∈ (S.U₁ : Set ℂ),
      |J n g x - (J n (S.N2 g₀ g) + l6W S.R j) x| ≤ δ :=
    fun x hx => by rw [abs_sub_comm]; exact hb x hx
  rw [b6Bn_apply hact]
  exact ⟨l6_obs_cmp hξ _ S.U₁.isOpen hb hd, l6_obs_cmp hξ _ S.U₁.isOpen hb' hd⟩

include hJ he hconv in
/-- **A side, lower relation along the sample.** -/
theorem b6_pathA_lower {c : ℝ} (hc : Tendsto (fun n => S.cA (f n)) atTop (𝓝 c)) {d : L5Code}
    (hd : l5Rect d.1 ⊆ (S.V₁ : Set ℂ)) :
    ENNReal.ofReal (Real.exp (-(ξ * c))) * l5Obs L d ≤ liminf (fun n => b6An ξ a J e S n (f n) d) atTop := by
  have hβ : Tendsto (fun n => ξ * S.cA (f n)) atTop (𝓝 (ξ * c)) := hc.const_mul ξ
  have hcmp : ∀ᶠ n in atTop, l5Obs (normalizedLFPPMetric ξ (a n) (J n (f n))) d ≤ ENNReal.ofReal (Real.exp (ξ * S.cA (f n))) * b6An ξ a J e S n (f n) d := by
    filter_upwards [l6_eventually_act S.V₁.isOpen hd he] with n hn
    rw [b6_cmpA hJ S hn (f n), ← mul_assoc, l6_ofReal_exp_mul, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  exact (l6_mul_le_mul_left (b6_sample_liminf hconv d)).trans (l6_le_liminf_of_cmp hβ hcmp)

include hJ he hconv hsmall in
/-- **A side, upper relation along the sample.** -/
theorem b6_pathA_upper {c : ℝ} (hc : Tendsto (fun n => S.cA (f n)) atTop (𝓝 c)) (c₀ : L5Code) {m₀ : ℕ}
    (hd : l5Rect (l6Enlarge c₀ m₀).1 ⊆ (S.V₁ : Set ℂ)) :
    limsup (fun n => b6An ξ a J e S n (f n) (l6Enlarge c₀ m₀)) atTop ≤ ENNReal.ofReal (Real.exp (-(ξ * c))) * l5Obs L (l6Enlarge c₀ (m₀ + 1)) := by
  have hβ : Tendsto (fun n => -(ξ * S.cA (f n))) atTop (𝓝 (-(ξ * c))) := (hc.const_mul ξ).neg
  have hcmp : ∀ᶠ n in atTop, b6An ξ a J e S n (f n) (l6Enlarge c₀ m₀) ≤
      ENNReal.ofReal (Real.exp (-(ξ * S.cA (f n)))) * l5Obs (normalizedLFPPMetric ξ (a n) (J n (f n))) (l6Enlarge c₀ m₀) := by
    filter_upwards [l6_eventually_act S.V₁.isOpen hd he] with n hn
    exact (b6_cmpA hJ S hn (f n)).le
  exact (l6_limsup_le_of_cmp hβ hcmp).trans (l6_mul_le_mul_left (hsmall c₀ _ _ (Nat.lt_succ_self m₀)))

include hξ he hconv in
/-- **B side, lower relation along the sample.** -/
theorem b6_pathB_lower {g₀ : L6S → DistC}
    (herr : Tendsto (fun n => b6ErrB S J n g₀ (f n)) atTop (𝓝 0)) {u : C(L6K S.R, ℝ)}
    (hu : Tendsto (fun n => S.u g₀ (f n)) atTop (𝓝 u)) {d : L5Code}
    (hd : l5Rect d.1 ⊆ (S.U₁ : Set ℂ)) (j : ℕ) {η : ℝ}
    (hη : ‖l6Res S.R (l6W S.R j) - u‖ < η) :
    ENNReal.ofReal (Real.exp (-(ξ * η))) * l5Obs L d ≤
      liminf (fun n => b6Bn ξ a J e S g₀ n (f n) (d, j)) atTop := by
  set η₀ := ‖l6Res S.R (l6W S.R j) - u‖
  have hβ : Tendsto (fun n => ξ * (b6ErrB S J n g₀ (f n) +
      ‖l6Res S.R (l6W S.R j) - S.u g₀ (f n)‖)) atTop (𝓝 (ξ * η₀)) := by
    have : Tendsto (fun n => ‖l6Res S.R (l6W S.R j) - S.u g₀ (f n)‖) atTop (𝓝 η₀) :=
      (tendsto_const_nhds.sub hu).norm
    simpa using (herr.add this).const_mul ξ
  have hcmp : ∀ᶠ n in atTop, l5Obs (normalizedLFPPMetric ξ (a n) (J n (f n))) d ≤
      ENNReal.ofReal (Real.exp (ξ * (b6ErrB S J n g₀ (f n) +
        ‖l6Res S.R (l6W S.R j) - S.u g₀ (f n)‖))) * b6Bn ξ a J e S g₀ n (f n) (d, j) := by
    filter_upwards [l6_eventually_act S.U₁.isOpen hd he] with n hn
    exact (b6_cmpB hξ S hn j (f n)).2
  refine le_trans ?_ ((l6_mul_le_mul_left (b6_sample_liminf hconv d)).trans
    (l6_le_liminf_of_cmp hβ hcmp))
  exact l6_mul_le_mul_right (l6_ofReal_exp_le
    (neg_le_neg (mul_le_mul_of_nonneg_left hη.le hξ)))

include hξ he hconv hsmall in
/-- **B side, upper relation along the sample.** -/
theorem b6_pathB_upper {g₀ : L6S → DistC}
    (herr : Tendsto (fun n => b6ErrB S J n g₀ (f n)) atTop (𝓝 0)) {u : C(L6K S.R, ℝ)}
    (hu : Tendsto (fun n => S.u g₀ (f n)) atTop (𝓝 u)) (c₀ : L5Code) {m₀ : ℕ}
    (hd : l5Rect (l6Enlarge c₀ m₀).1 ⊆ (S.U₁ : Set ℂ)) (j : ℕ) {η : ℝ}
    (hη : ‖l6Res S.R (l6W S.R j) - u‖ < η) :
    limsup (fun n => b6Bn ξ a J e S g₀ n (f n) (l6Enlarge c₀ m₀, j)) atTop ≤
      ENNReal.ofReal (Real.exp (ξ * η)) * l5Obs L (l6Enlarge c₀ (m₀ + 1)) := by
  set η₀ := ‖l6Res S.R (l6W S.R j) - u‖
  have hβ : Tendsto (fun n => ξ * (b6ErrB S J n g₀ (f n) +
      ‖l6Res S.R (l6W S.R j) - S.u g₀ (f n)‖)) atTop (𝓝 (ξ * η₀)) := by
    have : Tendsto (fun n => ‖l6Res S.R (l6W S.R j) - S.u g₀ (f n)‖) atTop (𝓝 η₀) :=
      (tendsto_const_nhds.sub hu).norm
    simpa using (herr.add this).const_mul ξ
  have hcmp : ∀ᶠ n in atTop, b6Bn ξ a J e S g₀ n (f n) (l6Enlarge c₀ m₀, j) ≤
      ENNReal.ofReal (Real.exp (ξ * (b6ErrB S J n g₀ (f n) +
        ‖l6Res S.R (l6W S.R j) - S.u g₀ (f n)‖))) *
        l5Obs (normalizedLFPPMetric ξ (a n) (J n (f n))) (l6Enlarge c₀ m₀) := by
    filter_upwards [l6_eventually_act S.U₁.isOpen hd he] with n hn
    exact (b6_cmpB hξ S hn j (f n)).1
  refine (l6_limsup_le_of_cmp hβ hcmp).trans ?_
  refine (l6_mul_le_mul_left (hsmall c₀ _ _ (Nat.lt_succ_self m₀))).trans ?_
  exact l6_mul_le_mul_right (l6_ofReal_exp_le (mul_le_mul_of_nonneg_left hη.le hξ))

end Sample

end AlmostSureLFPP.Bor
