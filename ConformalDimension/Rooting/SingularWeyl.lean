import HigherDimLQGMetric.Metric.WeylMetric
import HigherDimLQGMetric.Metric.WeylBridge
import HigherDimLQGMetric.Metric.WeightedLength

/-!
# Singular Weyl scaling `e^{ξ φ}·M` (packet PC4b, item 1: definitions and generic lemmas)

For a continuous metric `M` on `ℝ^d`, a point `x` and a weight `φ : ℝ^d → ℝ` (in the application continuous on
`ℝ^d ∖ {x}` and tending to `+∞` at `x`), the **singular Weyl scaling** is
`(e^{ξ φ}·M)(z, w) = inf ∫_0^L ρ(P t) dt` over paths `P` from `z` to `w` parametrized by `M`-length, with the weight
`ρ = e^{ξ φ}` off `x` and `ρ(x) = ∞` (`singWeight`, `singWeylScale`; values in `[0, ∞]`). This is HigherDimLQGMetric's
`weylScale` with an extended, possibly unbounded weight; for paths avoiding `x` the two integrands agree.

Generic lemmas used by the identification theorem (`SingularWeylIdent`):
* `singWeylScale_le`, `le_singWeylScale`, `singWeylScale_triangle` (concatenation of paths);
* `setLIntegral_Icc_add`: additivity of `∫_{[s,t]}` over adjacent intervals;
* `le_of_local_le`: an additive interval function bounded locally by another additive one is bounded globally
  (Lebesgue number + uniform partition);
* `curveLength_le_of_forall_Ioo`, `setLIntegral_Icc_le_of_forall_Ioo`: lengths of continuous curves and integrals over
  `[a, b]` are suprema over compact subintervals of `(a, b)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ConformalDimension.Rooting

open HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### Definitions -/

/-- The singular Weyl weight: `e^{ξ φ(y)}` for `y ≠ x`, `∞` at `y = x`. -/
def singWeight (ξ : ℝ) (φ : Rd d → ℝ) (x y : Rd d) : ℝ≥0∞ :=
  if y = x then ∞ else ENNReal.ofReal (Real.exp (ξ * φ y))

/-- **Singular Weyl scaling** `(e^{ξ φ}·M)(z, w)`: the infimum of `∫_0^L ρ(P t) dt` over paths `P` from `z` to `w`
parametrized by `M`-length on `[0, L]`, `ρ = singWeight ξ φ x` (`= e^{ξ φ}` off `x`, `∞` at `x`). -/
def singWeylScale (ξ : ℝ) (φ : Rd d → ℝ) (x : Rd d) (M : ContMetric d) (z w : Rd d) : ℝ≥0∞ :=
  ⨅ (L : ℝ) (P : ℝ → Rd d) (_ : 0 ≤ L) (_ : ContinuousOn (M.pt ∘ P) (Icc 0 L))
    (_ : HasUnitSpeedOn (M.pt ∘ P) (Icc 0 L)) (_ : P 0 = z) (_ : P L = w),
    ∫⁻ t in Icc 0 L, singWeight ξ φ x (P t)

variable {ξ : ℝ} {φ : Rd d → ℝ} {x : Rd d} {M : ContMetric d} {z w : Rd d}

theorem singWeight_of_ne {y : Rd d} (h : y ≠ x) :
    singWeight ξ φ x y = ENNReal.ofReal (Real.exp (ξ * φ y)) := by
  simp [singWeight, h]

theorem singWeight_self : singWeight ξ φ x x = ∞ := by simp [singWeight]

theorem singWeylScale_le {L : ℝ} {P : ℝ → Rd d} (hL : 0 ≤ L)
    (hc : ContinuousOn (M.pt ∘ P) (Icc 0 L)) (hu : HasUnitSpeedOn (M.pt ∘ P) (Icc 0 L))
    (h0 : P 0 = z) (h1 : P L = w) :
    singWeylScale ξ φ x M z w ≤ ∫⁻ t in Icc 0 L, singWeight ξ φ x (P t) :=
  iInf_le_of_le L <| iInf_le_of_le P <| iInf_le_of_le hL <| iInf_le_of_le hc <|
    iInf_le_of_le hu <| iInf_le_of_le h0 <| iInf_le_of_le h1 le_rfl

theorem le_singWeylScale {c : ℝ≥0∞}
    (h : ∀ (L : ℝ) (P : ℝ → Rd d), 0 ≤ L → ContinuousOn (M.pt ∘ P) (Icc 0 L) →
      HasUnitSpeedOn (M.pt ∘ P) (Icc 0 L) → P 0 = z → P L = w →
      c ≤ ∫⁻ t in Icc 0 L, singWeight ξ φ x (P t)) :
    c ≤ singWeylScale ξ φ x M z w := by
  simp only [singWeylScale, le_iInf_iff]
  exact h

/-! ### Integrals over adjacent intervals -/

/-- `∫_{[s, u]} f = ∫_{[s, t]} f + ∫_{[t, u]} f` for `s ≤ t ≤ u` (Lebesgue measure). -/
theorem setLIntegral_Icc_add (f : ℝ → ℝ≥0∞) {s t u : ℝ} (hst : s ≤ t) (htu : t ≤ u) :
    ∫⁻ τ in Icc s u, f τ = (∫⁻ τ in Icc s t, f τ) + ∫⁻ τ in Icc t u, f τ := by
  rw [← Icc_union_Ioc_eq_Icc hst htu, lintegral_union measurableSet_Ioc
    (Set.disjoint_left.2 fun τ h1 h2 => not_le.2 h2.1 h1.2), setLIntegral_congr Ioc_ae_eq_Icc]

/-! ### Concatenation -/

/-- Concatenation of two admissible paths. -/
theorem singWeylScale_le_add_of_paths {y : Rd d} {L₁ L₂ : ℝ} {P Q : ℝ → Rd d} (hL₁ : 0 ≤ L₁)
    (hL₂ : 0 ≤ L₂) (hu₁ : HasUnitSpeedOn (M.pt ∘ P) (Icc 0 L₁))
    (hu₂ : HasUnitSpeedOn (M.pt ∘ Q) (Icc 0 L₂)) (hP0 : P 0 = z) (hP1 : P L₁ = y)
    (hQ0 : Q 0 = y) (hQ1 : Q L₂ = w) :
    singWeylScale ξ φ x M z w ≤ (∫⁻ t in Icc 0 L₁, singWeight ξ φ x (P t)) +
      ∫⁻ t in Icc 0 L₂, singWeight ξ φ x (Q t) := by
  set R : ℝ → Rd d := fun t => if t ≤ L₁ then P t else Q (t + -L₁) with hR
  have hR1 : EqOn (M.pt ∘ R) (M.pt ∘ P) (Icc 0 L₁) := fun t ht => by
    simp [hR, ht.2]
  have hR2 : EqOn R (Q ∘ fun t => t + -L₁) (Icc L₁ (L₁ + L₂)) := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · subst h; simp [hR, hP1, hQ0]
    · simp [hR, not_le.2 h]
  have hu₂' : HasUnitSpeedOn (M.pt ∘ (Q ∘ fun t => t + -L₁)) (Icc L₁ (L₁ + L₂)) := by
    have := hasUnitSpeedOn_comp_add (-L₁) hu₂
    rw [zero_sub, neg_neg, sub_neg_eq_add, add_comm L₂] at this
    exact this
  have hu : HasUnitSpeedOn (M.pt ∘ R) (Icc 0 (L₁ + L₂)) :=
    HasUnitSpeedOn.Icc_Icc (hasUnitSpeedOn_congr hR1 hu₁)
      (hasUnitSpeedOn_congr (fun t ht => congrArg M.pt (hR2 ht)) hu₂')
  have hR0 : R 0 = z := by simp [hR, hL₁, hP0]
  have hRL : R (L₁ + L₂) = w := by
    rw [hR2 ⟨le_add_of_nonneg_right hL₂, le_rfl⟩]; simp [hQ1]
  refine (singWeylScale_le (add_nonneg hL₁ hL₂) (continuousOn_of_hasUnitSpeedOn hu) hu hR0
    hRL).trans_eq ?_
  rw [← Icc_union_Ioc_eq_Icc hL₁ (le_add_of_nonneg_right hL₂),
    lintegral_union measurableSet_Ioc
      (Set.disjoint_left.2 fun t h1 h2 => not_le.2 h2.1 h1.2)]
  congr 1
  · exact setLIntegral_congr_fun measurableSet_Icc fun t ht => by simp [hR, ht.2]
  · rw [setLIntegral_congr Ioc_ae_eq_Icc, setLIntegral_congr_fun measurableSet_Icc
      (g := fun t => singWeight ξ φ x (Q (t + -L₁)))
      (fun t ht => by simp only [hR2 ht, Function.comp_apply]),
      LQGMetric.setLIntegral_Icc_comp_add (fun τ => singWeight ξ φ x (Q τ)),
      add_neg_cancel, show L₁ + L₂ + -L₁ = L₂ by ring]

/-- **Triangle inequality** for the singular Weyl scaling (concatenation of paths). -/
theorem singWeylScale_triangle (y : Rd d) :
    singWeylScale ξ φ x M z w ≤ singWeylScale ξ φ x M z y + singWeylScale ξ φ x M y w := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
  have hfin1 : singWeylScale ξ φ x M z y < ∞ := lt_of_le_of_lt le_self_add hfin
  have hfin2 : singWeylScale ξ φ x M y w < ∞ := lt_of_le_of_lt le_add_self hfin
  have hε2 : (0 : ℝ≥0∞) < (ε / 2 : NNReal) := by
    have : (0 : NNReal) < ε / 2 := half_pos hε
    exact_mod_cast this
  obtain ⟨L₁, P, hL₁, hc₁, hu₁, h0, h1, hP⟩ : ∃ (L : ℝ) (P : ℝ → Rd d), 0 ≤ L ∧
      ContinuousOn (M.pt ∘ P) (Icc 0 L) ∧ HasUnitSpeedOn (M.pt ∘ P) (Icc 0 L) ∧ P 0 = z ∧ P L = y ∧
      ∫⁻ t in Icc 0 L, singWeight ξ φ x (P t) < singWeylScale ξ φ x M z y + (ε / 2 : NNReal) := by
    have := ENNReal.lt_add_right hfin1.ne hε2.ne'
    simpa only [singWeylScale, iInf_lt_iff, exists_prop] using this
  obtain ⟨L₂, Q, hL₂, hc₂, hu₂, h0', h1', hQ⟩ : ∃ (L : ℝ) (Q : ℝ → Rd d), 0 ≤ L ∧
      ContinuousOn (M.pt ∘ Q) (Icc 0 L) ∧ HasUnitSpeedOn (M.pt ∘ Q) (Icc 0 L) ∧ Q 0 = y ∧ Q L = w ∧
      ∫⁻ t in Icc 0 L, singWeight ξ φ x (Q t) < singWeylScale ξ φ x M y w + (ε / 2 : NNReal) := by
    have := ENNReal.lt_add_right hfin2.ne hε2.ne'
    simpa only [singWeylScale, iInf_lt_iff, exists_prop] using this
  calc singWeylScale ξ φ x M z w
      ≤ (∫⁻ t in Icc 0 L₁, singWeight ξ φ x (P t)) + ∫⁻ t in Icc 0 L₂, singWeight ξ φ x (Q t) :=
        singWeylScale_le_add_of_paths hL₁ hL₂ hu₁ hu₂ h0 h1 h0' h1'
    _ ≤ (singWeylScale ξ φ x M z y + (ε / 2 : NNReal)) +
        (singWeylScale ξ φ x M y w + (ε / 2 : NNReal)) := add_le_add hP.le hQ.le
    _ = singWeylScale ξ φ x M z y + singWeylScale ξ φ x M y w + ε := by
        rw [add_add_add_comm, ← ENNReal.coe_add, add_halves]

/-! ### Local-to-global comparison of additive interval functions -/

/-- If `F, G` are additive on `[a, b]` and `F ≤ G` on all small enough subintervals around every point of `[a, b]`,
then `F a b ≤ G a b` (Lebesgue number of the cover by small windows, uniform partition). -/
theorem le_of_local_le {F G : ℝ → ℝ → ℝ≥0∞} {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ s t u, a ≤ s → s ≤ t → t ≤ u → u ≤ b → F s u = F s t + F t u)
    (hG : ∀ s t u, a ≤ s → s ≤ t → t ≤ u → u ≤ b → G s u = G s t + G t u)
    (hloc : ∀ τ ∈ Icc a b, ∃ ε > 0, ∀ s t, a ≤ s → s ≤ t → t ≤ b → τ - ε < s → t < τ + ε →
      F s t ≤ G s t) :
    F a b ≤ G a b := by
  choose! ε hε hεle using hloc
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (s := Icc a b)
    (c := fun τ : Icc a b => Metric.ball (τ : ℝ) (ε τ)) isCompact_Icc
    (fun _ => Metric.isOpen_ball)
    (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, Metric.mem_ball_self (hε y hy)⟩)
  obtain ⟨N, hN, hNδ⟩ := exists_uniform_fine hab hδ
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set h : ℝ := (b - a) / N with hh
  have hh0 : 0 ≤ h := div_nonneg (sub_nonneg.2 hab) hNpos.le
  set t : ℕ → ℝ := fun k => a + k * h with ht
  have ht0 : t 0 = a := by simp [ht]
  have htN : t N = b := by
    simp only [ht, hh]
    rw [mul_div_cancel₀ _ hNpos.ne']
    ring
  have htmem : ∀ k ≤ N, t k ∈ Icc a b := fun k hk => by
    refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hh0), ?_⟩
    rw [← htN]
    simp only [ht]
    gcongr
  have hsucc : ∀ k, t (k + 1) = t k + h := fun k => by simp only [ht]; push_cast; ring
  -- the piece `[t k, t (k + 1)]`
  have hpiece : ∀ k < N, F (t k) (t (k + 1)) ≤ G (t k) (t (k + 1)) := by
    intro k hk
    have hk0 := htmem k hk.le
    have hk1 := htmem (k + 1) hk
    obtain ⟨τ, hτ⟩ := hleb (t k) hk0
    have h1 : t k ∈ Metric.ball (τ : ℝ) (ε τ) := hτ (Metric.mem_ball_self hδ)
    have h2 : t (k + 1) ∈ Metric.ball (τ : ℝ) (ε τ) := by
      refine hτ ?_
      rw [Metric.mem_ball, Real.dist_eq, hsucc, add_sub_cancel_left, abs_of_nonneg hh0]
      exact hNδ
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at h1 h2
    refine hεle τ τ.2 _ _ hk0.1 ?_ hk1.2 (by linarith [h1.1]) (by linarith [h2.2])
    rw [hsucc]; linarith
  have key : ∀ m ≤ N, F a (t m) ≤ G a (t m) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [ht0]
      exact hεle a ⟨le_rfl, hab⟩ a a le_rfl le_rfl hab (by linarith [hε a ⟨le_rfl, hab⟩])
        (by linarith [hε a ⟨le_rfl, hab⟩])
    | succ m ih =>
      intro hm
      have hm0 := htmem m (Nat.le_of_succ_le hm)
      have hm1 := htmem (m + 1) hm
      have hle : t m ≤ t (m + 1) := by rw [hsucc]; linarith
      rw [hF a (t m) (t (m + 1)) le_rfl hm0.1 hle hm1.2, hG a (t m) (t (m + 1)) le_rfl hm0.1 hle hm1.2]
      exact add_le_add (ih (Nat.le_of_succ_le hm)) (hpiece m hm)
  simpa [htN] using key N le_rfl

/-! ### Lengths and integrals as suprema over interior subintervals -/

/-- The length of a curve continuous on `[a, b]` is at most `c` as soon as its lengths on all compact subintervals of
`(a, b)` are (Mathlib's one-sided continuity of the variation). -/
theorem curveLength_le_of_forall_Ioo {X : Type*} [PseudoEMetricSpace X] {F : ℝ → X} {a b : ℝ}
    (hF : ContinuousOn F (Icc a b)) {c : ℝ≥0∞}
    (h : ∀ s t, a < s → s ≤ t → t < b → curveLength F s t ≤ c) : curveLength F a b ≤ c := by
  rcases le_or_gt b a with hba | hab
  · rw [curveLength_of_ge F hba]; exact zero_le
  refine le_of_forall_lt fun e he => ?_
  have hca : ContinuousWithinAt F (Ici a) a :=
    (continuousWithinAt_Icc_iff_Ici hab).1 (hF a ⟨le_rfl, hab.le⟩)
  have e1 : eVariationOn F (Ioc a b) = eVariationOn F (Icc a b) :=
    eVariationOn.eVariationOn_Ioc_eq_Icc_of_continuousWithinAt hca
  have he' : e < eVariationOn F (Ioc a b) := by rw [e1]; exact he
  obtain ⟨s, hs, t, ht, hst, hlt⟩ := eVariationOn.exists_lt_eVariationOn_inter_Icc he'
  have hsub : Ioc a b ∩ Icc s t = Icc s t :=
    inter_eq_right.2 fun y hy => ⟨lt_of_lt_of_le hs.1 hy.1, hy.2.trans ht.2⟩
  rw [hsub] at hlt
  have hcb : ContinuousWithinAt F (Iic t) t :=
    (continuousWithinAt_Icc_iff_Iic hst).1
      (hF.mono (Icc_subset_Icc hs.1.le ht.2) t ⟨hst.le, le_rfl⟩)
  have e2 : eVariationOn F (Ico s t) = eVariationOn F (Icc s t) :=
    eVariationOn.eVariationOn_Ico_eq_Icc_of_continuousWithinAt hcb
  rw [← e2] at hlt
  obtain ⟨s', hs', t', ht', hst', hlt'⟩ := eVariationOn.exists_lt_eVariationOn_inter_Icc hlt
  have hsub' : Ico s t ∩ Icc s' t' = Icc s' t' :=
    inter_eq_right.2 fun y hy => ⟨hs'.1.trans hy.1, lt_of_le_of_lt hy.2 ht'.2⟩
  rw [hsub'] at hlt'
  exact lt_of_lt_of_le hlt' (h s' t' (lt_of_lt_of_le hs.1 hs'.1) hst'.le
    (lt_of_lt_of_le ht'.2 ht.2))

/-- An integral over `[a, b]` is at most `c` as soon as the integrals over all compact subintervals of `(a, b)` are. -/
theorem setLIntegral_Icc_le_of_forall_Ioo (f : ℝ → ℝ≥0∞) {a b : ℝ} {c : ℝ≥0∞}
    (h : ∀ s t, a < s → s ≤ t → t < b → ∫⁻ τ in Icc s t, f τ ≤ c) : ∫⁻ τ in Icc a b, f τ ≤ c := by
  rcases le_or_gt b a with hba | hab
  · have h0 : (volume : Measure ℝ) (Icc a b) = 0 := by
      rw [Real.volume_Icc, ENNReal.ofReal_eq_zero]; linarith
    rw [setLIntegral_measure_zero _ _ h0]; exact zero_le
  rw [← setLIntegral_congr Ioo_ae_eq_Icc]
  set δ : ℕ → ℝ := fun n => (b - a) / (n + 3) with hδ
  have hδpos : ∀ n, 0 < δ n := fun n => div_pos (sub_pos.2 hab) (by positivity)
  have hδanti : Antitone δ := fun m n hmn => by
    simp only [hδ]
    exact div_le_div_of_nonneg_left (sub_pos.2 hab).le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 3)
  have hδsmall : ∀ n, a + δ n < b - δ n := fun n => by
    have : 2 * δ n < b - a := by
      simp only [hδ]
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith [sub_pos.2 hab]
    linarith
  have hU : Ioo a b = ⋃ n, Icc (a + δ n) (b - δ n) := by
    ext y
    simp only [mem_Ioo, mem_iUnion, mem_Icc]
    constructor
    · rintro ⟨hy1, hy2⟩
      obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / min (y - a) (b - y))
      have hm : 0 < min (y - a) (b - y) := lt_min (sub_pos.2 hy1) (sub_pos.2 hy2)
      have hlt : δ n < min (y - a) (b - y) := by
        simp only [hδ]
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hm] at hn
        nlinarith
      exact ⟨n, by linarith [min_le_left (y - a) (b - y)], by linarith [min_le_right (y - a) (b - y)]⟩
    · rintro ⟨n, h1, h2⟩
      exact ⟨by linarith [hδpos n], by linarith [hδpos n]⟩
  have hdir : Directed (· ⊆ ·) fun n => Icc (a + δ n) (b - δ n) :=
    Monotone.directed_le fun m n hmn => Icc_subset_Icc (by linarith [hδanti hmn])
      (by linarith [hδanti hmn])
  rw [hU, setLIntegral_iUnion_of_directed _ hdir]
  exact iSup_le fun n => h _ _ (by linarith [hδpos n]) (hδsmall n).le (by linarith [hδpos n])

end ConformalDimension.Rooting
