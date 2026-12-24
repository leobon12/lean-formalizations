import ChargeContinuity.SkelR2
import ChargeContinuity.SkelRWt
import ChargeContinuity.SkelPJoin

/-!
# `StR9` from `StR8`, `StP7`(a), `StP7`(b), `StB7`(a) (Theorem 7.2, the induction)

`stR9_of`: the induction of page 38. Order of the constants: `M`, `p` → `M' = max(M, M_*, 1)`, `p' = min(p, p_*)`, the weight, `C₀ = max(C₀(P7b), 2)` → `Φ₈` of `StR8` for `(M',p',C₀)` → `Ψ_a`, `Ψ_b` of `improved_event`, `start_event` (`SkelPJoin.lean`) for the failure `p'/4` → `Φ`.
For `ε`: `v = ε/100`, `Y = Φ₈(1/v)`, step `1/(2Y)`; the class with data `(1/Y,Y,Y)` for `t` is regular for `s` with the margin `1/(2Y)`, by the Lipschitz bound for `q = χ(t)/t` on `[a,b]`. The number of steps depends on `v`, but the separation does not depend on the step.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist intSetDist)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.SkelR
open ChargeContinuity.Skel

variable {d : ℕ} [NeZero d]

/-- **the form of `StB7`(a) which Section 7 needs** -/
def NeedB7a (d : ℕ) [NeZero d] : Prop := ∀ (K : NoiseKernel d) (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)), IsFam K χ D → ∀ t s : ℝ, 0 < t → 0 < s → |χ t - χ s| ≤ √(2 * d) * |t - s|

/-- `q = χ(t)/t` is Lipschitz on `[a,b]`, `a > 0`, if `χ` is -/
theorem chg_lip {χ : ℝ → ℝ} {a b L : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (h : ∀ t s : ℝ, 0 < t → 0 < s → |χ t - χ s| ≤ L * |t - s|) :
    ∃ L' : ℝ, 0 ≤ L' ∧ ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |chg χ t - chg χ s| ≤ L' * |t - s| := by
  refine ⟨L / a + (|χ a| + L * |b - a|) / (a * a), by positivity, fun t ht s hs => ?_⟩
  have ht0 := ha.trans_le ht.1
  have hs0 := ha.trans_le hs.1
  have h1 : |χ s| ≤ |χ a| + L * |b - a| := by
    have h2 := h s a hs0 ha
    have h3 : |s - a| ≤ |b - a| := by rw [abs_of_nonneg (by linarith [hs.1]), abs_of_nonneg (by linarith [hs.1, hs.2])]; linarith [hs.2]
    have h4 : |χ s| ≤ |χ a| + |χ s - χ a| := by
      have := abs_add_le (χ a) (χ s - χ a)
      rwa [add_sub_cancel] at this
    linarith [mul_le_mul_of_nonneg_left h3 hL]
  have h5 : chg χ t - chg χ s = (χ t - χ s) / t + χ s * (s - t) / (t * s) := by unfold chg; field_simp; ring
  rw [h5]
  refine (abs_add_le _ _).trans ?_
  have h6 : |(χ t - χ s) / t| ≤ L / a * |t - s| := by
    rw [abs_div, abs_of_pos ht0, div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) (h t s ht0 hs0) ha ht.1
  have h7 : |χ s * (s - t) / (t * s)| ≤ (|χ a| + L * |b - a|) / (a * a) * |t - s| := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos ht0 hs0), abs_sub_comm s t, div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) (by positivity) (mul_le_mul ht.1 hs.1 ha.le ht0.le)
  rw [add_mul]
  exact add_le_add h6 h7

/-- **`StR9` from `StR8` and `StP7`.** -/
theorem stR9_of (hB : NeedB7a d) (h7a : ∀ K : NoiseKernel d, StP7a K) (h7b : ∀ K : NoiseKernel d, StP7b K) (h8 : StR8 d) : StR9 d := by
  intro K
  obtain ⟨p₀, p₁, hp₀, hp₁, h8⟩ := h8 K
  obtain ⟨p₀a, p₁a, hp₀a, hp₁a, hA⟩ := PJoin.improved_event (h7a K)
  obtain ⟨p₀b, p₁b, hp₀b, hp₁b, hS⟩ := PJoin.start_event (h7b K)
  refine ⟨min p₀ (min p₀a p₀b), min p₁ (min p₁a p₁b), by positivity, by positivity, fun χ a b => ?_⟩
  obtain ⟨b₀, h8⟩ := h8 χ a b
  refine ⟨b₀, fun D β θ R hW wB Pw pw η hcal hcalib M p hp => ?_⟩
  obtain ⟨b₁, h8⟩ := h8 D β θ R (hW.mono (min_le_left _ _) (min_le_left _ _)) wB Pw pw η hcal hcalib (pinA d)
  obtain ⟨pS, MS, b₁a, hpS, -, hMS, -, hA⟩ := hA χ D a b β θ R (hW.mono ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨b₁b, -, hS⟩ := hS χ D a b β θ R (hW.mono ((min_le_right _ _).trans (min_le_right _ _)) ((min_le_right _ _).trans (min_le_right _ _)))
  set pp : ℝ := max (max b₁ (max b₁a b₁b)) 0 + 1 with hpp
  have hb : b₁ < pp ∧ b₁a < pp ∧ b₁b < pp ∧ 0 ≤ pp := by
    have h1 := le_max_left (max b₁ (max b₁a b₁b)) 0
    have h2 := le_max_right (max b₁ (max b₁a b₁b)) 0
    have h3 := le_max_left b₁ (max b₁a b₁b)
    have h4 := le_max_right b₁ (max b₁a b₁b)
    have h5 := le_max_left b₁a b₁b
    have h6 := le_max_right b₁a b₁b
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨w₀, hw⟩ := exists_wt (d := d) hb.2.2.2
  have hpen := PJoin.isPen_annulus (show IsBdyWeight (oband .round 0 1 (1 / 4) 4) w₀ pp (platA d) from hw)
  obtain ⟨C₁, -, hS⟩ := hS (pinA d) _ w₀ pp _ _ hpen hb.2.2.1
  set C₀ : ℝ := max C₁ 2 with hC₀
  have hC2 : 2 ≤ C₀ := le_max_right _ _
  set M' : ℝ := max M MS with hM'
  have hM1 : 1 ≤ M' := hMS.trans (le_max_right _ _)
  set p' : ℝ := min p pS with hp'
  have hp0 : 0 < p' := lt_min hp hpS
  obtain ⟨Φ₈, hΦ₈, hge, h8⟩ := h8 w₀ pp hb.1 hw M' p' C₀ hM1 hp0 (by linarith)
  obtain ⟨Ψa, hΨa, hA⟩ := hA (pinA d) C₀ (by linarith) _ w₀ pp _ _ hpen hb.2.1 (p' / 4) (by positivity)
  obtain ⟨Ψb, hΨb, hS⟩ := hS (p' / 4) (by positivity)
  obtain ⟨L, hL0, hL⟩ := chg_lip (b := b) hW.pos (Real.sqrt_nonneg _) (hB K χ D hW.fam)
  have hY : A1.InT fun x => Φ₈ (100 * x) := hΦ₈.comp (A1.InT.id.const_mul (by norm_num))
  have hX : A1.InT fun x => 2 * Φ₈ (100 * x) + 2 * (M' + 1) := (hY.const_mul (by norm_num)).add (A1.InT.const (by linarith))
  refine ⟨fun x => Ψa (2 * Φ₈ (100 * x) + 2 * (M' + 1)) + Ψb (2 * Φ₈ (100 * x) + 2 * (M' + 1)) + 2 * (L + 1) * Φ₈ (100 * x),
    ((hΨa.comp hX).add (hΨb.comp hX)).add (hY.const_mul (by linarith)), fun ε hε hε4 t ht s hs hts => ?_⟩
  -- the numbers for one `ε`
  have e1 : (1 : ℝ) ≤ 1 / ε := one_le_one_div hε (by linarith)
  set v : ℝ := ε / 100 with hv
  have hv0 : 0 < v := by positivity
  have hv1 : 1 / v = 100 * (1 / ε) := by rw [hv]; field_simp
  beta_reduce at hts
  rw [← hv1] at hts
  set Y : ℝ := Φ₈ (1 / v) with hYd
  have hvY : 1 / v ≤ Y := hge _ (by rw [hv1]; linarith)
  have hY1 : 1 ≤ Y := le_trans (by rw [hv1]; linarith) hvY
  have hY0 : 0 < Y := by linarith
  have hYv : 1 / Y ≤ v := by rw [div_le_iff₀ hY0]; rw [div_le_iff₀ hv0] at hvY; linarith
  set X : ℝ := 2 * Y + 2 * (M' + 1) with hXd
  have hX1 : 1 ≤ X := by linarith
  have pa := hΨa.pos hX1
  have pb := hΨb.pos hX1
  have pL : 0 < 2 * (L + 1) * Y := by positivity
  have ta : |t - s| ≤ 1 / Ψa X := hts.trans (one_div_le_one_div_of_le pa (by linarith))
  have tb : |t - s| ≤ 1 / Ψb X := hts.trans (one_div_le_one_div_of_le pb (by linarith))
  have tL : |t - s| ≤ 1 / (2 * (L + 1) * Y) := hts.trans (one_div_le_one_div_of_le pL (by linarith))
  have tY : |t - s| ≤ 1 / Y := tL.trans (one_div_le_one_div_of_le hY0 (by nlinarith))
  have hq : chg χ t - 1 / Y ≤ chg χ s - 1 / (2 * Y) := by
    have h1 := (abs_le.1 (hL t ht s hs)).2
    have h2 : (L + 1) * |t - s| ≤ 1 / (2 * Y) := by
      calc (L + 1) * |t - s| ≤ (L + 1) * (1 / (2 * (L + 1) * Y)) := by gcongr
        _ = _ := by field_simp
    have h3 : 1 / Y = 1 / (2 * Y) + 1 / (2 * Y) := by field_simp; norm_num
    nlinarith [abs_nonneg (t - s)]
  -- the class for `t` is regular for `s`
  have hreg : ∀ (g : Distr d) (x : Space d), x ∈ clsR (pinA d) g (chg χ t) (1 / Y) Y Y → (9 / 10 ≤ ‖x‖ ∧ ‖x‖ ≤ 21 / 10) ∧ RegPt (pinA d) (pinF (pinA d) g 0 1) (chg χ s) (1 / (2 * Y)) Y Y x := fun g x hx =>
    ⟨⟨hx.1, hx.2.1⟩, fun k hk => (hx.2.2 k hk).trans (by gcongr)⟩
  -- the event `𝓖(c)`
  let G : ℝ → Prop := fun c => ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (S : Setup K μ), Off μ (p' / 4) fun ω =>
      GTest (dz D t (S.h ω)) (dz D s (S.h ω)) w₀ (clsR (pinA d) (S.h ω) (chg χ t) (1 / Y) Y Y) c (1 / Y) (2 * (M' + 1))
  have hGmono : ∀ {c c' : ℝ}, c ≤ c' → G c → G c' := fun hc h _ _ _ S => (h _ _ S).mono fun ω hω => hω.mono Subset.rfl hc le_rfl le_rfl
  have he : 1 / X ≤ 1 / Y := one_div_le_one_div_of_le hY0 (by linarith)
  have hd : 1 / (1 / (2 * Y)) ≤ X := by rw [one_div_one_div]; linarith
  have hd0 : 0 < 1 / (2 * Y) := by positivity
  have hstart : G C₀ := hGmono (le_max_left C₁ 2) fun Ω _ μ S =>
    (hS X (1 / (2 * Y)) Y Y (2 * (M' + 1)) (1 / Y) hX1 hd0 ((div_le_one (by positivity)).2 (by linarith)) hd hY0.le hY0.le (by linarith) (by linarith) he t ht s hs tb S (fun ω => pinF (pinA d) (S.h ω) 0 1) (Or.inr rfl)).mono
      fun ω hω x hx y hy hcap => hω x (hreg _ x hx).1 y (hreg _ y hy).1 (hreg _ x hx).2 (hreg _ y hy).2 hcap
  have hH : ∀ c, 1 + 24 * v ≤ c → c ≤ C₀ → G c → HProb K D t s M' (c - 1 / Y) p' := fun c h1 h2 h => @h8 v hv0 (by rw [hv]; linarith) t ht s hs tY c h1 h2 fun {_} _ {_} S => h _ _ S
  have hY2 : 1 / Y = 1 / (2 * Y) + 1 / (2 * Y) := by field_simp; norm_num
  have hstep : ∀ c, 1 + 24 * v ≤ c → c ≤ C₀ → G c → G (c - 1 / (2 * Y)) := fun c h1 h2 h Ω _ μ S => by
    have h3 : HProb K D t s MS (c - 1 / Y) pS := HProb.mono (@hH c h1 h2 h) (le_max_right M MS) le_rfl (min_le_right p pS)
    have h4 := hA X (1 / (2 * Y)) (1 / (2 * Y)) Y Y (2 * (M' + 1)) (1 / Y) hX1 hd0 (by linarith) hd hd0 (by linarith) hd hY0.le hY0.le (by linarith) (by linarith) he t ht s hs ta
      (c - 1 / Y) (by linarith) (by linarith) @h3 S (fun ω => pinF (pinA d) (S.h ω) 0 1) (Or.inr rfl)
    refine h4.mono fun ω hω x hx y hy hcap => ?_
    have h5 := hω x (hreg _ x hx).1 y (hreg _ y hy).1 (hreg _ x hx).2 (hreg _ y hy).2 hcap
    rwa [show c - 1 / Y + 1 / (2 * Y) = c - 1 / (2 * Y) by rw [hY2]; ring] at h5
  have hend : ∀ c, c ≤ 1 + 24 * v → G c → HProb K D t s M (1 + ε) p := fun c hc h =>
    HProb.mono (@hH (1 + 24 * v) le_rfl (by linarith) (hGmono hc h)) (le_max_left _ _) (by linarith [show 0 < 1 / Y by positivity]) (min_le_left _ _)
  -- the induction
  by_contra hno
  have hall : ∀ n : ℕ, G (C₀ - n * (1 / (2 * Y))) := fun n => by
    induction n with
    | zero => simpa using hstart
    | succ n ih =>
      rcases le_or_gt (1 + 24 * v) (C₀ - n * (1 / (2 * Y))) with h | h
      · have := hstep _ h (by linarith [show 0 ≤ n * (1 / (2 * Y)) by positivity]) ih
        rwa [show C₀ - n * (1 / (2 * Y)) - 1 / (2 * Y) = C₀ - (n + 1 : ℕ) * (1 / (2 * Y)) by push_cast; ring] at this
      · exact absurd (@hend _ h.le ih) hno
  obtain ⟨n, hn⟩ := exists_nat_gt (C₀ / (1 / (2 * Y)))
  rw [div_lt_iff₀ hd0] at hn
  exact hno (@hend _ (by linarith) (hall n))

end ChargeContinuity.SkelR
