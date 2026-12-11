import PositiveQMetric.S05.FineShellDetection
import PositiveQMetric.S05.InverseTailNumerics
import PositiveQMetric.S05.Envelope

/-!
# The uniform inverse crossing tail (5.5)

SV-05.5, the first assertion of Lemma 5.2, paper text lines 1236–1250
(PDF p. 23): for each fixed annulus `A` and fixed `η > 0` there are
`C_A, c_A > 0` and `t_A ≥ 2` such that for all `n` and all `t ≥ t_A`,
`P[D_n(across A) < e^{-t} C_n] ≤ C_A exp(-c_A t² / log(t+2))`.

The proof splits at `ℓ = ⌈2 log₂(t+2)⌉ + ℓ_A`:
* if `ℓ ≤ n`, SV-05.4 and the envelope ratio (5.3) reduce the event to the
  bad-chain event or a downward deviation `≥ t/(2ξ)` of the coarse infimum;
* if `ℓ > n`, the positive density minimum on the annulus and the candidate
  `j = 0` of the envelope reduce it to a downward deviation of the infimum of
  `X_n` itself (this covers `n = 0`).
All deterministic losses are `O(ℓ+1) = O(log(t+2))`.

`inverse_tail_of_detection` is the abstract real-variable assembly;
`crossing_inverse_tail` instantiates it with the actual crossing distance,
low quantile and minimum envelope.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal

namespace PositiveQMetric

theorem rscale_eq_exp (n : ℕ) : rscale n = Real.exp (-(n : ℝ) * Real.log 2) := by
  rw [rscale, show -(n : ℝ) * Real.log 2 = n * (-Real.log 2) by ring, Real.exp_nat_mul,
    Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

/-- `a x - (b/2) x² ≤ a²/(2b)`. -/
theorem linear_sub_quadratic_le {a b x : ℝ} (hb : 0 < b) :
    a * x - b / 2 * x ^ 2 ≤ a ^ 2 / (2 * b) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (b * x - a)]

/-- Gaussian exponent comparison used for every depth `k ≤ ℓ`. -/
theorem tail_gauss_exponent {xi K K₁ t L k : ℝ} (hxi : 0 < xi) (hK : 0 < K)
    (hK₁ : 0 < K₁) (hL : 0 < L) (hk0 : 0 < k) (hk : k ≤ K₁ * L) :
    1 / (8 * xi ^ 2 * K * K₁) * t ^ 2 / L ≤ (t / (2 * xi)) ^ 2 / (2 * K * k) := by
  have e1 : 1 / (8 * xi ^ 2 * K * K₁) * t ^ 2 / L = t ^ 2 / (8 * xi ^ 2 * K * (K₁ * L)) := by
    field_simp
  have e2 : (t / (2 * xi)) ^ 2 / (2 * K * k) = t ^ 2 / (8 * xi ^ 2 * K * k) := by
    field_simp
    ring
  rw [e1, e2]
  apply div_le_div_of_nonneg_left (sq_nonneg t) (by positivity)
  exact mul_le_mul_of_nonneg_left hk (by positivity)

/-- The deterministic loss in the case `ℓ ≤ n`. -/
theorem tail_case_one_exponent {chi lg xi K ell t A Lc : ℝ} (hlg : 0 < lg) (hxi : 0 < xi)
    (hK : 0 < K) (hell : 0 ≤ ell) (hLc : 0 ≤ Lc)
    (hA : A = |1 - chi| * lg + |chi| * lg + xi * K + Lc) (hloss : A * (ell + 1) ≤ t / 2) :
    -t ≤ -ell * lg + chi * ell * lg + (xi * (-K * (ell + 1)) - t / 2) := by
  have h1 : (1 - chi) * (ell * lg) ≤ |1 - chi| * (ell * lg) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hell hlg.le)
  have h2 : 0 ≤ |1 - chi| * lg := mul_nonneg (abs_nonneg _) hlg.le
  have h3 : 0 ≤ (|chi| * lg + Lc) * (ell + 1) := by positivity
  subst hA
  linarith

/-- The deterministic loss in the case `n < ℓ`. -/
theorem tail_case_two_exponent {chi lg xi K ell n t A c0 w : ℝ} (hlg : 0 < lg)
    (hxi : 0 < xi) (hK : 0 < K) (hn : 0 ≤ n) (hnl : n ≤ ell) (hc0 : 0 < c0) (hw : 0 < w)
    (hA : A = |1 - chi| * lg + |chi| * lg + xi * K + |Real.log (c0 / w)|)
    (hloss : A * (ell + 1) ≤ t / 2) :
    -t + Real.log c0 + -chi * n * lg ≤ Real.log w + (xi * (-K * (n + 1)) - t / 2) := by
  have hl1 : Real.log c0 - Real.log w ≤ |Real.log (c0 / w)| * (ell + 1) := by
    rw [← Real.log_div hc0.ne' hw.ne']
    have h := le_abs_self (Real.log (c0 / w))
    have : 0 ≤ |Real.log (c0 / w)| * ell := mul_nonneg (abs_nonneg _) (hn.trans hnl)
    linarith
  have hl2 : -chi * n * lg ≤ |chi| * lg * (ell + 1) := by
    have h := mul_le_mul_of_nonneg_right (neg_le_abs chi) (mul_nonneg hn hlg.le)
    have h' : |chi| * (n * lg) ≤ |chi| * (lg * (ell + 1)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
    linarith
  have hl3 : xi * K * (n + 1) ≤ xi * K * (ell + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h0 : 0 ≤ |1 - chi| * lg * (ell + 1) := by
    have := hn.trans hnl
    positivity
  subst hA
  linarith

/-- The bad-chain exponent is absorbed in `exp(B₀ - c' t²/log(t+2))`. -/
theorem tail_badchain_exponent {dl a cA cA' t L E : ℝ} (hcA : 0 < cA) (hcA' : cA' ≤ cA / 2)
    (hcA'0 : 0 ≤ cA') (hL1 : 1 ≤ L) (ht : 0 ≤ t) (hdl : dl ≤ a * (t + 2))
    (hE : (t + 2) ^ 2 ≤ E) :
    dl - cA * E ≤ a ^ 2 / (2 * cA) + -cA' * t ^ 2 / L := by
  have hq := linear_sub_quadratic_le (a := a) (x := t + 2) hcA
  have hx2 : t ^ 2 / L ≤ (t + 2) ^ 2 :=
    (div_le_self (sq_nonneg t) hL1).trans (by nlinarith)
  have hcAle : cA' * (t ^ 2 / L) ≤ cA / 2 * (t + 2) ^ 2 :=
    mul_le_mul hcA' hx2 (div_nonneg (sq_nonneg t) (by linarith)) (by positivity)
  have h2l : cA * (t + 2) ^ 2 ≤ cA * E := mul_le_mul_of_nonneg_left hE hcA.le
  have he : -cA' * t ^ 2 / L = -(cA' * (t ^ 2 / L)) := by ring
  rw [he]
  linarith

/-- **SV-05.5, abstract form.** The uniform inverse tail from (i) fine-shell
detection at every `ℓ_A ≤ ℓ ≤ n`, (ii) the Gaussian lower tails of the coarse
and full-field infima (`CoarseInfimumTailInput`), (iii) the deterministic
density-minimum bound, and (iv) the envelope ratio and the candidate `j = 0`.
Here `chi` is the envelope exponent `χ_a - η`. -/
theorem inverse_tail_of_detection {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ} {V : Set (Space d)}
    (T : ℕ → Ω → ℝ) (c C : ℕ → ℝ) (hc : ∀ n, 0 < c n) (hC : ∀ n, 0 < C n)
    {chi xi w : ℝ} (hxi : 0 < xi) (hw : 0 < w)
    (hratio : ∀ k n : ℕ, k ≤ n → C n * Real.exp (chi * k * Real.log 2) ≤ C (n - k))
    (hCc : ∀ n, C n ≤ c n)
    (hC0 : ∀ n : ℕ, C n ≤ c 0 * Real.exp (-chi * n * Real.log 2))
    (X : ℕ → Ω → C(Space d, ℝ)) (G : ℕ → ℕ → Ω → C(Space d, ℝ))
    (hcoarse : CoarseInfimumTailInput P X G V)
    (hdensity : ∀ n ω, ∀ m : ℝ, (∀ x ∈ V, m ≤ X n ω x) → w * Real.exp (xi * m) ≤ T n ω)
    {CA cA : ℝ} (hCA : 0 < CA) (hcA : 0 < cA) {ellA : ℕ}
    (hdet : ∀ ell n : ℕ, ellA ≤ ell → ell ≤ n → ∃ E : Set Ω,
      P.real Eᶜ ≤ CA * Real.exp ((d : ℝ) * ell * Real.log 2 - cA * (2 : ℝ) ^ ell) ∧
      ∀ ω ∈ E, ∀ m : ℝ, (∀ x ∈ V, m ≤ G ell n ω x) →
        rscale ell * c (n - ell) * Real.exp (xi * m) ≤ T n ω) :
    ∃ CA' : ℝ, 0 < CA' ∧ ∃ cA' : ℝ, 0 < cA' ∧ ∃ tA : ℝ, 2 ≤ tA ∧
      ∀ n : ℕ, ∀ t : ℝ, tA ≤ t →
        P.real {ω | T n ω < Real.exp (-t) * C n} ≤
          CA' * Real.exp (-cA' * t ^ 2 / Real.log (t + 2)) := by
  obtain ⟨K, hK, hGtail, hXtail⟩ := hcoarse
  obtain ⟨K₁, hK₁, t₀, ht₀, hsplitb⟩ := logarithmic_split_bounds ellA
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨Acoef, hAcoef⟩ : ∃ A : ℝ, A = |1 - chi| * Real.log 2 + |chi| * Real.log 2 +
      xi * K + |Real.log (c 0 / w)| := ⟨_, rfl⟩
  have hA0 : 0 ≤ Acoef := by rw [hAcoef]; positivity
  obtain ⟨t₁, ht₁, hloss⟩ := logarithmic_split_loss_small ellA Acoef
    (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (d : ℝ) * Real.log 2 * K₁ := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  obtain ⟨c₂, hc₂⟩ : ∃ c : ℝ, c = 1 / (8 * xi ^ 2 * K * K₁) := ⟨_, rfl⟩
  have hc₂pos : 0 < c₂ := by rw [hc₂]; positivity
  obtain ⟨cA', hcA'⟩ : ∃ c : ℝ, c = min c₂ (cA / 2) := ⟨_, rfl⟩
  have hcA'pos : 0 < cA' := by rw [hcA']; exact lt_min hc₂pos (by positivity)
  have hcA'1 : cA' ≤ c₂ := by rw [hcA']; exact min_le_left _ _
  have hcA'2 : cA' ≤ cA / 2 := by rw [hcA']; exact min_le_right _ _
  refine ⟨CA * Real.exp (a ^ 2 / (2 * cA)) + 2, by positivity, cA', hcA'pos, max t₀ t₁,
    ht₀.trans (le_max_left _ _), fun n t ht => ?_⟩
  have ht0 : t₀ ≤ t := (le_max_left _ _).trans ht
  have ht1 : t₁ ≤ t := (le_max_right _ _).trans ht
  have ht2 : 2 ≤ t := ht₀.trans ht0
  obtain ⟨hℓ1, hℓ2⟩ := hsplitb t ht0
  have hℓloss : Acoef * (((⌈2 * (Real.log (t + 2) / Real.log 2)⌉₊ + ellA : ℕ) : ℝ) + 1) ≤
      t / 2 := by
    have h := hloss t ht1
    dsimp only at h
    rw [abs_of_nonneg hA0] at h
    linarith
  generalize hell : ⌈2 * (Real.log (t + 2) / Real.log 2)⌉₊ + ellA = ell at hℓ1 hℓ2 hℓloss
  have hellA : ellA ≤ ell := by rw [← hell]; omega
  have hlogt : 1 ≤ Real.log (t + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hlogpos : 0 < Real.log (t + 2) := lt_of_lt_of_le one_pos hlogt
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = t / (2 * xi) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hxiu : xi * u = t / 2 := by rw [hu]; field_simp
  set e := Real.exp (-cA' * t ^ 2 / Real.log (t + 2)) with he
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  -- the Gaussian bound for any depth `k ≤ ell`
  have hgauss : ∀ k : ℕ, k ≤ ell →
      2 * Real.exp (-u ^ 2 / (2 * K * ((k : ℝ) + 1))) ≤ 2 * e := by
    intro k hk
    have hkℓ : (k : ℝ) + 1 ≤ (ell : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
    have h1 : cA' * t ^ 2 / Real.log (t + 2) ≤ c₂ * t ^ 2 / Real.log (t + 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcA'1 (sq_nonneg t)) hlogpos.le
    have h2 := tail_gauss_exponent (t := t) hxi hK hK₁ hlogpos (by positivity : (0 : ℝ) < k + 1)
      (hkℓ.trans hℓ1)
    rw [← hc₂, ← hu] at h2
    have e1 : -u ^ 2 / (2 * K * ((k : ℝ) + 1)) = -(u ^ 2 / (2 * K * ((k : ℝ) + 1))) := by ring
    have e2 : -cA' * t ^ 2 / Real.log (t + 2) = -(cA' * t ^ 2 / Real.log (t + 2)) := by ring
    rw [e1, e2]
    exact neg_le_neg (h1.trans h2)
  rcases le_or_gt ell n with hln | hnl
  · -- ℓ ≤ n: detection plus the coarse infimum
    obtain ⟨E, hEP, hEgood⟩ := hdet ell n hellA hln
    have hsub : {ω | T n ω < Real.exp (-t) * C n} ⊆
        Eᶜ ∪ {ω | ∃ x ∈ V, G ell n ω x < -K * ((ell : ℝ) + 1) - u} := by
      intro ω hω
      by_contra hno
      simp only [mem_union, mem_compl_iff, not_or, not_not, mem_ofPred_eq, not_exists,
        not_and, not_lt] at hno
      obtain ⟨hωE, hG⟩ := hno
      have hT := hEgood ω hωE _ (fun x hx => hG x hx)
      have hcl : C n * Real.exp (chi * ell * Real.log 2) ≤ c (n - ell) :=
        (hratio ell n hln).trans (hCc _)
      have e1 : C n * Real.exp (-(ell : ℝ) * Real.log 2 + chi * ell * Real.log 2 +
            xi * (-K * ((ell : ℝ) + 1) - u)) ≤
          rscale ell * c (n - ell) * Real.exp (xi * (-K * ((ell : ℝ) + 1) - u)) := by
        rw [rscale_eq_exp, Real.exp_add, Real.exp_add]
        have := mul_le_mul_of_nonneg_left hcl (Real.exp_pos (-(ell : ℝ) * Real.log 2)).le
        have h0 := (Real.exp_pos (xi * (-K * ((ell : ℝ) + 1) - u))).le
        calc C n * (Real.exp (-(ell : ℝ) * Real.log 2) * Real.exp (chi * ell * Real.log 2) *
              Real.exp (xi * (-K * ((ell : ℝ) + 1) - u)))
            = Real.exp (-(ell : ℝ) * Real.log 2) * (C n * Real.exp (chi * ell * Real.log 2)) *
              Real.exp (xi * (-K * ((ell : ℝ) + 1) - u)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right this h0
      have e3 : Real.exp (-t) * C n ≤ C n * Real.exp (-(ell : ℝ) * Real.log 2 +
          chi * ell * Real.log 2 + xi * (-K * ((ell : ℝ) + 1) - u)) := by
        rw [mul_comm]
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (hC n).le
        rw [mul_sub, hxiu]
        exact tail_case_one_exponent hlog2 hxi hK (Nat.cast_nonneg ell) (abs_nonneg _)
          hAcoef hℓloss
      exact lt_irrefl _ (lt_of_lt_of_le hω (e3.trans (e1.trans hT)))
    have hG := hGtail ell n hln u hu0
    have hbad : CA * Real.exp ((d : ℝ) * ell * Real.log 2 - cA * (2 : ℝ) ^ ell) ≤
        CA * Real.exp (a ^ 2 / (2 * cA)) * e := by
      rw [he, mul_assoc CA, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hCA.le
      have hdl : (d : ℝ) * ell * Real.log 2 ≤ a * (t + 2) := by
        have h1 : (d : ℝ) * ell * Real.log 2 ≤ (d : ℝ) * Real.log 2 * ((ell : ℝ) + 1) := by
          have : (0 : ℝ) ≤ d * Real.log 2 := by positivity
          nlinarith
        have h2 : (d : ℝ) * Real.log 2 * ((ell : ℝ) + 1) ≤ a * Real.log (t + 2) := by
          rw [ha]
          have h0 : (0 : ℝ) ≤ d * Real.log 2 := by positivity
          have := mul_le_mul_of_nonneg_left hℓ1 h0
          linarith
        have h3 : Real.log (t + 2) ≤ t + 2 := by
          have := Real.log_le_sub_one_of_pos (show 0 < t + 2 by linarith)
          linarith
        have h4 : a * Real.log (t + 2) ≤ a * (t + 2) := mul_le_mul_of_nonneg_left h3 ha0
        linarith
      exact tail_badchain_exponent hcA hcA'2 hcA'pos.le hlogt (by linarith) hdl hℓ2
    calc P.real {ω | T n ω < Real.exp (-t) * C n}
        ≤ P.real (Eᶜ ∪ {ω | ∃ x ∈ V, G ell n ω x < -K * ((ell : ℝ) + 1) - u}) :=
          measureReal_mono hsub
      _ ≤ P.real Eᶜ + P.real {ω | ∃ x ∈ V, G ell n ω x < -K * ((ell : ℝ) + 1) - u} :=
          measureReal_union_le _ _
      _ ≤ CA * Real.exp (a ^ 2 / (2 * cA)) * e + 2 * e :=
        add_le_add (hEP.trans hbad) (hG.trans (hgauss ell le_rfl))
      _ = _ := by ring
  · -- ℓ > n: the positive density minimum and the candidate `j = 0`
    have hsub : {ω | T n ω < Real.exp (-t) * C n} ⊆
        {ω | ∃ x ∈ V, X n ω x < -K * ((n : ℝ) + 1) - u} := by
      intro ω hω
      by_contra hno
      simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at hno
      have hT := hdensity n ω _ (fun x hx => hno x hx)
      have hkey : Real.exp (-t) * C n ≤ w * Real.exp (xi * (-K * ((n : ℝ) + 1) - u)) := by
        have h1 : Real.exp (-t) * C n ≤
            Real.exp (-t) * (c 0 * Real.exp (-chi * n * Real.log 2)) :=
          mul_le_mul_of_nonneg_left (hC0 n) (Real.exp_pos _).le
        have h2 : Real.exp (-t) * (c 0 * Real.exp (-chi * n * Real.log 2)) =
            Real.exp (-t + Real.log (c 0) + -chi * n * Real.log 2) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log (hc 0)]; ring
        have h3 : w * Real.exp (xi * (-K * ((n : ℝ) + 1) - u)) =
            Real.exp (Real.log w + xi * (-K * ((n : ℝ) + 1) - u)) := by
          rw [Real.exp_add, Real.exp_log hw]
        rw [h3]
        refine h1.trans (h2 ▸ Real.exp_le_exp.mpr ?_)
        rw [mul_sub, hxiu]
        exact tail_case_two_exponent hlog2 hxi hK (Nat.cast_nonneg n)
          (show (n : ℝ) ≤ ell by exact_mod_cast hnl.le) (hc 0) hw hAcoef hℓloss
      exact lt_irrefl _ (lt_of_lt_of_le hω (hkey.trans hT))
    calc P.real {ω | T n ω < Real.exp (-t) * C n}
        ≤ P.real {ω | ∃ x ∈ V, X n ω x < -K * ((n : ℝ) + 1) - u} := measureReal_mono hsub
      _ ≤ 2 * Real.exp (-u ^ 2 / (2 * K * ((n : ℝ) + 1))) := hXtail n u hu0
      _ ≤ 2 * e := hgauss n hnl.le
      _ ≤ _ := by
        have : 0 ≤ CA * Real.exp (a ^ 2 / (2 * cA)) * e := by positivity
        linarith

end PositiveQMetric

#print axioms PositiveQMetric.inverse_tail_of_detection
