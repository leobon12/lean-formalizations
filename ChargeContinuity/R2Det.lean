import ChargeContinuity.R2Unit
import ChargeContinuity.R2Cover
import ChargeContinuity.R2Bins

/-!
# `StR2`, one realization

`supS_of`: a visited good level gives a supplied site with a label. `det`: the supply (7.4): the crossing of `1.4 ≤ |x| ≤ 1.6` costs at least `c₀`, each of its points is in the span of a supplied site of one of the bins, a span is at most `2A₀u`; so one bin has `|𝒩| u ≥ c₀/(2A₀C(1+n)²)`.
-/

set_option autoImplicit false
noncomputable section
open Set PositiveQMetric StrongConfluence
open NonposCharge (intDist weylMet)
open StrongConfluence.Tkt (Reg)
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.R2
variable {d : ℕ}

/-- **the good level `i` at the point `x`**: the conclusions of `StD6` and `StQ10` at `(z_i(x), r_i)`; `uM`, `uN` are the two units -/
structure Lev (M N : ExtMetric (Space d)) (t s : ℝ) (𝓛 : Finset (Space d → ℝ)) (F : Fix) (w A B₁ v bv : ℝ) (n i : ℕ) (x : Space d) (uM uN : ℝ) : Prop where
  ge : n ≤ i
  le : i ≤ 2 * n
  two : TwoEnt M N t s 𝓛 (ctr w A n i x) (Skel.rad A i) uM uN F.A₀ F.g₀ bv v
  low : (2 : ℝ) ^ (-(B₁ * n)) ≤ uM
  ratio : uN ≤ (1 + v) * uM
  cross : ENNReal.ofReal (F.a₀ * uM) ≤ armCost .round M (ctr w A n i x) (Skel.rad A i) (1 / 2) 1
  span : ∀ (γ : ℝ → Space d) (ℓ : ℝ → ℝ) (s₀ s₁ : ℝ), IsSpanRun M w A 1 1 n i x γ ℓ s₀ s₁ → rspan γ ℓ s₀ s₁ (Metric.closedBall (ctr w A n i x) (5 * Skel.rad A i)) ≤ F.A₀ * uM

/-- the Weyl rule for the changes in the shell -/
def ShellWeyl (𝔇 : C(Space d, ℝ) → ExtMetric (Space d)) (t : ℝ) : Prop := ∀ F : C(Space d, ℝ), OffShell F → 𝔇 F = weylMet (𝔇 0) fun x => Real.exp (t * F x)

section
variable {𝔇 𝔈 : C(Space d, ℝ) → ExtMetric (Space d)} {t s w A B₁ v bv pw : ℝ} {𝓛q : Finset (Space d → ℝ)} {F : Fix} {w₀ : Space d → ℝ} {n i : ℕ} {uM uN : ℝ} {P : ℝ → Space d} {u₁ u₂ : ℝ}

theorem supS_of (hM : Reg (𝔇 0)) (hE : Reg (𝔈 0)) (hDw : ShellWeyl 𝔇 t) (hEw : ShellWeyl 𝔈 s) (hw₀ : IsBdyWeight (annA d) w₀ pw (platA d)) (hw : 0 < w) (hw' : d * w ≤ 1 / 1000) (hA : 2 ≤ A) (hn : 24 ≤ n) (hU : 1 ≤ F.U₀) (hUn : F.U₀ ≤ Real.exp (1 * n)) (hA₀ : 1 ≤ F.A₀) (hg₀ : 0 < F.g₀)
    (hv : 0 < v) (hv1 : v < 1 / 100) (hc : ∀ f ∈ 𝓛q, Continuous f) (hsupp : ∀ f ∈ 𝓛q, ∀ x, f x ≠ 0 → ‖x‖ < 1) (hP : IsMin (𝔇 0) w₀ (annA d) P u₁ u₂) (hcol : Collars (P u₁) (P u₂)) (hcost : wlen (𝔇 0) w₀ P u₁ u₂ ≤ ENNReal.ofReal F.U₀)
    {τ : ℝ} (hτ : τ ∈ Icc u₁ u₂) (hx : 14 / 10 ≤ ‖P τ‖ ∧ ‖P τ‖ ≤ 16 / 10) (h : Lev (𝔇 0) (𝔈 0) t s 𝓛q F w A B₁ v bv n i (P τ) uM uN) {u : ℝ} (hu : u ≤ uM) (hu' : uM < 2 * u) :
    Shl (ctr w A n i (P τ)) ∧ ‖ctr w A n i (P τ) - P τ‖ ≤ Skel.rad A i / 1000 ∧ ∃ f : C(Space d, ℝ), ⇑f ∈ 𝓛q ∧ IsSup 𝔇 𝔈 w₀ F v bv (Skel.rho A n) (Skel.rad A i) u P u₁ u₂ (ctr w A n i (P τ)) f := by
  have hA0 : 0 < A := by linarith
  have hr := Skel.rad_pos hA0 i
  have hr1 := rad_split hA (k := 0) (j := i) (m := 12) (by have := h.ge; omega)
  rw [rad_zero] at hr1
  have hnear := ctr_near hw hw' hA h.le (P τ)
  set z := ctr w A n i (P τ) with hz
  have huM : 0 < uM := lt_of_lt_of_le (by positivity) h.low
  have hshl : 139 / 100 ≤ ‖z‖ ∧ ‖z‖ ≤ 161 / 100 := by
    have e3 := norm_sub_norm_le z (P τ)
    have e4 := norm_sub_norm_le (P τ) z
    rw [norm_sub_rev] at e4
    constructor <;> linarith [hx.1, hx.2]
  have hρ := rho_small hA hn
  obtain ⟨f1, f2⟩ := far_ends hcol hshl
  have hsite : IsSite 𝔇 w₀ F.U₀ F.A₀ F.a₀ (Skel.rho A n) uM z (Skel.rad A i) := by
    refine ⟨hshl, h.cross, fun f h1 h2 Q a b hQ ha hb hcQ => ?_⟩
    rw [hDw f h2] at hQ hcQ ⊢
    exact site_span hM (by fun_prop) (fun _ => Real.exp_pos _) hw₀ hw hw' hA hn h.ge h.le hshl (by linarith) hUn (fun y hy hy' => by rw [h1 y hy hy', mul_zero, Real.exp_zero]) h.span hQ ha hb hcQ
  have hspan := hsite.span 0 (fun _ _ _ => rfl) offShell_zero P u₁ u₂ hP (by linarith) (by linarith) hcost
  have hhit : (visits P u₁ u₂ (Metric.closedBall z (Skel.rad A i / 1000))).Nonempty := ⟨τ, hτ, by rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hnear⟩
  have hins : insR z (Skel.rad A i) ⊆ platA d := fun y hy => by
    have hy2 : ‖y - z‖ < Skel.rad A i * 12 := hy.2
    have e3 := norm_sub_norm_le y z
    have e4 := norm_sub_norm_le z y
    rw [norm_sub_rev] at e4
    exact mem_platA.2 ⟨by linarith [hshl.1], by linarith [hshl.2]⟩
  obtain ⟨f, hf, hl⟩ := labS_of hM hE hDw hEw hr (by linarith) hshl hv hv1 hg₀.le (by linarith) huM h.ratio hc hsupp h.two (isQGeo_plateau hM hw₀ hP hins) (by linarith) (by linarith) hspan hhit
  exact ⟨hshl, hnear, f, hf, uM, hu, hu', hsite, hhit, hl⟩

/-- the span of a supplied site -/
theorem spn_of_supS (hA₀ : 0 ≤ F.A₀) (hA : 2 ≤ A) (hn : 24 ≤ n) (hP : IsMin (𝔇 0) w₀ (annA d) P u₁ u₂) (hcol : Collars (P u₁) (P u₂)) (hcost : wlen (𝔇 0) w₀ P u₁ u₂ ≤ ENNReal.ofReal F.U₀) {r u : ℝ} {z : Space d} {f : C(Space d, ℝ)}
    (h : IsSup 𝔇 𝔈 w₀ F v bv (Skel.rho A n) r u P u₁ u₂ z f) : spn (𝔇 0) P u₁ u₂ (Metric.closedBall z (5 * r)) ≤ ENNReal.ofReal (2 * F.A₀ * u) := by
  obtain ⟨σ, -, h1, h2, -⟩ := h
  obtain ⟨f1, f2⟩ := far_ends hcol h2.shell
  have hρ := rho_small hA hn
  refine (h2.span 0 (fun _ _ _ => rfl) offShell_zero P u₁ u₂ hP (by linarith) (by linarith) hcost).trans (ENNReal.ofReal_le_ofReal ?_)
  nlinarith

/-- **The supply (7.4)** -/
theorem det (hM : Reg (𝔇 0)) (hE : Reg (𝔈 0)) (hDw : ShellWeyl 𝔇 t) (hEw : ShellWeyl 𝔈 s) (hw₀ : IsBdyWeight (annA d) w₀ pw (platA d)) (hw : 0 < w) (hw' : d * w ≤ 1 / 1000) (hA : 2 ≤ A) (hn : 24 ≤ n) (hU : 1 ≤ F.U₀) (hUn : F.U₀ ≤ Real.exp (1 * n)) (hA₀ : 1 ≤ F.A₀) (ha₀ : 0 < F.a₀) (hg₀ : 0 < F.g₀)
    (hv : 0 < v) (hv1 : v < 1 / 100) (hc : ∀ f ∈ 𝓛q, Continuous f) (hsupp : ∀ f ∈ 𝓛q, ∀ x, f x ≠ 0 → ‖x‖ < 1) {𝓛 : Finset C(Space d, ℝ)} (h𝓛 : ∀ f : C(Space d, ℝ), ⇑f ∈ 𝓛q → f ∈ 𝓛)
    {c₀ c₁ θ : ℝ} (hc₀ : 0 < c₀) (hlow : ∀ x ∈ Metric.closedBall (0 : Space d) 2, ∀ y ∈ Metric.closedBall (0 : Space d) 2, 1 / 5 ≤ ‖x - y‖ → ENNReal.ofReal c₀ ≤ 𝔇 0 (x, y))
    (hthr : ∀ i, n ≤ i → (20 * Skel.rad A i) ^ c₁ * F.U₀ / F.a₀ ≤ (2 : ℝ) ^ (-(θ * n)))
    (h4 : ∀ x ∈ Metric.closedBall (0 : Space d) 2, ∀ i, n ≤ i → ∀ (γ : ℝ → Space d) (ℓ : ℝ → ℝ) (s₀ s₁ : ℝ), IsRun (𝔇 0) (Metric.ball x (1 / 10)) (Metric.ball x (1 / 10)) 1 γ ℓ s₀ s₁ → 1 / 10 ≤ ‖γ s₀ - x‖ → 1 / 10 ≤ ‖γ s₁ - x‖ →
      rspan γ ℓ s₀ s₁ (Metric.closedBall x (2 * Skel.rad A i)) ≤ (2 * Skel.rad A i / (1 / 10)) ^ c₁ * rspan γ ℓ s₀ s₁ (Metric.closedBall x (1 / 10)))
    (h6 : ∀ x ∈ Metric.closedBall (0 : Space d) 2, ∃ (i : ℕ) (uM uN : ℝ), Lev (𝔇 0) (𝔈 0) t s 𝓛q F w A B₁ v bv n i x uM uN)
    {nb : ℕ} {ib : Fin nb → ℕ} {u : Fin nb → ℝ} {cen : Fin nb → Finset (Space d)} {Cb : ℝ} (hnb : (nb : ℝ) ≤ Cb * (1 + n) ^ 2) (hu : ∀ j, 0 < u j)
    (hbin : ∀ (i₀ : ℕ) (m : Fin d → ℤ) (s : ℝ), n ≤ i₀ → i₀ ≤ 2 * n → Shl (P2.lpt w A m i₀) → (2 : ℝ) ^ (-(B₁ * n)) ≤ s → s ≤ (2 : ℝ) ^ (-(θ * n)) → ∃ j, ib j = i₀ ∧ u j ≤ s ∧ s < 2 * u j ∧ P2.lpt w A m i₀ ∈ cen j)
    (hP : IsMin (𝔇 0) w₀ (annA d) P u₁ u₂) (hcol : Collars (P u₁) (P u₂)) (hcost : wlen (𝔇 0) w₀ P u₁ u₂ ≤ ENNReal.ofReal F.U₀) :
    ∃ (j : Fin nb) (𝒩 : Finset (Space d)), 𝒩 ⊆ cen j ∧ c₀ / (Cb * (1 + n) ^ 2) ≤ 𝒩.card * (2 * F.A₀ * u j) ∧ ∀ z ∈ 𝒩, ∃ f ∈ 𝓛, IsSup 𝔇 𝔈 w₀ F v bv (Skel.rho A n) (Skel.rad A (ib j)) (u j) P u₁ u₂ z f := by
  classical
  have hA0 : 0 < A := by linarith
  have hcont : ContinuousOn P (Icc u₁ u₂) := NonposCharge.Proofs.isCurve_continuousOn hM hP.curve
  have c1 := abs_le.1 hcol.1
  have c2 := abs_le.1 hcol.2
  obtain ⟨α, β, a1, a2, a3, a4, a5, a6, -⟩ := A7.exists_arm (f := fun x : Space d => ‖x‖) continuous_norm hcont hP.curve.1 (p := 14 / 10) (q := 16 / 10) (by norm_num) (by linarith) (by linarith)
  have hin : ∀ τ ∈ Icc α β, 14 / 10 ≤ ‖P τ‖ ∧ ‖P τ‖ ≤ 16 / 10 := fun τ hτ => by
    rcases hτ.1.eq_or_lt with rfl | g1
    · exact ⟨a4.ge, by rw [a4]; norm_num⟩
    rcases hτ.2.eq_or_lt with rfl | g2
    · exact ⟨by rw [a5]; norm_num, a5.le⟩
    · exact ⟨(a6 τ ⟨g1, g2⟩).1.le, (a6 τ ⟨g1, g2⟩).2.le⟩
  have hin2 : ∀ τ ∈ Icc α β, P τ ∈ Metric.closedBall (0 : Space d) 2 := fun τ hτ => mem_closedBall_zero_iff.2 (by linarith [(hin τ hτ).2])
  have hlen : ENNReal.ofReal c₀ ≤ (𝔇 0).len P α β := by
    refine (hlow _ (hin2 α (left_mem_Icc.2 a2.le)) _ (hin2 β (right_mem_Icc.2 a2.le)) ?_).trans ((𝔇 0).le_len P a2.le)
    have := norm_sub_norm_le (P β) (P α)
    rw [norm_sub_rev] at this
    linarith
  obtain ⟨j, hj⟩ := exists_bin hP.toIsPath a1 a2.le a3 (r := fun j => 5 * Skel.rad A (ib j)) (l := fun j => 2 * F.A₀ * u j)
    (fun j => (cen j).filter fun z => ∃ f ∈ 𝓛, IsSup 𝔇 𝔈 w₀ F v bv (Skel.rho A n) (Skel.rad A (ib j)) (u j) P u₁ u₂ z f) hc₀ hnb (fun j => by have := hu j; positivity) hlen
    (fun j z hz => by
      obtain ⟨f, -, hf⟩ := (Finset.mem_filter.1 hz).2
      exact spn_of_supS (by linarith) hA hn hP hcol hcost hf)
    (fun τ hτ => by
      have hτ' : τ ∈ Icc u₁ u₂ := ⟨a1.trans hτ.1, hτ.2.trans a3⟩
      obtain ⟨i, uM, uN, hL⟩ := h6 (P τ) (hin2 τ hτ)
      have hr := Skel.rad_pos hA0 i
      have hr1 := rad_split hA (k := 0) (j := i) (m := 12) (by have := hL.ge; omega)
      rw [rad_zero] at hr1
      have hnear := ctr_near hw hw' hA hL.le (P τ)
      have h7 := unit_small hM hw₀ hP hcol (by linarith) hcost hτ' (hin τ hτ) hr (by linarith) hnear hL.cross (h4 _ (hin2 τ hτ) i hL.ge)
      have h8 : uM ≤ (2 : ℝ) ^ (-(θ * n)) := le_trans (by rwa [le_div_iff₀ ha₀, mul_comm]) (hthr i hL.ge)
      obtain ⟨m, hm⟩ := P2.site_eq_lpt w A ((2 * n : ℕ) : ℤ) (i : ℤ) (P τ)
      have hm' : ctr w A n i (P τ) = P2.lpt w A m i := hm
      have huM : 0 < uM := lt_of_lt_of_le (by positivity) hL.low
      have hs := (supS_of hM hE hDw hEw hw₀ hw hw' hA hn hU hUn hA₀ hg₀ hv hv1 hc hsupp hP hcol hcost hτ' (hin τ hτ) hL (u := uM) le_rfl (by linarith)).1
      rw [hm'] at hs
      obtain ⟨j, rfl, g2, g3, g4⟩ := hbin i m uM hL.ge hL.le hs hL.low h8
      obtain ⟨-, -, f, hf, hsup⟩ := supS_of hM hE hDw hEw hw₀ hw hw' hA hn hU hUn hA₀ hg₀ hv hv1 hc hsupp hP hcol hcost hτ' (hin τ hτ) hL g2 g3
      refine ⟨j, _, Finset.mem_filter.2 ⟨g4, f, h𝓛 f hf, hm' ▸ hsup⟩, ?_⟩
      rw [← hm', Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      linarith)
  exact ⟨j, _, Finset.filter_subset _ _, hj, fun z hz => (Finset.mem_filter.1 hz).2⟩

end

end ChargeContinuity.R2
