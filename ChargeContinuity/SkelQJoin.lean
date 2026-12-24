import ChargeContinuity.SkelQNum

/-!
# From `StQ1`–`StQ9` to `StQ10`

`q10u_of`: the statement `StQ10u` (Proposition 6.1 on the unit scale) follows from `StQ1`, `StQ2a`, `StQ2b`, `StQ3`, `StQ4`, `StQ5a`, `StQ5b`, `StQ5c`, `StQ6`, `StQ7`, `StQ8`, `StQ9`.
Eight events of probability `≥ 1 - p'/8`: `StQ1`, `Q2b`(b), `StQ4`, `Q5b`(a), (b), (c), `StQ8`, `StQ9`. `join_det` is the deterministic part, on the intersection.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist intSetDist)
open scoped Distributions ENNReal NNReal RealInnerProductSpace

namespace ChargeContinuity.Skel
open A1 (InT)

variable {d : ℕ}

/-- requirement (a), (b) on `B` from `Q5b`(a): `B ≥ 3 A₀ F`, if a displacement `≥ 1/Y` costs `≥ 1/F` -/
theorem barr_of {M : ExtMetric (Space d)} {A₀ B F Y η : ℝ} (hη : Y⁻¹ ≤ η) (hF : 0 < F) (hA : 0 ≤ A₀) (hB : 3 * A₀ * F ≤ B)
    (h : ∀ (π : ℝ → Space d) (α β : ℝ), IsPath M π α β → MapsTo π (Icc α β) (cband .round 0 1 (1 / 20) 2) → Y⁻¹ ≤ dist (π α) (π β) → ENNReal.ofReal F⁻¹ ≤ M.len π α β) : Barr M A₀ B η := fun π α β h1 h2 h3 => by
  refine le_trans ?_ (mul_le_mul_right (h π α β h1 h2 (hη.trans h3)) _)
  rw [← ENNReal.ofReal_mul (le_trans (by positivity) hB)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← div_eq_mul_inv, le_div_iff₀ hF]
  exact hB

/-- The derivatives of the ideal shift `t⁻¹ log m` -/
theorem ideal_shift {m : Space d → ℝ} {t a Z : ℝ} {n : ℕ} (ha : 0 < a) (hat : a ≤ t) (hm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) m) (h0 : ∀ z, 0 < m z)
    (h : ∀ j ≤ n, ∀ z, ‖iteratedFDeriv ℝ j (fun y => Real.log (m y)) z‖ ≤ Z) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => t⁻¹ * Real.log (m z)) ∧ ∀ j ≤ n, ∀ z, ‖iteratedFDeriv ℝ j (fun z => t⁻¹ * Real.log (m z)) z‖ ≤ a⁻¹ * Z := by
  have hl : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z => Real.log (m z) := hm.log fun z => (h0 z).ne'
  refine ⟨contDiff_const.mul hl, fun j hj z => ?_⟩
  have hle : (j : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have h1 := iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (i := j) (x := z) (a := t⁻¹) (hl.of_le hle).contDiffAt
  simp only [smul_eq_mul] at h1
  have ht : 0 < t := ha.trans_le hat
  rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
  exact mul_le_mul (inv_anti₀ ha hat) (h j hj z) (norm_nonneg _) (inv_nonneg.2 ha.le)

/-- **The package on the intersection of the events of `StQ1`, `Q2b`(b), `StQ4`, `Q5b`.** The hypotheses are the conclusions of these steps with the data `Λ₀`, `Λ`, `T`, `Fb`, `Fc ≤ R`. -/
theorem pkg_of {M N : ExtMetric (Space d)} {rg : ℝ → Space d → Prop} (hrg : ∀ {l l' : ℝ} {x : Space d}, 1 ≤ l → l ≤ l' → rg l x → rg l' x) {wB : Space d → ℝ} {n : QNum} (hn : n.Ok) {𝓕 : Finset (Space d × Space d)} {Λ₀ X5 X6 Fb Fc : ℝ}
    (hF : ∀ e ∈ 𝓕, ‖e.1‖ = 1 ∧ ‖e.2‖ = 1 ∧ ⟪e.1, e.2⟫ = 0)
    (hF' : ∀ x y : Space d, ‖x‖ = 1 → ‖y‖ = 1 → n.a₁ ≤ ‖x - y‖ → ∃ e ∈ 𝓕, ∃ a c : ℝ, n.a₁ / 2 ≤ a ∧ 0 ≤ c ∧ ‖x - (-a • e.1 + c • e.2)‖ ≤ n.a₁ / 500 ∧ ‖y - (a • e.1 + c • e.2)‖ ≤ n.a₁ / 500)
    (hρ : n.ρ ≤ n.a₁ / 100) (hΛ₀ : 1 ≤ Λ₀) (hR0 : Λ₀ ≤ n.R) (hRΛ : n.Λ ≤ n.R) (hRT : n.T ≤ n.R) (hRb : Fb ≤ n.R) (hRc : Fc ≤ n.R) (hT5 : n.T ≤ X5) (hh5 : X5⁻¹ ≤ n.h) (hFb : 1 ≤ Fb) (hw : n.w₀ = Fb⁻¹)
    (hb6 : Fb ≤ X6) (hA6 : n.A₀ ≤ X6) (hl6 : X6⁻¹ ≤ n.lam' / 2) (hB6 : 2 * n.B ≤ X6) (hc6 : X6⁻¹ ≤ n.h / (2 * n.B)) (hFc : 1 ≤ Fc) (hι : n.ι = Fc⁻¹)
    (E2 : ∀ e ∈ 𝓕, ∃ (o pm pp : Space d) (r' L : ℝ) (γ : ℝ → Space d), Trial M N (rg n.Λ) wB n.v n.Λ n.Wm e.1 e.2 o pm pp r' L γ)
    (E4 : ∀ x y : Space d, IsCtc (rg Λ₀) n.a₁ x y → ∃ (s₀ : ℝ) (gm gp : Space d) (αm αp : ℝ → Space d),
      1 - 10 * n.ρ ≤ s₀ ∧ s₀ ≤ 1 - 9 * n.ρ ∧ ‖gm‖ = s₀ ∧ ‖gp‖ = s₀ ∧ ‖gm - s₀ • x‖ ≤ n.ρ / 100 ∧ ‖gp - s₀ • y‖ ≤ n.ρ / 100 ∧
      ExtPath N (rg n.T) x gm s₀ n.ρ (n.a₀ / (200 * n.C₀)) n.T αm ∧ ExtPath N (rg n.T) y gp s₀ n.ρ (n.a₀ / (200 * n.C₀)) n.T αp ∧
      ∀ (e₁ e₂ o pm pp : Space d) (r' : ℝ), Q3.Config e₁ e₂ n.a₁ n.ρ s₀ x y gm gp o pm pp r' n.Λ⁻¹ n.Λ⁻¹ → rg n.Λ pm → rg n.Λ pp →
        ∃ βm βp : ℝ → Space d, LeadPath N (rg n.T) e₁ gm pm s₀ n.ρ n.Λ n.T βm ∧ LeadPath N (rg n.T) (-e₁) gp pp s₀ n.ρ n.Λ n.T βp)
    (E5a : Barr M n.A₀ n.B (min n.w₀ (Q3.width n.Λ⁻¹ n.Λ⁻¹ n.ρ)))
    (E5b : ∀ (x g e p : Space d) (s₀ c Λ : ℝ) (α β : ℝ → Space d), 1 - 10 * n.ρ ≤ s₀ → s₀ ≤ 1 - 9 * n.ρ → ‖g‖ = s₀ → ExtPath N (rg X5) x g s₀ n.ρ c X5 α → LeadPath N (rg X5) e g p s₀ n.ρ Λ X5 β →
        ∃ (τα τβ : ℝ) (γ : ℝ → Space d), Door N (rg Fb) g s₀ n.ρ X5⁻¹ Fb⁻¹ α β τα τβ γ)
    (E5c : ∀ (g : Space d) (s₀ w₀ : ℝ) (γ : ℝ → Space d), 1 - 10 * n.ρ ≤ s₀ → s₀ ≤ 1 - 9 * n.ρ → ‖g‖ = s₀ → X6⁻¹ ≤ w₀ → w₀ ≤ n.ρ / 100 → IsPath N γ 0 1 → MapsTo γ (Icc 0 1) (Metric.closedBall g (n.ρ / 8)) →
      (∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ ‖γ τ‖ - s₀ → ‖γ τ‖ - s₀ ≤ 3 * w₀ → rg X6 (γ τ)) → Snap M N (rg Fc) g s₀ n.ρ w₀ X6 X6⁻¹ X6 Fc⁻¹ X6⁻¹ γ)
    {x y : Space d} (hxy : IsCtc (rg Λ₀) n.a₁ x y) : ∃ G : QGeo d, G.x = x ∧ G.y = y ∧ QPkg M N (rg n.R) wB n G := by
  obtain ⟨e, he, a, c, ha, hc, h1, h2⟩ := hF' x y hxy.norm_x hxy.norm_y hxy.far
  obtain ⟨he1, he2, he12⟩ := hF e he
  obtain ⟨o, pm, pp, r', L, γ, tr⟩ := E2 e he
  obtain ⟨s₀, gm, gp, αm, αp, hs, hs', hgm, hgp, hgm', hgp', am, ap, E4⟩ := E4 x y hxy
  have hΛ := hn.Λ_ge
  have hT := hn.T_ge
  have hΛi : 0 < n.Λ⁻¹ := inv_pos.2 (by linarith)
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have sub : Metric.closedBall o (r' - n.Λ⁻¹) ⊆ Metric.closedBall o r' := Metric.closedBall_subset_closedBall (by linarith)
  have cfg : Q3.Config e.1 e.2 n.a₁ n.ρ s₀ x y gm gp o pm pp r' n.Λ⁻¹ n.Λ⁻¹ :=
    { norm_e₁ := he1, norm_e₂ := he2, orth := he12, ρ_pos := hn.ρ_pos, ρ_le := hn.ρ_le, ρ_le_a₁ := hρ, norm_x := hxy.norm_x, norm_y := hxy.norm_y, frame := ⟨a, c, ha, hc, h1, h2⟩
      le_s₀ := hs, s₀_le := hs', norm_gm := hgm, norm_gp := hgp, near_gm := hgm', near_gp := hgp', trial := tr.ball
      pm_mem := tr.left ▸ sub (tr.inside m0), pp_mem := tr.right ▸ sub (tr.inside m1), h₀_pos := hΛi, h₀_lt := tr.disp, aS_pos := hΛi }
  obtain ⟨βm, βp, bm, bp⟩ := E4 e.1 e.2 o pm pp r' cfg (tr.left ▸ tr.regular 0 m0) (tr.right ▸ tr.regular 1 m1)
  have hT0 : 0 < n.T := by linarith
  have up5 : ∀ x, rg n.T x → rg X5 x := fun x => hrg hT hT5
  obtain ⟨τm, τm', γm, dm⟩ := E5b x gm e.1 pm s₀ _ _ αm βm hs hs' hgm ((am.imp up5).mono_T hT0 hT5) ((bm.imp up5).mono_T hT0 hT5)
  obtain ⟨τp, τp', γp, dp⟩ := E5b y gp (-e.1) pp s₀ _ _ αp βp hs hs' hgp ((ap.imp up5).mono_T hT0 hT5) ((bp.imp up5).mono_T hT0 hT5)
  have w6 : X6⁻¹ ≤ Fb⁻¹ := inv_anti₀ (by linarith) hb6
  have wρ : Fb⁻¹ ≤ n.ρ / 100 := hw ▸ hn.w₀_le
  have sm := E5c gm s₀ Fb⁻¹ γm hs hs' hgm w6 wρ dm.path dm.inside fun τ h1 h2 h3 => hrg hFb hb6 (dm.regular τ h1 h2 h3)
  have sp := E5c gp s₀ Fb⁻¹ γp hs hs' hgp w6 wρ dp.path dp.inside fun τ h1 h2 h3 => hrg hFb hb6 (dp.regular τ h1 h2 h3)
  have upT : ∀ x, rg n.T x → rg n.R x := fun x => hrg hT hRT
  have upb : ∀ x, rg Fb x → rg n.R x := fun x => hrg hFb hRb
  have upc : ∀ x, rg Fc x → rg n.R x := fun x => hrg hFc hRc
  exact ⟨⟨x, y, e.1, e.2, o, pm, pp, gm, gp, s₀, r', L, τm, τm', τp, τp', γ, αm, αp, βm, βp, γm, γp, _, _, _⟩, rfl, rfl,
    { cfg := cfg, lay := Q3.layout cfg, reg_x := hrg hΛ₀ hR0 hxy.reg_x, reg_y := hrg hΛ₀ hR0 hxy.reg_y
      trial := tr.imp fun x => hrg (by linarith) hRΛ
      extm := am.imp upT, extp := ap.imp upT, leadm := bm.imp upT, leadp := bp.imp upT
      doorm := hw ▸ (dm.imp upb).mono_h hh5, doorp := hw ▸ (dp.imp upb).mono_h hh5, barr := E5a
      snapm := by rw [hw, hι]; exact sm.mono upc hA6 hl6 hB6 le_rfl hc6
      snapp := by rw [hw, hι]; exact sp.mono upc hA6 hl6 hB6 le_rfl hc6 }⟩

end ChargeContinuity.Skel
