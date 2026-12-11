import PositiveQMetric.S07.UpperHelpers
import PositiveQMetric.S07.TameAttachment

/-!
# SV-07.11: the coarse upper moment comparison, Lemma 7.3 / (7.5)

Paper §7, Lemma 7.3, display (7.5), text lines 1564–1612 (PDF pp. 29–30):
for every `ε > 0` there is `K_ε` with `A_{j+m} ≤ K_ε B_j 2^{-(χ-ε)m}` for all
`j, m ≥ 0`.

Proof. Delete `m` scales, `X_{j+m} = G_{j,m} + F_{j,m}`. Fix the Peierls
threshold and choose the upper label constant `K₀` once, by Markov at order
`2p` and the uniform fine-edge moment of SV-07.7 (`upperLabel_marginal`).
The good event is: all bad upper components have diameter `≤ 2(1+m)²`
(Lemma 3.1, `smallClusters_failure_le_weight`), the sharp coarse field
oscillates by at most `δm/2` on polynomial cubes (Lemma 2.5(3)), and the
coarse field differs from the sharp field by at most `δm/2` on `B₂`. On it
the pathwise bound `upper_pathwise_bound` (SV-07.9 + SV-07.10) holds for the
infimum over coarse paths. The four contributions are integrated with
`upper_comparison_moment_assembly`:
* main term: deterministic factor `2(6D+15)^d K₀ B_j e^{2ξδm}` times the
  sharp coarse `p`-moment (Corollary 6.3 for `(0,e₁;B_{3/2})`);
* endpoint repairs: Cauchy–Schwarz between the fine-only mass (SV-07.10 at
  order `2p`) and the deterministic-center polynomial-ball Gaussian bound of
  the sharp field (4.13); their rate `1 - pξ²` exceeds `χ` since `pξ < Q`;
* failure: Cauchy–Schwarz with the superexponentially small failure
  probability and the `2^m e^{C(m+1)}` chain bound (`chain_moment_le`).
Small `m` use SV-07.12 and `A_j ≤ B_j`.

SIMPLER (recorded in the report): on the oscillation event the factor
`exp(CξO_m)` is bounded by the deterministic `exp(Cξδm)`, so the moment
generating function adapter for `O_m` in the blueprint is not needed.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt obox cbox convex_obox mem_obox_self)
open HigherDimLQGMetric.DGZ (SmallClusters)
open scoped ENNReal

namespace PositiveQMetric

/-- Cauchy–Schwarz for a product inside a `p`-th power. -/
theorem lintegral_mul_rpow_le_cs {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {f g : Ω → ℝ≥0∞} (hf : AEMeasurable f P) (hg : AEMeasurable g P) {p : ℝ} (hp : 0 < p) :
    (∫⁻ ω, (f ω * g ω) ^ p ∂P) ≤
      (∫⁻ ω, f ω ^ (2 * p) ∂P) ^ (1 / 2 : ℝ) * (∫⁻ ω, g ω ^ (2 * p) ∂P) ^ (1 / 2 : ℝ) := by
  have hfp : AEMeasurable (fun ω => f ω ^ p) P := hf.pow_const p
  have hgp : AEMeasurable (fun ω => g ω ^ p) P := hg.pow_const p
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq P
    (show (2 : ℝ).HolderConjugate 2 by norm_num [Real.holderConjugate_iff]) hfp hgp
  have hsq : ∀ h : Ω → ℝ≥0∞, (fun ω => (h ω ^ p) ^ (2:ℝ)) = fun ω => h ω ^ (2 * p) := by
    intro h; funext ω; rw [← ENNReal.rpow_mul]; congr 1; ring
  calc (∫⁻ ω, (f ω * g ω) ^ p ∂P) = ∫⁻ ω, (fun ω => f ω ^ p) ω * (fun ω => g ω ^ p) ω ∂P := by
        congr 1; funext ω; exact ENNReal.mul_rpow_of_nonneg _ _ hp.le
    _ ≤ _ := hcs
    _ = _ := by rw [hsq f, hsq g]

/-- Supremum of a continuous field over a closed coordinate box dominates its values. -/
theorem le_iSup_box {d : ℕ} (f : C(Space d, ℝ)) {x z : Space d} {R : ℝ}
    (hz : z ∈ HigherDimLFPP.Osc.box x R) :
    f z ≤ ⨆ w : HigherDimLFPP.Osc.box x R, f w := by
  letI : CompactSpace (HigherDimLFPP.Osc.box x R) :=
    isCompact_iff_compactSpace.mp (HigherDimLFPP.Osc.isCompact_box x _)
  have hbound : BddAbove (range fun w : HigherDimLFPP.Osc.box x R => f w) :=
    (isCompact_range (f.continuous.comp continuous_subtype_val)).bddAbove
  exact le_ciSup hbound ⟨z, hz⟩

theorem s07_measurable_iSup_box {d : ℕ} (x : Space d) {R : ℝ} (hR : 0 ≤ R) :
    Measurable (fun f : C(Space d, ℝ) => ⨆ w : HigherDimLFPP.Osc.box x R, f w) := by
  letI : CompactSpace (HigherDimLFPP.Osc.box x R) :=
    isCompact_iff_compactSpace.mp (HigherDimLFPP.Osc.isCompact_box x _)
  letI : Nonempty (HigherDimLFPP.Osc.box x R) :=
    ⟨⟨x, fun i => by simpa only [sub_self, abs_zero] using hR⟩⟩
  exact LQGMetric.DDDF.measurable_iSup_of_continuous
    (fun f => f.continuous.comp continuous_subtype_val)
    (fun z => (continuous_eval_const z.1).measurable)

/-- SV-07.11, the pathwise bound on one good outcome, with the event facts
stated for the fields at that outcome. -/
theorem upper_pathwise_on_event {d : ℕ} (hd : 2 ≤ d) {ξ δ K0B : ℝ} (hξ : 0 ≤ ξ)
    (hδ : 0 ≤ δ) (hK0B : 0 ≤ K0B) {m : ℕ}
    (Fω Gω Hω : C(Space d, ℝ)) {Good : Set (Zd d)} (hf : Goodᶜ.Finite)
    (hs : SmallClusters Good (2 * (1 + m) ^ 2))
    (hmesh20 : 20 * (1 + (m:ℝ)) ^ 2 * rscale m < 1/10)
    (hgoodLab : ∀ z, latPt (rscale m) z ∈ obox (0 : Space d) 2 → z ∈ Good →
      ∀ v', LAdj z v' → lfppDistOn ξ Fω (obox (latPt (rscale m) z) (2 * rscale m))
        (latPt (rscale m) z) (latPt (rscale m) v') ≤ rscale m * K0B)
    (hdevω : ∀ w ∈ cbox (0 : Space d) 2, |Gω w - Hω w| ≤ δ / 2 * m)
    (hoscω : ∀ x ∈ cbox (0 : Space d) 2, ∀ y ∈ cbox (0 : Space d) 2,
      ‖x - y‖ ≤ (20 * Real.sqrt d + 1) * (1 + (m : ℝ)) ^ (2:ℝ) * rscale m →
        |Hω x - Hω y| ≤ δ / 2 * m) :
    lfppDistOn ξ (fun z => Fω z + Gω z) (obox (0 : Space d) 2) 0 (HigherDimLFPP.e₁ d) ≤
      (2 * ((6 * (2 * (1 + m) ^ 2) + 15 : ℕ) : ℝ) ^ d * (rscale m * K0B) / rscale m *
        Real.exp (2 * ξ * (δ * m))) *
        lfppDistOn ξ Hω (obox (0 : Space d) (3/2)) 0 (HigherDimLFPP.e₁ d) +
      fineBoxEdgeMass ξ Fω (rscale m) 0 (fineRepairRadius hd Good hf 0) *
        Real.exp (ξ * ((⨆ w : HigherDimLFPP.Osc.box (0 : Space d)
          (6 * (1 + (m:ℝ)) ^ (2:ℝ) * (2:ℝ) ^ (-(m:ℝ))), Hω w) + δ * m)) +
      fineBoxEdgeMass ξ Fω (rscale m) (e1Site d m)
          (fineRepairRadius hd Good hf (e1Site d m)) *
        Real.exp (ξ * ((⨆ w : HigherDimLFPP.Osc.box (HigherDimLFPP.e₁ d)
          (6 * (1 + (m:ℝ)) ^ (2:ℝ) * (2:ℝ) ^ (-(m:ℝ))), Hω w) + δ * m)) := by
  set r : ℝ := rscale m with hr
  have hrpos : 0 < r := rscale_pos m
  have hr1 : r ≤ 1 := by
    rw [hr, rscale]; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hr_eq : r = (2:ℝ) ^ (-(m:ℝ)) := by
    rw [hr, rscale, Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
  set D : ℕ := 2 * (1 + m) ^ 2 with hD
  have hDreal : (D : ℝ) = 2 * (1 + (m:ℝ)) ^ 2 := by rw [hD]; push_cast; ring
  have hm1r : (1:ℝ) ≤ 1 + m := by have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have hsq1 : (1:ℝ) ≤ (1 + (m:ℝ)) ^ 2 := one_le_pow₀ hm1r
  have hmesh : (4 * (D : ℝ) + 12) * r < (1 : ℝ) / 10 := by
    rw [hDreal]; nlinarith
  set ρ : ℝ := 6 * (1 + (m:ℝ)) ^ (2:ℝ) * (2:ℝ) ^ (-(m:ℝ)) with hρ
  have hρ_eq : ρ = 6 * (1 + (m:ℝ)) ^ 2 * r := by
    rw [hρ, hr_eq, Real.rpow_two]
  have hboxρ : ∀ (c w : Space d), w ∈ obox c (((D : ℝ) + 4) * r) →
      w ∈ HigherDimLFPP.Osc.box c ρ := by
    intro c w hw i
    rw [hρ_eq]
    have hwi := (hw i).le
    have : ((D : ℝ) + 4) * r ≤ 6 * (1 + (m:ℝ)) ^ 2 * r := by
      rw [hDreal]; nlinarith
    linarith
  have hgood : ∀ z : Zd d, latPt r z ∈ obox (0 : Space d) 2 →
      z ∈ Good → z ∈ upperGoodSites ξ ⟨Fω, Fω.continuous⟩ r (r * K0B) := by
    intro z hz hzg
    show () ∈ meshGood ξ (fun _ : Unit => (⟨Fω, Fω.continuous⟩ : C(Space d, ℝ)))
      r (r * K0B / r) univ z
    right
    intro v' hv'
    rw [mul_div_cancel_left₀ _ hrpos.ne']
    exact hgoodLab z hz hzg v' hv'
  have hoscP : ∀ a ∈ obox (0 : Space d) (3 / 2),
      ∀ w ∈ obox a ((4 * (D : ℝ) + 12) * r),
        Gω w ≤ Hω a + δ * m ∧ Hω a - δ * m ≤ Hω w := by
    intro a ha w hw
    have haR : a ∈ cbox (0 : Space d) 2 := fun i => by
      have := ha i; simp only [PiLp.zero_apply, sub_zero] at this ⊢; linarith
    have hwR : w ∈ cbox (0 : Space d) 2 := fun i => by
      have h1 := ha i; have h2 := hw i
      simp only [PiLp.zero_apply, sub_zero] at h1 ⊢
      have h3 := abs_sub_abs_le_abs_sub (w i) (a i)
      linarith
    have hnorm : ‖w - a‖ ≤ (20 * Real.sqrt d + 1) * (1 + (m : ℝ)) ^ (2:ℝ) * rscale m := by
      have hb : w ∈ HigherDimLFPP.Osc.box a ((4 * (D : ℝ) + 12) * r) := fun i => (hw i).le
      have h1 := HigherDimLFPP.Osc.norm_sub_le_of_mem_box (by positivity) hb
      have h2 : (4 * (D : ℝ) + 12) * r ≤ 20 * (1 + (m:ℝ)) ^ 2 * r := by
        rw [hDreal]; nlinarith
      have hsd := Real.sqrt_nonneg (d:ℝ)
      rw [Real.rpow_two, ← hr]
      nlinarith [mul_le_mul_of_nonneg_left h2 hsd]
    have h1 := hoscω w hwR a haR hnorm
    have h2 := hdevω w hwR
    constructor
    · have := (abs_le.mp h1).2; have := (abs_le.mp h2).2; linarith
    · have := (abs_le.mp h1).1
      have : 0 ≤ δ * (m:ℝ) := by positivity
      linarith
  have hhv : ∀ (v : Zd d) (c : Space d), latPt r v = c → (c = 0 ∨ c = HigherDimLFPP.e₁ d) →
      ∀ w ∈ obox (latPt r v) (((D : ℝ) + 4) * r),
        Gω w ≤ (⨆ w : HigherDimLFPP.Osc.box c ρ, Hω w) + δ * m := by
    intro v c hvc hc w hw
    rw [hvc] at hw
    have hwR : w ∈ cbox (0 : Space d) 2 := fun i => by
      have h2 := hw i
      have hci : |c i| ≤ 1 := by
        rcases hc with hc | hc
        · rw [hc]; simp
        · rw [hc]; simp only [HigherDimLFPP.e₁]; split_ifs <;> norm_num
      have h4 : ((D : ℝ) + 4) * r < 1 := by rw [hDreal]; nlinarith
      simp only [PiLp.zero_apply, sub_zero]
      have h3 := abs_sub_abs_le_abs_sub (w i) (c i)
      linarith
    have h1 := (abs_le.mp (hdevω w hwR)).2
    have h2 : Hω w ≤ ⨆ w : HigherDimLFPP.Osc.box c ρ, Hω w := le_iSup_box Hω (hboxρ c w hw)
    have hm0 : (0:ℝ) ≤ δ / 2 * m := by positivity
    linarith
  exact upper_pathwise_bound hd hξ hrpos hr1 (by positivity) Fω.continuous
    Gω.continuous Hω.continuous hf hs hmesh hgood hoscP
    0 (e1Site d m) (latPt_zero_site d r) (latPt_e1Site d m)
    (hhv 0 0 (latPt_zero_site d r) (Or.inl rfl))
    (hhv (e1Site d m) _ (latPt_e1Site d m) (Or.inr rfl))

/-- Square-root bookkeeping for two Cauchy–Schwarz factors. -/
theorem ofReal_sqrt_mul_le {X Y : ℝ≥0∞} {a b K : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 0 ≤ K)
    (hX : X ≤ ENNReal.ofReal a) (hY : Y ≤ ENNReal.ofReal b) (hab : a * b ≤ K ^ 2) :
    X ^ (1/2 : ℝ) * Y ^ (1/2 : ℝ) ≤ ENNReal.ofReal K := by
  calc X ^ (1/2 : ℝ) * Y ^ (1/2 : ℝ)
      ≤ (ENNReal.ofReal a) ^ (1/2 : ℝ) * (ENNReal.ofReal b) ^ (1/2 : ℝ) := by gcongr
    _ = ENNReal.ofReal ((a * b) ^ (1/2 : ℝ)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg ha (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg hb (by norm_num), ← ENNReal.ofReal_mul (by positivity),
          Real.mul_rpow ha hb]
    _ ≤ ENNReal.ofReal ((K ^ 2) ^ (1/2 : ℝ)) :=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) hab (by norm_num))
    _ = ENNReal.ofReal K := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hK]

/-- Real bookkeeping of the endpoint term: rate `1 - pξ²` beats `χ - ε`. -/
theorem endpoint_real_bound {p ξ Q ε Km He4 Cl Lb bl Bj δ : ℝ} {m : ℕ}
    (hp : 0 < p) (hξ : 0 < ξ) (hpQ : p * ξ ≤ Q) (hε : 0 < ε) (hKm : 0 ≤ Km) (hHe4 : 0 ≤ He4)
    (hCl : 0 ≤ Cl) (hBj : 0 < Bj) (hbl : 0 < bl)
    (hδ : 2 * ξ * δ = ε * Real.log 2 / 4)
    (hpolyb : (1 + (m : ℝ)) ^ ⌈bl⌉₊ ≤ Lb * Real.exp (p * ε * Real.log 2 / 2 * m)) :
    Km * Real.sqrt He4 * (Bj * rscale m) ^ (2 * p) *
      (Real.exp (2 * p * ξ * (δ * m)) *
        (Cl * (1 + (m:ℝ)) ^ bl * (2:ℝ) ^ ((2 * p * ξ) ^ 2 * (m:ℝ) / 2))) ≤
      (Real.sqrt (Km * Real.sqrt He4 * Cl * Lb) * Bj ^ p *
        Real.exp (-(p * ((1 - ξ * Q) - ε) * Real.log 2) * m)) ^ 2 := by
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hm1 : (1:ℝ) ≤ 1 + m := by linarith
  have hLb : 0 ≤ Lb := by
    have h1 : (0:ℝ) < (1 + (m:ℝ)) ^ ⌈bl⌉₊ := by positivity
    have h2 := h1.trans_le hpolyb
    exact (pos_of_mul_pos_left h2 (Real.exp_pos _).le).le
  have hbl' : (1 + (m:ℝ)) ^ bl ≤ Lb * Real.exp (p * ε * Real.log 2 / 2 * m) := by
    refine le_trans ?_ hpolyb
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hm1 (Nat.le_ceil bl)
  have hrs : rscale m = Real.exp (-(Real.log 2) * m) := by
    rw [rscale, mul_comm, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num)]
  have hr : (Bj * rscale m) ^ (2 * p) = Bj ^ (2 * p) * Real.exp (-(2 * p * Real.log 2) * m) := by
    rw [Real.mul_rpow hBj.le (rscale_pos m).le, hrs, ← Real.exp_mul]
    congr 2; ring
  have h2 : (2:ℝ) ^ ((2 * p * ξ) ^ 2 * (m:ℝ) / 2) = Real.exp (2 * p^2 * ξ^2 * Real.log 2 * m) := by
    rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
  have hsq : (Real.sqrt (Km * Real.sqrt He4 * Cl * Lb) * Bj ^ p *
        Real.exp (-(p * ((1 - ξ * Q) - ε) * Real.log 2) * m)) ^ 2 =
      (Km * Real.sqrt He4 * Cl * Lb) * Bj ^ (2 * p) *
        Real.exp (-(2 * p * ((1 - ξ * Q) - ε) * Real.log 2) * m) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul,
      ← Real.rpow_natCast, ← Real.rpow_mul hBj.le]
    congr 2
    · norm_num; ring
    · push_cast; ring
  rw [hsq, hr, h2]
  have hexp1 : Real.exp (2 * p * ξ * (δ * m)) = Real.exp (p * ε * Real.log 2 / 4 * m) := by
    congr 1
    have : 2 * p * ξ * (δ * m) = p * (2 * ξ * δ) * m := by ring
    rw [this, hδ]; ring
  rw [hexp1]
  have key : Real.exp (-(2 * p * Real.log 2) * m) * Real.exp (p * ε * Real.log 2 / 4 * m) *
      Real.exp (p * ε * Real.log 2 / 2 * m) * Real.exp (2 * p^2 * ξ^2 * Real.log 2 * m) ≤
      Real.exp (-(2 * p * ((1 - ξ * Q) - ε) * Real.log 2) * m) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hpq : p^2 * ξ^2 ≤ p * ξ * Q := by
      have := mul_le_mul_of_nonneg_left hpQ (mul_nonneg hp.le hξ.le)
      nlinarith
    have h3 : 0 ≤ (p * ξ * Q - p^2 * ξ^2) * Real.log 2 * m := by
      apply mul_nonneg (mul_nonneg (by linarith) hL2.le) hm0
    have h4 : 0 ≤ p * ε * Real.log 2 * m := by positivity
    nlinarith
  calc Km * Real.sqrt He4 * (Bj ^ (2 * p) * Real.exp (-(2 * p * Real.log 2) * m)) *
        (Real.exp (p * ε * Real.log 2 / 4 * m) *
          (Cl * (1 + (m:ℝ)) ^ bl * Real.exp (2 * p^2 * ξ^2 * Real.log 2 * m)))
      ≤ Km * Real.sqrt He4 * (Bj ^ (2 * p) * Real.exp (-(2 * p * Real.log 2) * m)) *
        (Real.exp (p * ε * Real.log 2 / 4 * m) *
          (Cl * (Lb * Real.exp (p * ε * Real.log 2 / 2 * m)) *
            Real.exp (2 * p^2 * ξ^2 * Real.log 2 * m))) := by gcongr
    _ = (Km * Real.sqrt He4 * Cl * Lb) * Bj ^ (2 * p) *
        (Real.exp (-(2 * p * Real.log 2) * m) * Real.exp (p * ε * Real.log 2 / 4 * m) *
          Real.exp (p * ε * Real.log 2 / 2 * m) * Real.exp (2 * p^2 * ξ^2 * Real.log 2 * m)) := by
        ring
    _ ≤ _ := by gcongr

/-- Real bookkeeping of the failure term. -/
theorem failure_real_bound {d : ℕ} {T Cg H2 Bj C3 c0 Sf : ℝ} {m : ℕ} {p : ℝ}
    (hH2 : 0 ≤ H2) (hBj : 0 < Bj) (hC3 : 0 ≤ C3)
    (hSf : Real.exp ((d * Real.log 2 + Real.log 2 + Cg - 2 * T) * m -
      c0 * (m : ℝ)^2 / Real.log (m + 2)) ≤ Sf) :
    3 * C3 * Real.exp ((d * Real.log 2) * m - c0 * (m : ℝ)^2 / Real.log (m + 2)) *
      ((2:ℝ) ^ m * Real.exp (Cg * ((m:ℝ) + 1)) * (H2 * Bj ^ (2 * p))) ≤
      (Real.sqrt (3 * C3 * H2 * Real.exp Cg * Sf) * Bj ^ p * Real.exp (T * m)) ^ 2 := by
  have hSf0 : 0 ≤ Sf := (Real.exp_pos _).le.trans hSf
  have hsq : (Real.sqrt (3 * C3 * H2 * Real.exp Cg * Sf) * Bj ^ p * Real.exp (T * m)) ^ 2 =
      3 * C3 * H2 * Real.exp Cg * Sf * Bj ^ (2 * p) * Real.exp (2 * T * m) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul,
      ← Real.rpow_natCast, ← Real.rpow_mul hBj.le]
    norm_num
    ring_nf
  rw [hsq]
  have h2m : (2:ℝ) ^ m = Real.exp (Real.log 2 * m) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
  rw [h2m]
  have hkey : Real.exp ((d * Real.log 2) * m - c0 * (m : ℝ)^2 / Real.log (m + 2)) *
      (Real.exp (Real.log 2 * m) * Real.exp (Cg * ((m:ℝ) + 1))) =
      Real.exp Cg * Real.exp ((d * Real.log 2 + Real.log 2 + Cg - 2 * T) * m -
        c0 * (m : ℝ)^2 / Real.log (m + 2)) * Real.exp (2 * T * m) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  calc 3 * C3 * Real.exp ((d * Real.log 2) * m - c0 * (m : ℝ)^2 / Real.log (m + 2)) *
        (Real.exp (Real.log 2 * m) * Real.exp (Cg * ((m:ℝ) + 1)) * (H2 * Bj ^ (2 * p)))
      = 3 * C3 * H2 * Bj ^ (2 * p) *
        (Real.exp ((d * Real.log 2) * m - c0 * (m : ℝ)^2 / Real.log (m + 2)) *
          (Real.exp (Real.log 2 * m) * Real.exp (Cg * ((m:ℝ) + 1)))) := by ring
    _ = 3 * C3 * H2 * Bj ^ (2 * p) * (Real.exp Cg * Real.exp ((d * Real.log 2 + Real.log 2 +
          Cg - 2 * T) * m - c0 * (m : ℝ)^2 / Real.log (m + 2)) * Real.exp (2 * T * m)) := by
        rw [hkey]
    _ ≤ 3 * C3 * H2 * Bj ^ (2 * p) * (Real.exp Cg * Sf * Real.exp (2 * T * m)) := by
        gcongr
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- **SV-07.11 for large gaps.** For every `ε > 0` there are `M₀` and `K₁`
such that `E[D_{j+m}^p] ≤ K₁ B_j^p 2^{-p(χ-ε)m}` for all `j` and `m ≥ M₀`.
The edge moment premises are the uniform `2p`, `4p` normalized moments of
SV-07.7 transported to mesh `2⁻ᵐ` (the source wrapper supplies them). -/
theorem upper_moment_large
    {d : ℕ} (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (X H : ℕ → Ω → C(Space d, ℝ)) (hXm : ∀ n, Measurable (X n))
    (hHm : ∀ n, Measurable (H n))
    (G F : ℕ → ℕ → Ω → C(Space d, ℝ))
    (hSplit : S02ExactIndependentSplitInput P (fun n x ω => X n ω x)
      (fun n ω => (X n ω).continuous) G F)
    (hFR : S02FineFiniteRangeInput P F)
    (hOsc : E21PolynomialOscillationInput P (fun k x ω => H k ω x))
    (hDev : S02CoarseSharpDeviationInput P G H)
    (hLocalSup : E21LocalSupMomentInput P (fun k x ω => H k ω x) (fun k x ω => X k ω x))
    (hGrowth : S02CoarseSupGrowthInput P G)
    {ξ Q p : ℝ} (hξ : 0 < ξ) (hp : 0 < p) (hp8 : p < 1/8) (hpQ : 8 * p * ξ < Q)
    (hSharp : S06PointMomentRateInput P H ξ p Q (obox (0 : Space d) (3/2)) 0
      (HigherDimLFPP.e₁ d))
    (B : ℕ → ℝ) (hB : ∀ n, 0 < B n)
    {He2 He4 H2 : ℝ} (hHe2 : 0 ≤ He2) (hHe4 : 0 ≤ He4) (hH2 : 0 ≤ H2)
    (hEdge2 : ∀ (j m : ℕ) (z : Zd d) (i : Fin d) (neg : Bool),
      (∫⁻ ω, ENNReal.ofReal (lfppDistOn ξ (F j m ω) (obox (latPt (rscale m) z) (2 * rscale m))
        (latPt (rscale m) z) (latPt (rscale m) (DGZ.nbr z i neg))) ^ (2 * p) ∂P) ≤
        ENNReal.ofReal (He2 * (rscale m * B j) ^ (2 * p)))
    (hEdge4 : ∀ (j m : ℕ) (z : Zd d) (i : Fin d) (neg : Bool),
      (∫⁻ ω, ENNReal.ofReal (lfppDistOn ξ (F j m ω) (obox (latPt (rscale m) z) (2 * rscale m))
        (latPt (rscale m) z) (latPt (rscale m) (DGZ.nbr z i neg))) ^ (2 * (2 * p)) ∂P) ≤
        ENNReal.ofReal (He4 * (rscale m * B j) ^ (2 * (2 * p))))
    (hRef2 : ∀ j : ℕ,
      Integrable (fun ω => (HigherDimLFPP.lfppDistance d ξ (fun x => X j ω x)) ^ (2 * p)) P ∧
      (∫ ω, (HigherDimLFPP.lfppDistance d ξ (fun x => X j ω x)) ^ (2 * p) ∂P) ≤
        H2 * B j ^ (2 * p))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M0 : ℕ, ∃ K1 : ℝ, 0 < K1 ∧ ∀ j m : ℕ, M0 ≤ m →
      (∫⁻ ω, ENNReal.ofReal (HigherDimLFPP.lfppDistance d ξ (fun x => X (j+m) ω x)) ^ p ∂P)
        ≤ ENNReal.ofReal (K1 * B j ^ p *
          Real.exp (-(p * ((1 - ξ*Q) - ε) * Real.log 2) * m)) := by
  have hd2 : 2 ≤ d := by omega
  have hd0 : 0 < d := by omega
  set L2 : ℝ := Real.log 2 with hL2
  have hL2pos : 0 < L2 := Real.log_pos (by norm_num)
  set χ : ℝ := 1 - ξ*Q with hχ
  set T : ℝ := -(p * (χ - ε) * L2) with hT
  -- Peierls threshold and the label constant `K₀`
  obtain ⟨Rf, hRf⟩ := hFR
  set θ : ℝ≥0∞ := 2⁻¹ * ((3 : ℝ≥0∞) ^ d)⁻¹ with hθ
  have h3ne0 : ((3 : ℝ≥0∞) ^ d) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3netop : ((3 : ℝ≥0∞) ^ d) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have hθ3 : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹ := by
    rw [hθ, mul_left_comm, ENNReal.mul_inv_cancel h3ne0 h3netop, mul_one]
  have hθ1 : θ ≤ 1 := by
    rw [hθ]
    calc 2⁻¹ * ((3 : ℝ≥0∞) ^ d)⁻¹ ≤ 1 * 1 := by
          gcongr
          · exact ENNReal.inv_le_one.mpr (by norm_num)
          · exact ENNReal.inv_le_one.mpr (one_le_pow₀ (by norm_num))
      _ = 1 := one_mul 1
  have hθpos : θ ≠ 0 := by
    rw [hθ]; exact mul_ne_zero (by norm_num) (ENNReal.inv_ne_zero.mpr h3netop)
  have hθtop : θ ≠ ⊤ := by
    rw [hθ]; exact ENNReal.mul_ne_top (by norm_num) (ENNReal.inv_ne_top.mpr h3ne0)
  set εP : ℝ≥0∞ := θ ^ ((Rf + 1) ^ d) with hεP
  have hεPtop : εP ≠ ⊤ := ENNReal.pow_ne_top hθtop
  have hεPpos : 0 < εP.toReal :=
    ENNReal.toReal_pos (pow_ne_zero _ hθpos) hεPtop
  set K0 : ℝ := max 1 ((2 * d * He2 / εP.toReal) ^ (1 / (2*p))) with hK0def
  have hK0 : 0 < K0 := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hmarg : ENNReal.ofReal (2 * d * (He2 / K0 ^ (2*p))) ≤ εP := by
    have hbase : 0 ≤ 2 * d * He2 / εP.toReal := by positivity
    have hK0pow : 2 * d * He2 / εP.toReal ≤ K0 ^ (2*p) := by
      have h1 : (2 * d * He2 / εP.toReal) ^ (1 / (2*p)) ≤ K0 := le_max_right _ _
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hbase _) h1 (by positivity : (0:ℝ) ≤ 2*p)
      rwa [← Real.rpow_mul hbase, one_div_mul_cancel (by positivity), Real.rpow_one] at h2
    have hK0p : 0 < K0 ^ (2*p) := Real.rpow_pos_of_pos hK0 _
    rw [← ENNReal.ofReal_toReal hεPtop]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_div_assoc, div_le_iff₀ hK0p]
    rw [div_le_iff₀ hεPpos] at hK0pow
    linarith
  -- labels at deleted depth `m`
  set Lab : ℕ → ℕ → Zd d → Set Ω := fun j m z =>
    meshGood ξ (F j m) (rscale m) (K0 * B j) (obox (0 : Space d) 2) z with hLab
  have hFm : ∀ j m, Measurable (F j m) := fun j m => (hSplit.1 j m).2
  have hGm : ∀ j m, Measurable (G j m) := fun j m => (hSplit.1 j m).1
  have hLabm : ∀ j m z, MeasurableSet (Lab j m z) := fun j m z =>
    measurableSet_meshGood ξ (F j m) (hFm j m) (rscale_pos m) _ _ z
  have hLabMarg : ∀ j m z, P (Lab j m z)ᶜ ≤ εP := fun j m z =>
    (upperLabel_marginal P ξ (F j m) (hFm j m) (rscale_pos m) (u := 2*p) (by positivity)
      hHe2 (hB j) hK0 (hEdge2 j m) (obox (0 : Space d) 2) z).trans hmarg
  have hLabPB : ∀ j m, ProductBound P (fun z => (Lab j m z)ᶜ) Rf := fun j m =>
    hRf j m (fun z => (Lab j m z)ᶜ) (fun z =>
      (meshGood_local ξ (F j m) (rscale_pos m) _ _ z).compl)
  have hW2 : obox (0 : Space d) 2 ⊆ cbox 0 2 := fun w hw i => (hw i).le
  have hLabN : ∀ j m v ω, ω ∉ Lab j m v → WithinInf (((2 * 2 ^ m : ℕ)) : ℤ) v 0 := by
    intro j m v ω hω
    have h := meshGood_bad_boxF ξ (F j m) (rscale_pos m) (K0 * B j) hW2
      (N := 2 * 2 ^ m) (by
        rw [norm_zero, zero_add, rscale]; push_cast
        rw [mul_comm, mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0),
          one_pow, mul_one]) ω hω
    exact mem_boxF.mp h
  have hLabFin : ∀ j m ω, {z | ω ∈ (Lab j m z)ᶜ}.Finite := fun j m ω => by
    simpa only [mem_compl_iff] using meshGood_bad_finite ξ (F j m) (rscale_pos m) (K0 * B j) hW2 ω
  -- oscillation threshold, inputs and constants
  set δ : ℝ := ε * L2 / (8 * ξ) with hδdef
  have hδ : 0 < δ := by positivity
  have h2ξδ : 2 * ξ * δ = ε * L2 / 4 := by rw [hδdef]; field_simp; ring
  set A' : ℝ := 20 * Real.sqrt d + 1 with hA'
  obtain ⟨Co, co, hCo, hco, mo, hosc⟩ :=
    hOsc 2 A' 2 two_pos (by positivity) zero_le_two (δ/2) (by positivity)
  obtain ⟨Cd, cd, hCd, hcd, md, hdev⟩ := hDev (δ/2) (by positivity)
  set ρm : ℕ → ℝ := fun m => 6 * (1 + (m:ℝ)) ^ (2:ℝ) * (2:ℝ) ^ (-(m:ℝ)) with hρm
  obtain ⟨Cl, bl, hCl, hbl, hloc⟩ := hLocalSup (2*p*ξ) (by positivity) 6 (by norm_num) 2
    zero_le_two ({0, HigherDimLFPP.e₁ d} : Set (Space d))
    ((Set.finite_singleton _).insert 0).isBounded
  obtain ⟨Cg, hCg, hgrowth⟩ := hGrowth (2*p*ξ) (by positivity)
  obtain ⟨Cs, hCs, hsharp⟩ := moment_upper_of_rate hp hSharp (show 0 < ε * L2 / 2 by positivity)
  obtain ⟨Km, hKm, hmass⟩ := endpoint_repair_mass_moment hd2
  obtain ⟨Lp, hLp, hpoly⟩ := poly_le_exp (2*d) (show 0 < ε * L2 / 4 by positivity)
  obtain ⟨Lb, hLb, hpolyb⟩ := poly_le_exp ⌈bl⌉₊ (show 0 < p * ε * L2 / 2 by positivity)
  obtain ⟨Mm, hMm⟩ := eventually_atTop.mp
    ((tendsto_poly_rscale 20).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/10)))
  set c0 : ℝ := min (L2^2) (min co cd) with hc0
  have hc0pos : 0 < c0 := lt_min (by positivity) (lt_min hco hcd)
  obtain ⟨Sf, hSf, hSfb⟩ :=
    exp_linear_sub_quadratic_log_bounded (d * L2 + L2 + Cg - 2*T) hc0pos
  set C3 : ℝ := max ((5:ℝ)^d) (max Co Cd) with hC3
  have hC3pos : 0 < C3 := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set Ka : ℝ := (2 * 27^d * Lp * K0) ^ p * Cs with hKa
  set Kb : ℝ := Real.sqrt (Km * Real.sqrt He4 * Cl * Lb) with hKb
  set Kc : ℝ := Real.sqrt (3 * C3 * H2 * Real.exp Cg * Sf) with hKc
  have hKa0 : 0 < Ka := by positivity
  have hKb0 : 0 ≤ Kb := Real.sqrt_nonneg _
  have hKc0 : 0 ≤ Kc := Real.sqrt_nonneg _
  refine ⟨max (max mo md) (max Mm 1), Ka + 2 * Kb + Kc, by positivity, ?_⟩
  intro j m hm
  have hmo : mo ≤ m := (le_max_left _ _).trans ((le_max_left _ _).trans hm)
  have hmd : md ≤ m := (le_max_right _ _).trans ((le_max_left _ _).trans hm)
  have hmM : Mm ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hm1 : 1 ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  set r : ℝ := rscale m with hr
  have hrpos : 0 < r := rscale_pos m
  have hr1 : r ≤ 1 := by
    rw [hr, rscale]; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hr_eq : r = (2:ℝ) ^ (-(m:ℝ)) := by
    rw [hr, rscale, Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
  set D : ℕ := 2 * (1 + m) ^ 2 with hD
  have hDreal : (D : ℝ) = 2 * (1 + (m:ℝ)) ^ 2 := by rw [hD]; push_cast; ring
  have hm1r : (1:ℝ) ≤ 1 + m := by have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have hsq1 : (1:ℝ) ≤ (1 + (m:ℝ)) ^ 2 := one_le_pow₀ hm1r
  have hmesh20 : 20 * (1 + (m:ℝ)) ^ 2 * r < 1/10 := hMm m hmM
  have hmesh : (4 * (D : ℝ) + 12) * r < (1 : ℝ) / 10 := by
    rw [hDreal]; nlinarith
  -- events
  set Small : Set Ω := {ω | SmallClusters {z | ω ∈ Lab j m z} D} with hSmall
  set OscBad : Set Ω := {ω | ∃ x ∈ cbox (0 : Space d) 2, ∃ y ∈ cbox (0 : Space d) 2,
      ‖x - y‖ ≤ A' * (1 + (m : ℝ)) ^ (2:ℝ) * rscale m ∧
      δ / 2 * m < |H m ω x - H m ω y|} with hOscBad
  set DevBad : Set Ω := {ω | ∃ w ∈ cbox (0 : Space d) 2,
      δ / 2 * m < |G j m ω w - H m ω w|} with hDevBad
  set E : Set Ω := Small ∩ OscBadᶜ ∩ DevBadᶜ with hE
  have hSmallm : MeasurableSet Small := by
    refine measurableSet_smallClusters (Lab j m) (hLabm j m) (boxF 0 (2 * 2 ^ m)) ?_ D
    intro v hv
    apply eq_univ_of_forall
    intro ω
    by_contra h
    exact hv (mem_boxF.mpr (hLabN j m v ω h))
  obtain ⟨hOscm, hOscP⟩ := hosc m hmo
  obtain ⟨hDevm, hDevP⟩ := hdev j m hmd
  have hEm : MeasurableSet E := (hSmallm.inter hOscm.compl).inter hDevm.compl
  -- failure probability
  have hlogpos : 0 < Real.log ((m:ℝ) + 2) := Real.log_pos (by
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith)
  set qf : ℝ := Real.exp ((d * L2) * m - c0 * (m : ℝ)^2 / Real.log (m + 2)) with hqf
  have hquad : ∀ c : ℝ, c0 ≤ c →
      Real.exp (-c * (m : ℝ)^2 / Real.log (m + 2)) ≤ qf := by
    intro c hc
    rw [hqf]
    apply Real.exp_le_exp.mpr
    have h1 : c0 * (m:ℝ)^2 / Real.log (m + 2) ≤ c * (m:ℝ)^2 / Real.log (m + 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) hlogpos.le
    have h2 : 0 ≤ (d * L2) * (m:ℝ) := by positivity
    rw [neg_mul, neg_div]
    linarith
  have hPsmall : P Smallᶜ ≤ ENNReal.ofReal (C3 * qf) := by
    have hpe := smallClusters_failure_le_weight P (Lab j m) Rf 2 m εP θ (hLabMarg j m)
      (hLabPB j m) hθ1 le_rfl hθ3 (hLabN j m)
    have hset : {ω | ¬ SmallClusters {v | ω ∈ Lab j m v} (2 * (1 + m) ^ 2)} = Smallᶜ := rfl
    rw [hset] at hpe
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    apply ENNReal.ofReal_le_ofReal
    refine hpe.trans ?_
    have hw := meshTailWeight_le d m
    have hw' : Real.exp ((d * L2) * m - L2^2 * (m : ℝ)^2 / Real.log (m + 2)) ≤ qf := by
      have := hquad (L2^2) (min_le_left _ _)
      rw [hqf] at this ⊢
      apply Real.exp_le_exp.mpr
      have h1 : c0 * (m:ℝ)^2 / Real.log (m + 2) ≤ L2^2 * (m:ℝ)^2 / Real.log (m + 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _)
          (sq_nonneg _)) hlogpos.le
      linarith
    have h5 : ((2 * (2:ℕ) + 1 : ℕ) : ℝ) ^ d ≤ C3 := by
      rw [hC3]; norm_num
    calc (2 * ((2:ℕ):ℝ) + 1) ^ d * meshTailWeight d m ≤ C3 * qf := by
          apply mul_le_mul _ (hw.trans hw') (meshTailWeight_nonneg d m) hC3pos.le
          norm_num at h5 ⊢; exact h5
      _ = _ := rfl
  have hPosc : P OscBad ≤ ENNReal.ofReal (C3 * qf) := by
    refine hOscP.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
      (hquad co ((min_le_right _ _).trans (min_le_left _ _))) (Real.exp_pos _).le hC3pos.le
  have hPdev : P DevBad ≤ ENNReal.ofReal (C3 * qf) := by
    refine hDevP.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
      (hquad cd ((min_le_right _ _).trans (min_le_right _ _))) (Real.exp_pos _).le hC3pos.le
  have hPE : P Eᶜ ≤ ENNReal.ofReal (3 * C3 * qf) := by
    have hsub : Eᶜ ⊆ Smallᶜ ∪ OscBad ∪ DevBad := by
      intro ω hω
      simp only [hE, compl_inter, compl_compl, mem_union] at hω ⊢
      tauto
    calc P Eᶜ ≤ P Smallᶜ + P OscBad + P DevBad :=
          (measure_mono hsub).trans ((measure_union_le _ _).trans
            (add_le_add (measure_union_le _ _) le_rfl))
      _ ≤ ENNReal.ofReal (C3 * qf) + ENNReal.ofReal (C3 * qf) + ENNReal.ofReal (C3 * qf) := by
          gcongr
      _ = ENNReal.ofReal (3 * C3 * qf) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  -- the random variables of the assembly
  set Good : Ω → Set (Zd d) := fun ω => {z | ω ∉ (Lab j m z)ᶜ} with hGood
  have hGoodf : ∀ ω, (Good ω)ᶜ.Finite := fun ω => by
    show {z | ω ∉ (Lab j m z)ᶜ}ᶜ.Finite
    simpa only [compl_ofPred, not_not] using hLabFin j m ω
  have hGoodm : ∀ z, MeasurableSet {ω | z ∈ Good ω} := fun z => (hLabm j m z).compl.compl
  set supH : Space d → Ω → ℝ := fun v ω =>
    ⨆ w : HigherDimLFPP.Osc.box v (ρm m), H m ω w with hsupH
  set mass : Zd d → Ω → ℝ := fun v ω => fineRepairMass hd2 ξ r (F j m) Good hGoodf v ω
    with hmassdef
  set Dsh : Ω → ℝ := fun ω => lfppDistOn ξ (H m ω) (obox (0 : Space d) (3/2)) 0
    (HigherDimLFPP.e₁ d) with hDsh
  set factor : ℝ := 2 * ((6 * D + 15 : ℕ) : ℝ) ^ d * (r * (K0 * B j)) / r *
    Real.exp (2 * ξ * (δ * m)) with hfactor
  set Dp : Ω → ℝ := fun ω => lfppDistOn ξ (fun z => F j m ω z + G j m ω z)
    (obox (0 : Space d) 2) 0 (HigherDimLFPP.e₁ d) with hDp
  have hρm0 : 0 ≤ ρm m := by rw [hρm]; positivity
  have hρm_eq : ρm m = 6 * (1 + (m:ℝ)) ^ 2 * r := by
    rw [hρm, hr_eq]; norm_cast
  have hboxρ : ∀ (c w : Space d), w ∈ obox c (((D : ℝ) + 4) * r) →
      w ∈ HigherDimLFPP.Osc.box c (ρm m) := by
    intro c w hw i
    rw [hρm_eq]
    have hwi := (hw i).le
    have : ((D : ℝ) + 4) * r ≤ 6 * (1 + (m:ℝ)) ^ 2 * r := by
      rw [hDreal]; nlinarith
    linarith
  have hpath : ∀ ω ∈ E, Dp ω ≤ factor * Dsh ω +
      mass 0 ω * Real.exp (ξ * (supH 0 ω + δ * m)) +
      mass (e1Site d m) ω * Real.exp (ξ * (supH (HigherDimLFPP.e₁ d) ω + δ * m)) := by
    intro ω hω
    obtain ⟨⟨hωS, hωO⟩, hωD⟩ := hω
    have hGoodEq : Good ω = {z | ω ∈ Lab j m z} := by
      ext z; simp only [hGood, mem_setOf_eq, mem_compl_iff, not_not]
    have hs : SmallClusters (Good ω) (2 * (1 + m) ^ 2) := by rw [hGoodEq]; exact hωS
    exact upper_pathwise_on_event hd2 hξ.le hδ.le (by have := hB j; positivity)
      (F j m ω) (G j m ω) (H m ω) (hGoodf ω) hs hmesh20
      (fun z hz hzg v' hv' => by
        have hmem : ω ∈ Lab j m z := by rw [hGoodEq] at hzg; exact hzg
        rcases hmem with hout | hall
        · exact absurd hz hout
        · exact hall v' hv')
      (fun w hw => not_lt.mp (fun h => hωD ⟨w, hw, h⟩))
      (fun x hx y hy hxy => not_lt.mp (fun h => hωO ⟨x, hx, y, hy, hxy, h⟩))
  -- measurability
  have hDpm : Measurable Dp := by
    have h := HigherDimLFPP.measurable_lfppDistOn
      (fun ω => (F j m ω).continuous.add (G j m ω).continuous)
      (fun z => ((continuous_eval_const z).measurable.comp (hFm j m)).add
        ((continuous_eval_const z).measurable.comp (hGm j m)))
      (DGZ.isOpen_obox (0 : Space d) 2) ξ 0 (HigherDimLFPP.e₁ d)
    exact h
  have hDshm : Measurable Dsh :=
    (measurable_lfppDistOn_continuousMap (DGZ.isOpen_obox _ _) ξ _ _).comp (hHm m)
  have hmassm : ∀ v, Measurable (mass v) := fun v =>
    measurable_fineRepairMass hd2 ξ r (F j m) (hFm j m) Good hGoodm hGoodf v
  have hsupHm : ∀ v, Measurable (supH v) := fun v =>
    (s07_measurable_iSup_box v hρm0).comp (hHm m)
  have hmass0 : ∀ v ω, 0 ≤ mass v ω := fun v ω => fineRepairMass_nonneg _ _ _ _ _ _ _ _
  have hDsh0 : ∀ ω, 0 ≤ Dsh ω := fun ω => lfppDistOn_nonneg _ _ _ _ _
  have hfactor0 : 0 ≤ factor := by rw [hfactor]; have := hB j; positivity
  -- the moment assembly
  have hasm := upper_comparison_moment_assembly P hEm
    (D := fun ω => ENNReal.ofReal (Dp ω))
    (M := fun ω => ENNReal.ofReal (factor * Dsh ω))
    (S₀ := fun ω => ENNReal.ofReal (mass 0 ω * Real.exp (ξ * (supH 0 ω + δ * m))))
    (S₁ := fun ω => ENNReal.ofReal (mass (e1Site d m) ω *
      Real.exp (ξ * (supH (HigherDimLFPP.e₁ d) ω + δ * m))))
    (V := fun ω => ENNReal.ofReal (Dp ω))
    ((hDshm.const_mul factor).ennreal_ofReal.aemeasurable)
    (((hmassm 0).mul (((hsupHm 0).add_const _).const_mul ξ).exp).ennreal_ofReal.aemeasurable)
    (((hmassm _).mul (((hsupHm _).add_const _).const_mul ξ).exp).ennreal_ofReal.aemeasurable)
    hDpm.ennreal_ofReal.aemeasurable hp (by linarith)
    (fun ω hω => by
      have h := hpath ω hω
      rw [← ENNReal.ofReal_add (mul_nonneg hfactor0 (hDsh0 ω))
          (mul_nonneg (hmass0 _ ω) (Real.exp_pos _).le),
        ← ENNReal.ofReal_add (by have := hDsh0 ω; have := hmass0 0 ω; positivity)
          (mul_nonneg (hmass0 _ ω) (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal h)
    (fun ω _ => le_rfl)
  -- identification with the actual cutoff field
  have hae : ∀ᵐ ω ∂P, HigherDimLFPP.lfppDistance d ξ (fun x => X (j+m) ω x) = Dp ω := by
    filter_upwards [hSplit.2.1 j m] with ω hω
    rw [HigherDimLFPP.lfppDistance_eq_lfppDistOn, ← obox_two_eq_cube]
    congr 1
    funext z
    exact (hω z).trans (add_comm _ _)
  have hlhs : (∫⁻ ω, ENNReal.ofReal (HigherDimLFPP.lfppDistance d ξ
      (fun x => X (j+m) ω x)) ^ p ∂P) = ∫⁻ ω, ENNReal.ofReal (Dp ω) ^ p ∂P :=
    lintegral_congr_ae (by filter_upwards [hae] with ω hω; rw [hω])
  -- (i) the main term
  have hM : (∫⁻ ω, ENNReal.ofReal (factor * Dsh ω) ^ p ∂P) ≤
      ENNReal.ofReal (Ka * B j ^ p * Real.exp (T * m)) := by
    have hint := hSharp.1 m
    have heq : (fun ω => ENNReal.ofReal (factor * Dsh ω) ^ p) =
        fun ω => ENNReal.ofReal (factor ^ p * Dsh ω ^ p) := by
      funext ω
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hfactor0 (hDsh0 ω)) hp.le,
        Real.mul_rpow hfactor0 (hDsh0 ω)]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
      (ae_of_all _ fun ω => by have := hDsh0 ω; positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_const_mul]
    have hsh := hsharp m
    have hBj := hB j
    have hfac : factor ≤ 2 * 27 ^ d * Lp * K0 * B j * Real.exp (ε * L2 / 2 * m) := by
      have hcast : ((6 * D + 15 : ℕ) : ℝ) ≤ 27 * (1 + (m:ℝ)) ^ 2 := by
        push_cast; rw [hDreal]; nlinarith
      have hpow : ((6 * D + 15 : ℕ) : ℝ) ^ d ≤ 27 ^ d * (Lp * Real.exp (ε * L2 / 4 * m)) := by
        calc ((6 * D + 15 : ℕ) : ℝ) ^ d ≤ (27 * (1 + (m:ℝ)) ^ 2) ^ d :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hcast d
          _ = 27 ^ d * (1 + (m:ℝ)) ^ (2 * d) := by rw [mul_pow, ← pow_mul]
          _ ≤ 27 ^ d * (Lp * Real.exp (ε * L2 / 4 * m)) :=
              mul_le_mul_of_nonneg_left (hpoly m) (by positivity)
      have hexp : Real.exp (2 * ξ * (δ * m)) = Real.exp (ε * L2 / 4 * m) := by
        congr 1; rw [← mul_assoc, h2ξδ]
      have hfeq : factor = 2 * ((6 * D + 15 : ℕ) : ℝ) ^ d * (K0 * B j) *
          Real.exp (2 * ξ * (δ * m)) := by
        rw [hfactor]; field_simp
      rw [hfeq, hexp]
      calc 2 * ((6 * D + 15 : ℕ) : ℝ) ^ d * (K0 * B j) * Real.exp (ε * L2 / 4 * m)
          ≤ 2 * (27 ^ d * (Lp * Real.exp (ε * L2 / 4 * m))) * (K0 * B j) *
              Real.exp (ε * L2 / 4 * m) := by gcongr
        _ = 2 * 27 ^ d * Lp * K0 * B j * (Real.exp (ε * L2 / 4 * m) *
              Real.exp (ε * L2 / 4 * m)) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring
    have hfacp : factor ^ p ≤ (2 * 27 ^ d * Lp * K0) ^ p * B j ^ p *
        Real.exp (p * (ε * L2 / 2) * m) := by
      refine (Real.rpow_le_rpow hfactor0 hfac hp.le).trans (le_of_eq ?_)
      rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
        Real.mul_rpow (by positivity) hBj.le, ← Real.exp_mul]
      congr 2; ring
    calc factor ^ p * ∫ ω, (lfppDistOn ξ (H m ω) (obox (0 : Space d) (3/2)) 0
          (HigherDimLFPP.e₁ d)) ^ p ∂P
        ≤ factor ^ p * (Cs * Real.exp (p * ((-(1 - ξ * Q) * L2 + ε * L2 / 2) * m))) :=
          mul_le_mul_of_nonneg_left hsh (Real.rpow_nonneg hfactor0 _)
      _ ≤ ((2 * 27 ^ d * Lp * K0) ^ p * B j ^ p * Real.exp (p * (ε * L2 / 2) * m)) *
          (Cs * Real.exp (p * ((-(1 - ξ * Q) * L2 + ε * L2 / 2) * m))) :=
          mul_le_mul_of_nonneg_right hfacp (by positivity)
      _ = Ka * B j ^ p * (Real.exp (p * (ε * L2 / 2) * m) *
          Real.exp (p * ((-(1 - ξ * Q) * L2 + ε * L2 / 2) * m))) := by rw [hKa]; ring
      _ = Ka * B j ^ p * Real.exp (T * m) := by
          rw [← Real.exp_add, hT, hχ]; congr 2; ring
  -- (ii) the two endpoint repairs
  have hedgeL : ∀ z z' : Zd d, LAdj z z' →
      (∫⁻ ω, ENNReal.ofReal (lfppDistOn ξ (F j m ω)
        (obox (latPt r z) (2 * r)) (latPt r z) (latPt r z')) ^ (2 * (2 * p)) ∂P) ≤
          ENNReal.ofReal (He4 * (B j * r) ^ (2 * (2 * p))) := by
    intro z z' hzz
    obtain ⟨i, neg, rfl⟩ := DGZ.exists_eq_nbr hzz
    rw [mul_comm (B j) r]
    exact hEdge4 j m z i neg
  have hS : ∀ (v : Zd d) (c : Space d), c ∈ ({0, HigherDimLFPP.e₁ d} : Set (Space d)) →
      (∫⁻ ω, ENNReal.ofReal (mass v ω * Real.exp (ξ * (supH c ω + δ * m))) ^ p ∂P) ≤
        ENNReal.ofReal (Kb * B j ^ p * Real.exp (T * m)) := by
    intro v c hc
    have hcs := lintegral_mul_rpow_le_cs P
      (f := fun ω => ENNReal.ofReal (mass v ω))
      (g := fun ω => ENNReal.ofReal (Real.exp (ξ * (supH c ω + δ * m))))
      (hmassm v).ennreal_ofReal.aemeasurable
      ((((hsupHm c).add_const _).const_mul ξ).exp.ennreal_ofReal.aemeasurable) hp
    have heq : (fun ω => ENNReal.ofReal (mass v ω * Real.exp (ξ * (supH c ω + δ * m))) ^ p) =
        fun ω => (ENNReal.ofReal (mass v ω) *
          ENNReal.ofReal (Real.exp (ξ * (supH c ω + δ * m)))) ^ p := by
      funext ω; rw [ENNReal.ofReal_mul (hmass0 v ω)]
    rw [heq]
    have hmb := hmass P (fun z => (Lab j m z)ᶜ) (fun z => (hLabm j m z).compl) (hLabFin j m)
      (hLabMarg j m) (hLabPB j m) hθ1 le_rfl hθ3 ξ r (F j m) (hFm j m) v (p := 2 * p)
      (by positivity) (by linarith) hHe4 (hB j).le hedgeL hrpos.le
    obtain ⟨hlocI, hlocB⟩ := (hloc m c hc).1
    have hexpb : (∫⁻ ω, ENNReal.ofReal (Real.exp (ξ * (supH c ω + δ * m))) ^ (2 * p) ∂P) ≤
        ENNReal.ofReal (Real.exp (2 * p * ξ * (δ * m)) *
          (Cl * (1 + (m:ℝ)) ^ bl * (2:ℝ) ^ ((2 * p * ξ) ^ 2 * (m:ℝ) / 2))) := by
      have heq2 : (fun ω => ENNReal.ofReal (Real.exp (ξ * (supH c ω + δ * m))) ^ (2 * p)) =
          fun ω => ENNReal.ofReal (Real.exp (2 * p * ξ * (δ * m)) *
            Real.exp (2 * p * ξ * supH c ω)) := by
        funext ω
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by positivity),
          ← Real.exp_mul, ← Real.exp_add]
        congr 2; ring
      rw [heq2, ← ofReal_integral_eq_lintegral_ofReal (hlocI.const_mul _)
        (ae_of_all _ fun ω => by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hlocB (Real.exp_pos _).le
    exact hcs.trans (ofReal_sqrt_mul_le (by have := hB j; positivity) (by positivity)
      (by have := hB j; positivity) hmb hexpb
      (endpoint_real_bound hp hξ (by nlinarith) hε hKm.le hHe4 hCl.le (hB j) hbl h2ξδ
        (hpolyb m)))
  -- (iii) the failure term
  obtain ⟨hint2, hle2⟩ := chain_moment_le hξ (u := 2 * p) (by positivity) (by linarith)
    (fun n x ω => X n ω x) (fun n ω => (X n ω).continuous) G F hSplit j m hm1
    (hgrowth j m).1 (hRef2 j).1
  have hnnJ : ∀ (k : ℕ) (ω : Ω), 0 ≤ HigherDimLFPP.lfppDistance d ξ (fun x => X k ω x) := by
    intro k ω
    rw [HigherDimLFPP.lfppDistance_eq_lfppDistOn]
    exact lfppDistOn_nonneg _ _ _ _ _
  have hchainB : (∫ ω, (HigherDimLFPP.lfppDistance d ξ (fun x => X (j+m) ω x)) ^ (2 * p) ∂P) ≤
      (2:ℝ) ^ m * Real.exp (Cg * ((m:ℝ) + 1)) * (H2 * B j ^ (2 * p)) := by
    refine hle2.trans ?_
    have h0 : 0 ≤ ∫ ω, (HigherDimLFPP.lfppDistance d ξ (fun x => X j ω x)) ^ (2 * p) ∂P :=
      integral_nonneg (fun ω => Real.rpow_nonneg (hnnJ j ω) _)
    have hW0 : 0 ≤ ∫ ω, Real.exp (2 * p * ξ * s07_coarseSup (G j m ω)) ∂P :=
      integral_nonneg (fun ω => (Real.exp_pos _).le)
    have hg := (hgrowth j m).2
    have hr2 := (hRef2 j).2
    have h2m : (0:ℝ) ≤ 2 ^ m := by positivity
    calc (2:ℝ) ^ m * (∫ ω, Real.exp (2 * p * ξ * s07_coarseSup (G j m ω)) ∂P) *
          (∫ ω, (HigherDimLFPP.lfppDistance d ξ (fun x => X j ω x)) ^ (2 * p) ∂P)
        ≤ (2:ℝ) ^ m * Real.exp (Cg * ((m:ℝ) + 1)) *
          (∫ ω, (HigherDimLFPP.lfppDistance d ξ (fun x => X j ω x)) ^ (2 * p) ∂P) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg h2m) h0
      _ ≤ (2:ℝ) ^ m * Real.exp (Cg * ((m:ℝ) + 1)) * (H2 * B j ^ (2 * p)) :=
          mul_le_mul_of_nonneg_left hr2 (by positivity)
  have hV : (∫⁻ ω, ENNReal.ofReal (Dp ω) ^ (2 * p) ∂P) ≤
      ENNReal.ofReal ((2:ℝ) ^ m * Real.exp (Cg * ((m:ℝ) + 1)) * (H2 * B j ^ (2 * p))) := by
    have hcongr : (∫⁻ ω, ENNReal.ofReal (Dp ω) ^ (2 * p) ∂P) =
        ∫⁻ ω, ENNReal.ofReal ((HigherDimLFPP.lfppDistance d ξ
          (fun x => X (j+m) ω x)) ^ (2 * p)) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hae] with ω hω
      rw [← hω, ENNReal.ofReal_rpow_of_nonneg (hnnJ (j+m) ω) (by positivity)]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint2
      (ae_of_all _ (fun ω => Real.rpow_nonneg (hnnJ (j+m) ω) _))]
    exact ENNReal.ofReal_le_ofReal hchainB
  have hFail : (P Eᶜ) ^ (1 / 2 : ℝ) * (∫⁻ ω, ENNReal.ofReal (Dp ω) ^ (2 * p) ∂P) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal (Kc * B j ^ p * Real.exp (T * m)) := by
    have hBj := hB j
    have hqf0 : 0 ≤ qf := (Real.exp_pos _).le
    exact ofReal_sqrt_mul_le (by positivity) (by positivity) (by positivity) hPE hV
      (failure_real_bound hH2 (hB j) hC3pos.le (hSfb m))
  -- conclusion
  rw [hlhs]
  refine hasm.trans ?_
  have hBp : 0 ≤ B j ^ p * Real.exp (T * m) := by have := hB j; positivity
  have hKaB : 0 ≤ Ka * B j ^ p * Real.exp (T * m) := by rw [mul_assoc]; exact mul_nonneg hKa0.le hBp
  have hKbB : 0 ≤ Kb * B j ^ p * Real.exp (T * m) := by rw [mul_assoc]; exact mul_nonneg hKb0 hBp
  have hKcB : 0 ≤ Kc * B j ^ p * Real.exp (T * m) := by rw [mul_assoc]; exact mul_nonneg hKc0 hBp
  calc _ ≤ ENNReal.ofReal (Ka * B j ^ p * Real.exp (T * m)) +
        ENNReal.ofReal (Kb * B j ^ p * Real.exp (T * m)) +
        ENNReal.ofReal (Kb * B j ^ p * Real.exp (T * m)) +
        ENNReal.ofReal (Kc * B j ^ p * Real.exp (T * m)) := by
        gcongr
        · exact hS 0 0 (by simp)
        · exact hS (e1Site d m) (HigherDimLFPP.e₁ d) (by simp)
    _ = ENNReal.ofReal ((Ka + 2 * Kb + Kc) * B j ^ p * Real.exp (T * m)) := by
        rw [← ENNReal.ofReal_add hKaB hKbB, ← ENNReal.ofReal_add (add_nonneg hKaB hKbB) hKbB,
          ← ENNReal.ofReal_add (add_nonneg (add_nonneg hKaB hKbB) hKbB) hKcB]
        congr 1; ring

/-- **SV-07.11, Lemma 7.3 / (7.5).** For every `ε > 0` there is `K_ε > 0`
with `A_{j+m} ≤ K_ε B_j 2^{-(χ-ε)m}` for all `j, m ≥ 0`, `χ = 1 - ξQ`.
Here `B` is any positive envelope dominating `A` (the combined envelope of
(7.1) in the source wrapper) whose fine edges and reference geometry carry
the uniform `2p`/`4p` normalized moments of SV-07.7. -/
theorem coarse_upper_moment_comparison
    {d : ℕ} (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (X H : ℕ → Ω → C(Space d, ℝ)) (hXm : ∀ n, Measurable (X n))
    (hHm : ∀ n, Measurable (H n))
    (G F : ℕ → ℕ → Ω → C(Space d, ℝ))
    (hSplit : S02ExactIndependentSplitInput P (fun n x ω => X n ω x)
      (fun n ω => (X n ω).continuous) G F)
    (hFR : S02FineFiniteRangeInput P F)
    (hOsc : E21PolynomialOscillationInput P (fun k x ω => H k ω x))
    (hDev : S02CoarseSharpDeviationInput P G H)
    (hLocalSup : E21LocalSupMomentInput P (fun k x ω => H k ω x) (fun k x ω => X k ω x))
    (hGrowth : S02CoarseSupGrowthInput P G)
    (hBounded : S02BoundedCoarseSupInput P G)
    {ξ Q p : ℝ} (hξ : 0 < ξ) (hp : 0 < p) (hp8 : p < 1/8) (hpQ : 8 * p * ξ < Q)
    (hSharp : S06PointMomentRateInput P H ξ p Q (obox (0 : Space d) (3/2)) 0
      (HigherDimLFPP.e₁ d))
    (hMoment : S06ReferenceMomentInput P (fun n x ω => X n ω x) ξ p Q)
    (B : ℕ → ℝ) (hB : ∀ n, 0 < B n)
    (hAB : ∀ n, referencePointMoment P ξ p (fun n x ω => X n ω x) n ≤ B n)
    {He2 He4 H2 : ℝ} (hHe2 : 0 ≤ He2) (hHe4 : 0 ≤ He4) (hH2 : 0 ≤ H2)
    (hEdge2 : ∀ (j m : ℕ) (z : Zd d) (i : Fin d) (neg : Bool),
      (∫⁻ ω, ENNReal.ofReal (lfppDistOn ξ (F j m ω) (obox (latPt (rscale m) z) (2 * rscale m))
        (latPt (rscale m) z) (latPt (rscale m) (DGZ.nbr z i neg))) ^ (2 * p) ∂P) ≤
        ENNReal.ofReal (He2 * (rscale m * B j) ^ (2 * p)))
    (hEdge4 : ∀ (j m : ℕ) (z : Zd d) (i : Fin d) (neg : Bool),
      (∫⁻ ω, ENNReal.ofReal (lfppDistOn ξ (F j m ω) (obox (latPt (rscale m) z) (2 * rscale m))
        (latPt (rscale m) z) (latPt (rscale m) (DGZ.nbr z i neg))) ^ (2 * (2 * p)) ∂P) ≤
        ENNReal.ofReal (He4 * (rscale m * B j) ^ (2 * (2 * p))))
    (hRef2 : ∀ j : ℕ,
      Integrable (fun ω => (HigherDimLFPP.lfppDistance d ξ (fun x => X j ω x)) ^ (2 * p)) P ∧
      (∫ ω, (HigherDimLFPP.lfppDistance d ξ (fun x => X j ω x)) ^ (2 * p) ∂P) ≤
        H2 * B j ^ (2 * p))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ j m : ℕ,
      referencePointMoment P ξ p (fun n x ω => X n ω x) (j+m) ≤
        K * B j * pow2 (-((1 - ξ * Q) - ε) * m) := by
  obtain ⟨M0, K1, hK1, hlarge⟩ := upper_moment_large hd X H hXm hHm G F hSplit hFR hOsc hDev
    hLocalSup hGrowth hξ hp hp8 hpQ hSharp B hB hHe2 hHe4 hH2 hEdge2 hEdge4 hRef2 hε
  obtain ⟨HM, hHM, hgap⟩ := pointMoment_bounded_gap hξ hp (by linarith)
    (fun n x ω => X n ω x) (fun n ω => (X n ω).continuous) G F hSplit hBounded hMoment M0
  set K : ℝ := max (K1 ^ (1 / p)) (HM * pow2 (|(1 - ξ * Q) - ε| * M0)) with hK
  have hKpos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hK1 _) (le_max_left _ _)
  refine ⟨K, hKpos, fun j m => ?_⟩
  have hBj := hB j
  by_cases hm : M0 ≤ m
  · have hl := hlarge j m hm
    have hnn : ∀ ω, 0 ≤ HigherDimLFPP.lfppDistance d ξ (fun x => X (j+m) ω x) := by
      intro ω
      rw [HigherDimLFPP.lfppDistance_eq_lfppDistOn]
      exact lfppDistOn_nonneg _ _ _ _ _
    have hint := hMoment.1 (j+m)
    have heq : (∫⁻ ω, ENNReal.ofReal (HigherDimLFPP.lfppDistance d ξ
        (fun x => X (j+m) ω x)) ^ p ∂P) =
        ENNReal.ofReal (∫ ω, (HigherDimLFPP.lfppDistance d ξ (fun x => X (j+m) ω x)) ^ p ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun ω => Real.rpow_nonneg (hnn ω) _)]
      apply lintegral_congr
      intro ω
      rw [ENNReal.ofReal_rpow_of_nonneg (hnn ω) hp.le]
    rw [heq] at hl
    have hRHS : 0 ≤ K1 * B j ^ p * Real.exp (-(p * ((1 - ξ*Q) - ε) * Real.log 2) * m) := by
      positivity
    have hI := (ENNReal.ofReal_le_ofReal_iff hRHS).mp hl
    have hI0 : 0 ≤ ∫ ω, (HigherDimLFPP.lfppDistance d ξ (fun x => X (j+m) ω x)) ^ p ∂P :=
      integral_nonneg fun ω => Real.rpow_nonneg (hnn ω) _
    show (∫ ω, (HigherDimLFPP.lfppDistance d ξ (fun x => X (j+m) ω x)) ^ p ∂P) ^ (1 / p) ≤ _
    calc (∫ ω, (HigherDimLFPP.lfppDistance d ξ (fun x => X (j+m) ω x)) ^ p ∂P) ^ (1 / p)
        ≤ (K1 * B j ^ p * Real.exp (-(p * ((1 - ξ*Q) - ε) * Real.log 2) * m)) ^ (1 / p) :=
          Real.rpow_le_rpow hI0 hI (by positivity)
      _ = K1 ^ (1 / p) * B j * pow2 (-((1 - ξ * Q) - ε) * m) := by
          have hpw : pow2 (-((1 - ξ * Q) - ε) * m) =
              Real.exp (-(p * ((1 - ξ*Q) - ε) * Real.log 2) * m * (1 / p)) := by
            rw [pow2, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
            congr 1
            field_simp
          rw [hpw, Real.mul_rpow (by positivity) (Real.exp_pos _).le,
            Real.mul_rpow hK1.le (by positivity), ← Real.rpow_mul hBj.le,
            mul_one_div_cancel hp.ne', Real.rpow_one, ← Real.exp_mul]
      _ ≤ K * B j * pow2 (-((1 - ξ * Q) - ε) * m) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hBj.le)
            (pow2_pos _).le
  · have hmM : m ≤ M0 := (not_le.mp hm).le
    have h1 := hgap j m hmM
    have h2 := hAB j
    have hpow : 1 ≤ pow2 (|(1 - ξ * Q) - ε| * M0) * pow2 (-((1 - ξ * Q) - ε) * m) := by
      rw [← pow2_add, pow2]
      apply Real.one_le_rpow (by norm_num)
      have hmr : (m:ℝ) ≤ M0 := by exact_mod_cast hmM
      have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
      have := le_abs_self ((1 - ξ * Q) - ε)
      have := neg_abs_le ((1 - ξ * Q) - ε)
      nlinarith [abs_nonneg ((1 - ξ * Q) - ε)]
    have hA0 : 0 ≤ referencePointMoment P ξ p (fun n x ω => X n ω x) j :=
      Real.rpow_nonneg (integral_nonneg fun ω => Real.rpow_nonneg (by
        rw [HigherDimLFPP.lfppDistance_eq_lfppDistOn]
        exact lfppDistOn_nonneg _ _ _ _ _) _) _
    calc referencePointMoment P ξ p (fun n x ω => X n ω x) (j+m)
        ≤ HM * B j := h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
      _ ≤ HM * B j * (pow2 (|(1 - ξ * Q) - ε| * M0) * pow2 (-((1 - ξ * Q) - ε) * m)) :=
          le_mul_of_one_le_right (by positivity) hpow
      _ = (HM * pow2 (|(1 - ξ * Q) - ε| * M0)) * B j * pow2 (-((1 - ξ * Q) - ε) * m) := by ring
      _ ≤ K * B j * pow2 (-((1 - ξ * Q) - ε) * m) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hBj.le)
            (pow2_pos _).le

/-- **SV-07.9 labels, verified.** With the label constant `K₀` fixed once
from the uniform `2p` edge moment (Markov), the actual upper fine labels
`meshGood ξ F_{j,m} 2⁻ᵐ (K₀ B_j) B₂` have marginal failure below the Peierls
threshold `θ^{(R_f+1)^d}`, finite range `R_f`, and finitely many bad sites,
uniformly in `j, m`. -/
theorem upper_labels_verified {d : ℕ} (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} (F : ℕ → ℕ → Ω → C(Space d, ℝ)) (hFm : ∀ j m, Measurable (F j m))
    (hFR : S02FineFiniteRangeInput P F) {ξ p He2 : ℝ} (hp : 0 < p) (hHe2 : 0 ≤ He2)
    (B : ℕ → ℝ) (hB : ∀ n, 0 < B n)
    (hEdge2 : ∀ (j m : ℕ) (z : Zd d) (i : Fin d) (neg : Bool),
      (∫⁻ ω, ENNReal.ofReal (lfppDistOn ξ (F j m ω) (obox (latPt (rscale m) z) (2 * rscale m))
        (latPt (rscale m) z) (latPt (rscale m) (DGZ.nbr z i neg))) ^ (2 * p) ∂P) ≤
        ENNReal.ofReal (He2 * (rscale m * B j) ^ (2 * p))) :
    ∃ (Rf : ℕ) (K0 : ℝ) (θ : ℝ≥0∞), 0 < K0 ∧ θ ≤ 1 ∧ (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹ ∧
      ∀ j m : ℕ,
        (∀ z, P (meshGood ξ (F j m) (rscale m) (K0 * B j) (obox (0 : Space d) 2) z)ᶜ ≤
          θ ^ ((Rf + 1) ^ d)) ∧
        ProductBound P (fun z => (meshGood ξ (F j m) (rscale m) (K0 * B j)
          (obox (0 : Space d) 2) z)ᶜ) Rf ∧
        (∀ ω, {z | ω ∈ (meshGood ξ (F j m) (rscale m) (K0 * B j)
          (obox (0 : Space d) 2) z)ᶜ}.Finite) := by
  obtain ⟨Rf, hRf⟩ := hFR
  set θ : ℝ≥0∞ := 2⁻¹ * ((3 : ℝ≥0∞) ^ d)⁻¹ with hθ
  have h3ne0 : ((3 : ℝ≥0∞) ^ d) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3netop : ((3 : ℝ≥0∞) ^ d) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have hθ3 : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹ := by
    rw [hθ, mul_left_comm, ENNReal.mul_inv_cancel h3ne0 h3netop, mul_one]
  have hθ1 : θ ≤ 1 := by
    rw [hθ]
    calc 2⁻¹ * ((3 : ℝ≥0∞) ^ d)⁻¹ ≤ 1 * 1 := by
          gcongr
          · exact ENNReal.inv_le_one.mpr (by norm_num)
          · exact ENNReal.inv_le_one.mpr (one_le_pow₀ (by norm_num))
      _ = 1 := one_mul 1
  have hθpos : θ ≠ 0 := by
    rw [hθ]; exact mul_ne_zero (by norm_num) (ENNReal.inv_ne_zero.mpr h3netop)
  have hθtop : θ ≠ ⊤ := by
    rw [hθ]; exact ENNReal.mul_ne_top (by norm_num) (ENNReal.inv_ne_top.mpr h3ne0)
  set εP : ℝ≥0∞ := θ ^ ((Rf + 1) ^ d) with hεP
  have hεPtop : εP ≠ ⊤ := ENNReal.pow_ne_top hθtop
  have hεPpos : 0 < εP.toReal := ENNReal.toReal_pos (pow_ne_zero _ hθpos) hεPtop
  set K0 : ℝ := max 1 ((2 * d * He2 / εP.toReal) ^ (1 / (2*p))) with hK0def
  have hK0 : 0 < K0 := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hmarg : ENNReal.ofReal (2 * d * (He2 / K0 ^ (2*p))) ≤ εP := by
    have hbase : 0 ≤ 2 * d * He2 / εP.toReal := by positivity
    have hK0pow : 2 * d * He2 / εP.toReal ≤ K0 ^ (2*p) := by
      have h1 : (2 * d * He2 / εP.toReal) ^ (1 / (2*p)) ≤ K0 := le_max_right _ _
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hbase _) h1 (by positivity : (0:ℝ) ≤ 2*p)
      rwa [← Real.rpow_mul hbase, one_div_mul_cancel (by positivity), Real.rpow_one] at h2
    have hK0p : 0 < K0 ^ (2*p) := Real.rpow_pos_of_pos hK0 _
    rw [← ENNReal.ofReal_toReal hεPtop]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_div_assoc, div_le_iff₀ hK0p]
    rw [div_le_iff₀ hεPpos] at hK0pow
    linarith
  have hW2 : obox (0 : Space d) 2 ⊆ HigherDimLFPP.DGZ.cbox 0 2 := fun w hw i => (hw i).le
  refine ⟨Rf, K0, θ, hK0, hθ1, hθ3, fun j m => ⟨fun z => ?_, ?_, fun ω => ?_⟩⟩
  · exact (upperLabel_marginal P ξ (F j m) (hFm j m) (rscale_pos m) (u := 2*p) (by positivity)
      hHe2 (hB j) hK0 (hEdge2 j m) (obox (0 : Space d) 2) z).trans hmarg
  · exact hRf j m _ (fun z => (meshGood_local ξ (F j m) (rscale_pos m) _ _ z).compl)
  · simpa only [mem_compl_iff] using
      meshGood_bad_finite ξ (F j m) (rscale_pos m) (K0 * B j) hW2 ω

end PositiveQMetric

#print axioms PositiveQMetric.lintegral_mul_rpow_le_cs
#print axioms PositiveQMetric.upper_moment_large
#print axioms PositiveQMetric.coarse_upper_moment_comparison
#print axioms PositiveQMetric.upper_labels_verified
