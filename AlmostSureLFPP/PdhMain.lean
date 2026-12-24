import AlmostSureLFPP.PdhTwo
import AlmostSureLFPP.NzrCharge

/-!
# D3 for the heat kernel: `main : Skel.StD3h`

* `conv_model`: the statement for the unit `m₀` and the metric `D₀` of `exists_mdl`: with the bumps of `PdhDet`, `loA ≤ liminf`, `limsup ≤ upB`, and `loA = upB` (`PdhTwo`).
* `units`: two units with limits of the same metrics have a convergent ratio, and the limits are proportional.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge TopologicalSpace
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric (IsNormalizedLGF addFun)
open SupercriticalLQGUniqueness (IsLFPPExponent IsStrongLQGMetric)
open AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Pdh

/-! ### Bumps -/

theorem exists_bump {r s t : ℝ} (hr : 0 < r) (h1 : r < s) (h2 : s < t) : ∃ χ : C(Space 2, ℝ), Bump r s t χ ∧ ∀ k : ℕ, (k : ℝ) • χ ∈ Dir.Csm 2 := by
  have hs := hr.trans h1
  have hK : IsCompact {x : Space 2 | s ≤ nrm x ∧ nrm x ≤ t} := by
    refine (HigherDimLQGMetric.DGZ.isCompact_cbox (0 : Space 2) t).of_isClosed_subset ((isClosed_le continuous_const continuous_nrm).inter (isClosed_le continuous_nrm continuous_const)) fun x hx => ?_
    exact (NonposCharge.Proofs.mem_cbox_zero_iff (hs.trans h2).le).2 hx.2
  have hb : Bornology.IsBounded {x : Space 2 | r < nrm x ∧ nrm x < t + 1} := by
    refine (HigherDimLQGMetric.DGZ.isCompact_cbox (0 : Space 2) (t + 1)).isBounded.subset fun x hx => ?_
    exact (NonposCharge.Proofs.mem_cbox_zero_iff (by linarith)).2 hx.2.le
  obtain ⟨φ, a0, a1, a2, a3⟩ := NonposCharge.Proofs.exists_test_bump hK ((isOpen_lt continuous_const continuous_nrm).inter (isOpen_lt continuous_nrm continuous_const)) hb fun x hx => ⟨h1.trans_le hx.1, hx.2.trans_lt (lt_add_one t)⟩
  refine ⟨⟨φ, φ.contDiff.continuous⟩, ⟨hr, h1, h2, a0, fun x hx => a3 x fun h => absurd h.1 (not_lt.2 hx), fun x hx hx' => a2 x ⟨hx, hx'⟩⟩, fun k => ⟨?_, ?_⟩⟩
  · exact (contDiff_const (c := (k : ℝ))).mul φ.contDiff
  · exact HasCompactSupport.mul_left (f := fun _ => (k : ℝ)) φ.hasCompactSupport

/-! ### The distances for the regularized fields -/

theorem pointPair_eq (ψ : ℝ) (φ : C(Space 2, ℝ)) : pointPair (weightedDistanceIn ψ φ) = NonposCharge.intDist (pathMet ψ φ) (obox 0 2) 0 e1 := by
  obtain ⟨h1, h2⟩ := mem_box one_lt_two
  exact (S04.weightedDistanceIn_eq_euclidean_weightedDistOn ψ φ (Nzr.isOpen_obox 0 2) 0 e1).trans (NonposCharge.Proofs.intDist_pathMet ψ φ h1 h2).symm

section
variable {ψ : ℝ} {hψ : ψ ∈ Ioi (0 : ℝ)} {q : ℝ} {D : LQGMetric.DistC → SupercriticalLQGUniqueness.LSCMetric} {m : Scale → ℝ}

/-- **The statement for the model.** -/
theorem conv_model (hq : IsLFPPExponent ⟨ψ, hψ⟩ q) (hD : IsStrongLQGMetric ⟨ψ, hψ⟩ q D) (M : Mdl ψ m (ofPlane D)) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → Distribution 2} (hh : IsNormalizedLGF h P)
    {X : Scale → Ω → C(Space 2, ℝ)} (hX : ∀ ε, Sqc.HV P h ε (X ε)) (ε : ℕ → Scale) (hε : Tendsto ε atTop Assembly.smallScales) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ ω ∂P, Assembly.EpiConverges (fun n p => ENNReal.ofReal (m (ε (s n)))⁻¹ * lfppDist ψ (X (ε (s n)) ω) p) (ofPlane D (h ω)) ∧
      Tendsto (fun n => ENNReal.ofReal (m (ε (s n)))⁻¹ * pointPair (weightedDistanceIn ψ (X (ε (s n)) ω))) atTop (𝓝 (pointPair (NonposCharge.intDist (ofPlane D (h ω)).toExtMetric))) := by
  have hψ0 : 0 < ψ := hψ
  have hL : IsLQGMetric ψ q (ofPlane D) := .plane hψ hD
  let η : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hη0 : ∀ n, 0 < η n := fun n => by positivity
  have hη1 : ∀ n, η n ≤ 1 := fun n => by have := Nat.cast_nonneg (α := ℝ) n; change 1 / ((n : ℝ) + 1) ≤ 1; rw [div_le_one (by positivity)]; linarith
  have hηe : ∀ x : ℝ, 0 < x → ∃ n, η n < x := fun x hx => exists_nat_one_div_lt hx
  choose χ hχ hχs using fun n => exists_bump (r := 2 - η n) (s := 2 - η n / 2) (t := 2) (by linarith [hη1 n]) (by linarith [hη0 n]) (by linarith [hη0 n])
  choose χ' hχ' hχs' using fun n => exists_bump (r := 2) (s := 2 + η n / 2) (t := 2 + η n) two_pos (by linarith [hη0 n]) (by linarith [hη0 n])
  let f : (ℕ ⊕ ℕ) × ℕ → C(Space 2, ℝ) := fun i => (i.2 : ℝ) • Sum.elim χ χ' i.1
  have hf : ∀ i, f i ∈ Dir.Csm 2 := by
    rintro ⟨n | n, k⟩
    · exact hχs n k
    · exact hχs' n k
  let e : (ℕ ⊕ ℕ) × ℕ ≃ ℕ := Denumerable.eqv _
  obtain ⟨s, hs, H⟩ := ae_weights hL M (f := fun i => f (e.symm i)) (fun i => hf _) P hh hX ε hε
  refine ⟨s, hs, ?_⟩
  filter_upwards [H, Kap.ae_regular hL hh, ae_cont_two hq hD hh] with ω h1 h2 h3
  obtain ⟨hepi, hw⟩ := h1
  refine ⟨hepi, ?_⟩
  have hc : ∀ n, 0 < (m (ε (s n)))⁻¹ := fun n => inv_pos.2 (M.pos _)
  have hpm : ∀ φ : C(Space 2, ℝ), lfppDist ψ φ = pathMet ψ φ := fun φ => funext fun p => (NonposCharge.pathMet_apply ψ φ p.1 p.2).symm
  have hW : ∀ a : ℕ ⊕ ℕ, WConv ψ (fun n => (m (ε (s n)))⁻¹) (fun n => X (ε (s n)) ω) (ofPlane D (h ω)).toExtMetric (Sum.elim χ χ' a) 0 e1 := fun a k => by
    obtain ⟨g, g1, g2⟩ := hw (e (a, k))
    rw [e.symm_apply_apply] at g1 g2
    refine ⟨g, g1, ?_⟩
    have e1 : wt ψ (ofPlane D (h ω)).toExtMetric (fun z => k * Sum.elim χ χ' a z) (0, e1) = expWeight ψ (f (a, k)) (ofPlane D (h ω)) (0, e1) :=
      h2.weylMet_apply (cont_exp ψ (continuous_const.mul (Sum.elim χ χ' a).continuous)) (fun _ => Real.exp_pos _) _
    rw [e1]
    simp only [hpm] at g2
    exact g2
  have n0 : nrm (0 : Space 2) = 0 := nrm_zero
  have hup : limsup (fun n => ENNReal.ofReal (m (ε (s n)))⁻¹ * NonposCharge.intDist (pathMet ψ (X (ε (s n)) ω)) (obox 0 2) 0 e1) atTop ≤ upB (ofPlane D (h ω)).toExtMetric 2 e1 := by
    refine le_iInf₂ fun r hr => ?_
    obtain ⟨n, hn⟩ := hηe (2 - r) (by linarith [hr.2])
    exact (limsup_le two_pos hψ0 h2 hc hepi (hχ n) (hW (.inl n)) (by rw [n0]; linarith [hη1 n])).trans (G_anti _ _ hr.1 (by linarith))
  have hlo : loA (ofPlane D (h ω)).toExtMetric 2 e1 ≤ liminf (fun n => ENNReal.ofReal (m (ε (s n)))⁻¹ * NonposCharge.intDist (pathMet ψ (X (ε (s n)) ω)) (obox 0 2) 0 e1) atTop := by
    refine iSup₂_le fun u hu => ?_
    obtain ⟨n, hn⟩ := hηe (u - 2) (by linarith)
    exact (G_anti _ _ (by linarith [hη0 n]) (by linarith)).trans (le_liminf hψ0 h2 (hχ' n) (hW (.inr n)) (by rw [n0]; linarith [hη0 n]))
  have ha : loA (ofPlane D (h ω)).toExtMetric 2 e1 ≤ G (ofPlane D (h ω)).toExtMetric 2 e1 := iSup₂_le fun u hu => G_anti _ _ two_pos hu.le
  have hb : G (ofPlane D (h ω)).toExtMetric 2 e1 ≤ upB (ofPlane D (h ω)).toExtMetric 2 e1 := le_iInf₂ fun r hr => G_anti _ _ hr.1 hr.2.le
  simp only [pointPair_eq]
  exact tendsto_of_le_liminf_of_limsup_le ((hb.trans h3).trans hlo) (hup.trans (h3.trans ha))

end

/-! ### Units -/

theorem ratio_low {ρ y : ℕ → ℝ≥0∞} {a b : ℝ≥0∞} (hb : b ≠ 0) (hb' : b ≠ ∞) (hy : Tendsto y atTop (𝓝 b)) (h : a ≤ liminf (fun n => ρ n * y n) atTop) : a / b ≤ liminf ρ atTop := by
  have h1 : liminf (fun n => (y n)⁻¹) atTop = b⁻¹ := (((continuous_inv (G := ℝ≥0∞)).tendsto b).comp hy).liminf_eq
  rw [div_eq_mul_inv, ← h1]
  refine (mul_le_mul_left h _).trans (ENNReal.le_liminf_mul.trans (le_of_eq (liminf_congr ?_)))
  filter_upwards [hy.eventually (isOpen_compl_singleton.mem_nhds hb), hy.eventually (isOpen_compl_singleton.mem_nhds hb')] with n h2 h3
  change ρ n * y n * (y n)⁻¹ = ρ n
  rw [mul_assoc, ENNReal.mul_inv_cancel h2 h3, mul_one]

theorem units {T : ℕ → Space 2 × Space 2 → ℝ≥0∞} {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) {D D₀ : Space 2 × Space 2 → ℝ≥0∞} (h : Assembly.EpiConverges (fun n p => ENNReal.ofReal (a n) * T n p) D)
    (h₀ : Assembly.EpiConverges (fun n p => ENNReal.ofReal (b n) * T n p) D₀) {p : Space 2 × Space 2} (h1 : D p ≠ 0) (h2 : D p ≠ ∞) (h3 : D₀ p ≠ 0) (h4 : D₀ p ≠ ∞) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => ENNReal.ofReal (a n / b n)) atTop (𝓝 (ENNReal.ofReal c)) ∧ ∀ x, D x = ENNReal.ofReal c * D₀ x := by
  -- `D ≤ ρ D₀` for the limits `ρ` of the ratio, in one direction and in the other
  have key : ∀ {a b : ℕ → ℝ} (_ : ∀ n, 0 < a n) (_ : ∀ n, 0 < b n) {D D₀ : Space 2 × Space 2 → ℝ≥0∞} (_ : Assembly.EpiConverges (fun n p => ENNReal.ofReal (a n) * T n p) D) (_ : Assembly.EpiConverges (fun n p => ENNReal.ofReal (b n) * T n p) D₀)
      (x : Space 2 × Space 2), ∃ y : ℕ → ℝ≥0∞, Tendsto y atTop (𝓝 (D₀ x)) ∧ D x ≤ liminf (fun n => ENNReal.ofReal (a n / b n) * y n) atTop := by
    intro a b ha hb D D₀ h h₀ x
    obtain ⟨z, hz, hy⟩ := h₀.2 x
    refine ⟨_, hy, (h.1 z x hz).trans (le_of_eq ?_)⟩
    congr 1
    funext n
    rw [← mul_assoc, ← ENNReal.ofReal_mul (div_pos (ha n) (hb n)).le, div_mul_cancel₀ _ (hb n).ne']
  have hinv : ∀ n, ENNReal.ofReal (b n / a n) = (ENNReal.ofReal (a n / b n))⁻¹ := fun n => by rw [← ENNReal.ofReal_inv_of_pos (div_pos (ha n) (hb n)), inv_div]
  set ρ : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (a n / b n) with hρ
  have hr0 : D p / D₀ p ≠ 0 := (ENNReal.div_pos h1 h4).ne'
  have hrt : D p / D₀ p ≠ ∞ := ENNReal.div_ne_top h2 h3
  have hlow : D p / D₀ p ≤ liminf ρ atTop := by
    obtain ⟨y, hy, hle⟩ := key ha hb h h₀ p
    exact ratio_low h3 h4 hy hle
  have hupp : limsup ρ atTop ≤ D p / D₀ p := by
    obtain ⟨y, hy, hle⟩ := key hb ha h₀ h p
    simp only [hinv] at hle
    have h5 := ratio_low h1 h2 hy hle
    have h6 : liminf (fun n => (ENNReal.ofReal (a n / b n))⁻¹) atTop = (limsup ρ atTop)⁻¹ := (ENNReal.inv_limsup (x := ρ) (l := atTop)).symm
    rw [h6, ENNReal.le_inv_iff_le_inv, ENNReal.inv_div (.inl h2) (.inl h1)] at h5
    exact h5
  have hlim : Tendsto ρ atTop (𝓝 (D p / D₀ p)) := tendsto_of_le_liminf_of_limsup_le hlow hupp
  refine ⟨(D p / D₀ p).toReal, ENNReal.toReal_pos hr0 hrt, by rwa [ENNReal.ofReal_toReal hrt], fun x => ?_⟩
  rw [ENNReal.ofReal_toReal hrt]
  refine le_antisymm ?_ ?_
  · obtain ⟨y, hy, hle⟩ := key ha hb h h₀ x
    exact hle.trans (ENNReal.Tendsto.mul hlim (.inl hr0) hy (.inr hrt)).liminf_eq.le
  · obtain ⟨y, hy, hle⟩ := key hb ha h₀ h x
    simp only [hinv] at hle
    have h5 := hle.trans (ENNReal.Tendsto.mul (((continuous_inv (G := ℝ≥0∞)).tendsto _).comp hlim) (.inl (ENNReal.inv_ne_zero.2 hrt)) hy (.inr (ENNReal.inv_ne_top.2 hr0))).liminf_eq.le
    refine (mul_le_mul_right h5 _).trans (le_of_eq ?_)
    rw [← mul_assoc, ENNReal.mul_inv_cancel hr0 hrt, one_mul]

/-- **D3 (points), heat kernel, `d = 2`** -/
theorem main : Skel.StD3h := by
  intro ψ q D hch hD Ω _ P _ h hh X hX m hm H ε hε
  rcases hch with ⟨h3, -⟩ | ⟨-, hψ, hq⟩
  · omega
  cases hD with
  | higher _ hd _ => omega
  | @plane hψ' E hE =>
  obtain ⟨m₀, E₀, hE₀, M⟩ := exists_mdl hψ hq
  obtain ⟨s, hs, H₁⟩ := H ε hε
  obtain ⟨v, hv, H₂⟩ := conv_model hq hE₀ M P hh hX.version (fun n => ε (s n)) (hε.comp hs.tendsto_atTop)
  refine ⟨s ∘ v, hs.comp hv, ?_⟩
  filter_upwards [H₁, H₂, ae_G_lt_top hq hE one_lt_two hh, ae_G_lt_top hq hE₀ one_lt_two hh, Kap.ae_regular (.plane hψ' hE) hh, Kap.ae_regular (.plane hψ hE₀) hh] with ω h1 h2 h3 h4 h5 h6
  have h7 := Skel.tendsto_scT.2 ((Skel.tendsto_scT.1 h1).comp hv.tendsto_atTop)
  have hne : (0 : Space 2) ≠ e1 := fun h => by have := congrArg nrm h; rw [nrm_zero, nrm_e1] at this; exact zero_ne_one this
  have hpos : ∀ F : LSCMetric (Space 2), F (0, e1) ≠ 0 := fun F h => hne (F.2.1.2.1 _ _ h)
  have hfin : ∀ {F : LSCMetric (Space 2)}, IsLocallyRegular F.toExtMetric → G F.toExtMetric 2 e1 < ∞ → F (0, e1) ≠ ∞ := fun {F} hF hG => by
    refine (lt_of_le_of_lt ?_ hG).ne
    have := NonposCharge.Proofs.intDist_anti F.toExtMetric (subset_univ (obox (0 : Space 2) 2)) 0 e1
    rwa [dist_univ hF] at this
  obtain ⟨c, hc, h8, h9⟩ := units (fun n => inv_pos.2 (hm _)) (fun n => inv_pos.2 (M.pos _)) h7 h2.1 (hpos _) (hfin h5 h3) (hpos _) (hfin h6 h4)
  have h10 := ENNReal.Tendsto.mul h8 (.inl (ENNReal.ofReal_pos.2 hc).ne') h2.2 (.inr ENNReal.ofReal_ne_top)
  have h11 : pointPair (AllChargeCovariance.intDist (ofPlane E (h ω)).toExtMetric) = ENNReal.ofReal c * pointPair (NonposCharge.intDist (ofPlane E₀ (h ω)).toExtMetric) := by
    rw [Nzr.intDist_of_eq (D := (ofPlane E₀ (h ω)).toExtMetric) hc fun x y => h9 (x, y)]; rfl
  change Tendsto _ atTop (𝓝 (pointPair (AllChargeCovariance.intDist (ofPlane E (h ω)).toExtMetric)))
  rw [h11]
  refine h10.congr fun n => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (div_pos (inv_pos.2 (hm _)) (inv_pos.2 (M.pos _))).le, div_mul_cancel₀ _ (inv_pos.2 (M.pos _)).ne']
  rfl

end AlmostSureLFPP.Pdh
