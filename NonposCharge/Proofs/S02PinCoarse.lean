import NonposCharge.Proofs.S02PinTail
import NonposCharge.Proofs.S02IndScale
import NonposCharge.Proofs.S02Ind
import NonposCharge.Proofs.S02Band

/-!
# Lemma 2.24 (`lem:coarsefield`): coarse fields at a label

By scaling, `c_{z,j}(x) = H'_{-j,0}(x) - H'_{-j,0}(0)`, where `H'` is computed from the rescaled noise. The vectors of the partial derivatives of `H'_{-j,0}` are
the restrictions to the scales `(1, 2^j)` of the vectors `gradVec K i x` of the partial derivatives of `g`. So one bound for `gradVec` gives (a),
uniformly in `z` and `j`, and (b).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox)
open scoped ENNReal NNReal RealInnerProductSpace

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- The vector of `∂_i g(x)`: `1_{u ≥ 1} u^{-1-(d+1)/2} (∂_i K)((x-y)/u)`. -/
def gradVec (K : NoiseKernel d) (i : Fin d) (x : Space d) : WhiteNoiseIndex d :=
  coarseDerivativeVector K 0 (fun _ => coarseCoordinate i) x

theorem coeFn_gradVec (K : NoiseKernel d) (i : Fin d) (x : Space d) :
    (gradVec K i x : ℝ × Space d → ℝ) =ᵐ[volume]
      weightedScaleRepresentative (fun z => fderiv ℝ K.1 z (coarseCoordinate i)) 0 x := by
  have h : kernelDerivative K (0 + 1) (fun _ => coarseCoordinate i) = fun z => fderiv ℝ K.1 z (coarseCoordinate i) :=
    funext fun z => iteratedFDeriv_one_apply (𝕜 := ℝ) (f := K.1) (x := z) _
  rw [← h]
  exact coeFn_coarseDerivativeVector K 0 _ x

/-- One Lipschitz constant for all `gradVec K i` on a cube. -/
theorem exists_gradVec_bound (K : NoiseKernel d) {R : ℝ} (hR : 0 ≤ R) :
    ∃ A : ℝ, 0 < A ∧ (∀ i, ∀ x ∈ cbox (0 : Space d) R, ∀ y ∈ cbox (0 : Space d) R,
      ‖gradVec K i x - gradVec K i y‖ ≤ A * ‖x - y‖) ∧ ∀ i, ‖gradVec K i 0‖ ≤ A := by
  choose L ρ hρ h using fun i : Fin d => exists_coarseDerivativeVector_local_bound K 0 (fun _ => coarseCoordinate i)
  set a : Fin d → ℝ := fun i => L i * ‖coarseEnvelopeVector (d := d) (√(d : ℝ) * R + ρ i)‖ with ha
  have ha0 : ∀ i, 0 ≤ a i := fun i => mul_nonneg (L i).2 (norm_nonneg _)
  have h1 : ∀ i, a i ≤ ∑ i, a i := fun i => Finset.single_le_sum (fun i _ => ha0 i) (Finset.mem_univ i)
  have h2 : ∀ i, ‖gradVec K i 0‖ ≤ ∑ i, ‖gradVec K i 0‖ := fun i =>
    Finset.single_le_sum (f := fun i => ‖gradVec K i 0‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)
  have h3 : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => ha0 i
  have h4 : 0 ≤ ∑ i, ‖gradVec K i 0‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  refine ⟨∑ i, a i + ∑ i, ‖gradVec K i 0‖ + 1, by positivity, fun i x hx y hy => ?_, fun i => by linarith [h2 i]⟩
  refine (h i _ x y (norm_le_of_mem_cbox hR hx) (norm_le_of_mem_cbox hR hy)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by linarith [h1 i]) (norm_nonneg _)

/-- The derivative of `x ↦ k_{s,0,x}` is the restriction of `gradVec` to the scales `(1, 2^{-s})`. -/
theorem fderiv_bandKer_ae (K : NoiseKernel d) (s : ℝ) (i : Fin d) (x : Space d) :
    ((fderiv ℝ (bandKer K s 0) x (coarseCoordinate i) : WhiteNoiseIndex d) : ℝ × Space d → ℝ) =ᵐ[volume]
      fun p => (Ioo 1 ((2 : ℝ) ^ (-s))).indicator (fun _ => gradVec K i x p) p.1 := by
  rw [bandKer_eq_bandLp, congrFun (fderiv_bandLp _ _ _ (isBump_kernel K) (coarseCoordinate i)) x]
  filter_upwards [coeFn_bandLp (two_rpow_pos (-0)) ((2 : ℝ) ^ (-s)) (-((d : ℝ) + 1) / 2 - 1)
    ((isBump_kernel K).dir (coarseCoordinate i)) x, coeFn_gradVec K i x] with p h1 h2
  rw [h1, h2, bandFun, neg_zero, Real.rpow_zero]
  by_cases hp : p.1 ∈ Ioo 1 ((2 : ℝ) ^ (-s))
  · have hu : 0 < p.1 := one_pos.trans hp.1
    rw [indicator_of_mem hp, indicator_of_mem hp, weightedScaleRepresentative, indicator_of_mem (mem_Ici.2 hp.1.le),
      HigherDimLFPP.scaleKernel, ← mul_assoc, ← Real.rpow_add hu]
    congr 2
    push_cast
    ring
  · rw [indicator_of_notMem hp, indicator_of_notMem hp]

theorem norm_fderiv_bandKer_le (K : NoiseKernel d) (s : ℝ) (i : Fin d) (x : Space d) :
    ‖fderiv ℝ (bandKer K s 0) x (coarseCoordinate i)‖ ≤ ‖gradVec K i x‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [fderiv_bandKer_ae K s i x] with p h
  rw [h]
  exact norm_indicator_le_norm_self (fun _ => gradVec K i x p) p.1

theorem norm_fderiv_bandKer_sub_le (K : NoiseKernel d) (s : ℝ) (i : Fin d) (x y : Space d) :
    ‖fderiv ℝ (bandKer K s 0) x (coarseCoordinate i) - fderiv ℝ (bandKer K s 0) y (coarseCoordinate i)‖ ≤
      ‖gradVec K i x - gradVec K i y‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [fderiv_bandKer_ae K s i x, fderiv_bandKer_ae K s i y,
    Lp.coeFn_sub (fderiv ℝ (bandKer K s 0) x (coarseCoordinate i)) (fderiv ℝ (bandKer K s 0) y (coarseCoordinate i)),
    Lp.coeFn_sub (gradVec K i x) (gradVec K i y)] with p h1 h2 h3 h4
  rw [h3, h4, Pi.sub_apply, Pi.sub_apply, h1, h2]
  by_cases hp : p.1 ∈ Ioo 1 ((2 : ℝ) ^ (-s))
  · rw [indicator_of_mem hp, indicator_of_mem hp]
  · rw [indicator_of_notMem hp, indicator_of_notMem hp, sub_zero, norm_zero]; exact norm_nonneg _

section Noise

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}

/-- Versions of the partial derivatives of a band field. -/
theorem exists_band_partials (hW : IsWhiteNoise P W) (K : NoiseKernel d) (s : ℝ) {B : Space d → Ω → ℝ}
    (hBc : ∀ ω, Continuous fun x => B x ω) (hB : ∀ x, B x =ᵐ[P] W (bandKer K s 0 x)) :
    (∀ᵐ ω ∂P, Differentiable ℝ fun x => B x ω) ∧ ∃ Z : Fin d → Space d → Ω → ℝ, (∀ i ω, Continuous fun x => Z i x ω) ∧
      (∀ i x, Z i x =ᵐ[P] W (fderiv ℝ (bandKer K s 0) x (coarseCoordinate i))) ∧
      ∀ᵐ ω ∂P, ∀ i x, fderiv ℝ (fun y => B y ω) x (coarseCoordinate i) = Z i x ω := by
  have hu := contDiff_bandKer K s 0
  choose Z hZc _ hZ using fun i : Fin d =>
    exists_version_of_contDiff hW ((contDiff_dir hu (coarseCoordinate i)).of_le (by exact_mod_cast le_top))
  have hdiff : ∀ᵐ ω ∂P, Differentiable ℝ fun x => B x ω := by
    filter_upwards [ae_contDiff_of_contDiff hW hu hBc hB] with ω h
    exact h.differentiable (by simp)
  refine ⟨hdiff, Z, hZc, hZ, ?_⟩
  filter_upwards [hdiff, ae_all_iff.2 fun i =>
    ae_hasDerivAt hW (hu.of_le two_le_infty) (coarseCoordinate i) hBc hB (hZc i) (hZ i)] with ω h1 h2 i x
  have h3 : HasDerivAt (fun t : ℝ => B (x + t • coarseCoordinate i) ω)
      (fderiv ℝ (fun y => B y ω) x (coarseCoordinate i)) 0 := (h1 x).hasFDerivAt.hasLineDerivAt _
  exact h3.unique (h2 i x)

/-- Versions of the partial derivatives of `g`. -/
theorem exists_coarse_partials (hW : IsWhiteNoise P W) (K : NoiseKernel d) {g : Space d → Ω → ℝ}
    (hg : IsCoarseVersion P W K g) (hs : ∀ᵐ ω ∂P, Differentiable ℝ fun x => g x ω) :
    ∃ Z : Fin d → Space d → Ω → ℝ, (∀ i ω, Continuous fun x => Z i x ω) ∧ (∀ i x, Z i x =ᵐ[P] W (gradVec K i x)) ∧
      ∀ᵐ ω ∂P, ∀ i x, fderiv ℝ (fun y => g y ω) x (coarseCoordinate i) = Z i x ω := by
  choose Z hZc _ hZ using fun i : Fin d => exists_coarseDerivativeVersion hW K 0 (fun _ => coarseCoordinate i)
  choose D hDc _ hD using fun i : Fin d =>
    exists_coarseDQVersion hW K 0 (fun j => coarseCoordinate ((Fin.elim0 : Fin 0 → Fin d) j)) (coarseCoordinate i)
  refine ⟨Z, hZc, hZ, ?_⟩
  have h1 : ∀ᵐ ω ∂P, ∀ (i : Fin d) (x : Space d) (h : ℝ), g (x + h • coarseCoordinate i) ω - g x ω = h * D i x h ω :=
    ae_all_iff.2 fun i => ae_coarseJet_increment hW K 0 Fin.elim0 i hg.continuous hg.ae_eq (hDc i) (hD i)
  have h2 : ∀ᵐ ω ∂P, ∀ (i : Fin d) (x : Space d), D i x 0 ω = Z i x ω :=
    ae_all_iff.2 fun i => ae_coarseJet_DQ_zero K 0 Fin.elim0 i (hZc i) (fun x => by
      have hv : (fun j : Fin 1 => coarseCoordinate ((Fin.cons i Fin.elim0 : Fin 1 → Fin d) j)) =
          fun _ => coarseCoordinate i := by
        funext j; rw [Fin.fin_one_eq_zero j, Fin.cons_zero]
      simpa only [coarseJetVector, hv] using hZ i x) (hDc i) (hD i)
  filter_upwards [hs, h1, h2] with ω h0 h1 h2 i x
  have h3 : HasDerivAt (fun t : ℝ => g (x + t • coarseCoordinate i) ω)
      (fderiv ℝ (fun y => g y ω) x (coarseCoordinate i)) 0 := (h0 x).hasFDerivAt.hasLineDerivAt _
  refine h3.unique ?_
  have hc : Continuous fun t : ℝ => D i x t ω :=
    (hDc i ω).comp ((continuous_const : Continuous fun _ : ℝ => x).prodMk continuous_id)
  have hlim := hc.tendsto (0 : ℝ)
  rw [h2 i x] at hlim
  refine hasDerivAt_iff_tendsto_slope.2 ((hlim.mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ (0 : ℝ) := ht
  simp only [slope, sub_zero, zero_smul, add_zero, smul_eq_mul, vsub_eq_sub]
  rw [h1 i x t, inv_mul_cancel_left₀ ht0]

end Noise

theorem convex_cbox_zero (R : ℝ) : Convex ℝ (cbox (0 : Space d) R) := fun x hx y hy a b ha hb hab =>
  mem_cbox_zero.2 fun i => by
    have h1 := mem_cbox_zero.1 hx i
    have h2 := mem_cbox_zero.1 hy i
    calc |(a • x + b • y) i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * R + b * R := by gcongr
      _ = R := by rw [← add_mul, hab, one_mul]

section Setup

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `c_{z,j}` is independent of the family `(H_{j,j+ℓ})_{ℓ ≥ 0}`. -/
theorem coarseAt_indep (S : Setup K P) (z : Space d) (j : ℕ) :
    IndepFun (fun ω x => S.coarseAt z j x ω) (fun ω (l : ℝ≥0) x => S.H j (j + l) x ω) P := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h := S.whiteNoise.indepFun_of_ae_eq
    (fun x : Space d => bandKer K 0 j (z + (2 : ℝ) ^ (-(j : ℝ)) • x) - bandKer K 0 j z)
    (fun q : ℝ≥0 × Space d => bandKer K j (j + q.1) q.2)
    (fun x q => by rw [inner_sub_left, inner_bandKer_eq_zero K le_rfl, inner_bandKer_eq_zero K le_rfl, sub_zero])
    (X := fun x => S.coarseAt z j x) (Y := fun q => S.H j (j + q.1) q.2)
    (fun x => by
      filter_upwards [(S.band_le hj).ae_eq (z + (2 : ℝ) ^ (-(j : ℝ)) • x), (S.band_le hj).ae_eq z,
        S.whiteNoise.sub_ae (bandKer K 0 j (z + (2 : ℝ) ^ (-(j : ℝ)) • x)) (bandKer K 0 j z)] with ω h1 h2 h3
      rw [h3, Setup.coarseAt, h1, h2])
    (fun q => (S.band_le (le_add_of_nonneg_right q.1.2)).ae_eq q.2)
  exact h.comp (φ := id) (ψ := fun f (l : ℝ≥0) x => f (l, x)) measurable_id
    (measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun x => measurable_pi_apply (l, x))

end Setup

/-- **Lemma 2.24** (`lem:coarsefield`). -/
theorem coarse_field_at_label (hd : 3 ≤ d) [NeZero d] (K : NoiseKernel d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P),
        (∀ (z : Space d) (j : ℕ),
          IndepFun (fun ω x => S.coarseAt z j x ω) (fun ω (l : ℝ≥0) x => S.H j (j + l) x ω) P ∧
          ∀ v : ℝ, 0 ≤ v →
            P {ω | ¬ ∀ x ∈ cbox (0 : Space d) 20, |S.coarseAt z j x ω| ≤ v ∧
              ‖fderiv ℝ (fun x' => S.coarseAt z j x' ω) x‖ ≤ v} ≤ ENNReal.ofReal (C * Real.exp (-c * v ^ 2))) ∧
        ∀ v : ℝ, 0 ≤ v →
          P {ω | ¬ ∀ x ∈ cbox (0 : Space d) 13, ‖fderiv ℝ (S.g ω) x‖ ≤ v} ≤
            ENNReal.ofReal (C * Real.exp (-c * v ^ 2)) := by
  obtain ⟨A₁, hA₁, hL₁, h0₁⟩ := exists_gradVec_bound K (R := 20) (by norm_num)
  obtain ⟨A₂, hA₂, hL₂, h0₂⟩ := exists_gradVec_bound K (R := 13) (by norm_num)
  obtain ⟨c₁, C₁, hc₁, hC₁, h₁⟩ := exists_grad_tail d hA₁ (R := 20) (by norm_num)
  obtain ⟨c₂, C₂, hc₂, hC₂, h₂⟩ := exists_grad_tail d hA₂ (R := 13) (by norm_num)
  set M : ℝ := √(d : ℝ) * 20 + 1 with hM
  have hM1 : 1 ≤ M := by rw [hM]; linarith [Real.sqrt_nonneg (d : ℝ)]
  have hM0 : 0 < M := one_pos.trans_le hM1
  have hmono : ∀ c' C' v : ℝ, min (c₁ / M ^ 2) c₂ ≤ c' → C' ≤ max C₁ C₂ →
      ENNReal.ofReal (C' * Real.exp (-c' * v ^ 2)) ≤
        ENNReal.ofReal (max C₁ C₂ * Real.exp (-min (c₁ / M ^ 2) c₂ * v ^ 2)) := fun c' C' v h1 h2 => by
    refine ENNReal.ofReal_le_ofReal (mul_le_mul h2 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (hC₁.le.trans (le_max_left _ _)))
    rw [neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg v)
  refine ⟨min (c₁ / M ^ 2) c₂, max C₁ C₂, lt_min (by positivity) hc₂, lt_max_of_lt_left hC₁, ?_⟩
  intro Ω _ P S
  refine ⟨fun z j => ⟨coarseAt_indep S z j, fun v hv => ?_⟩, fun v hv => ?_⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · have h0 : ∀ ω x, S.coarseAt z 0 x ω = 0 := fun ω x => by
        rw [Setup.coarseAt, Nat.cast_zero, S.band_self, S.band_self, sub_zero]
      simp [h0, hv]
    · have hj0 : (0 : ℝ) < j := Nat.cast_pos.2 hj
      have hW' : IsWhiteNoise P (fun v => S.W (noiseSim j z (LinearIsometryEquiv.refl ℝ (Space d)) v)) :=
        S.whiteNoise.comp_linearIsometryEquiv (noiseSim j z (LinearIsometryEquiv.refl ℝ (Space d)))
      have hB := isBandVersion_sim S j z (LinearIsometryEquiv.refl ℝ (Space d)) hj0
      rw [sub_self] at hB
      obtain ⟨hdiff, Z, hZc, hZ, hZd⟩ := exists_band_partials hW' K (0 - j) hB.continuous hB.ae_eq
      have hX : ∀ ω, (fun x => S.coarseAt z j x ω) = fun x =>
          S.H 0 j (z + (2 : ℝ) ^ (-(j : ℝ)) • (LinearIsometryEquiv.refl ℝ (Space d)) x) ω - S.H 0 j z ω := fun ω => rfl
      have h3 := h₁ hW' (fun x => S.coarseAt z j x) _ Z hZc hZ (by
          filter_upwards [hZd] with ω hω i x
          rw [hX, fderiv_sub_const]; exact hω i x)
        (fun i x hx y hy => (norm_fderiv_bandKer_sub_le K _ i x y).trans (hL₁ i x hx y hy))
        (fun i => (norm_fderiv_bandKer_le K _ i 0).trans (h0₁ i)) (v / M) (by positivity)
      refine (measure_mono_ae ?_).trans (h3.trans (le_of_eq_of_le ?_ (hmono (c₁ / M ^ 2) C₁ v (min_le_left _ _) (le_max_left _ _))))
      · filter_upwards [hdiff] with ω hω h1 h2
        refine h1 fun x hx => ⟨?_, (h2 x hx).trans (div_le_self hv hM1)⟩
        have hdX : ∀ y ∈ cbox (0 : Space d) 20, DifferentiableAt ℝ (fun x => S.coarseAt z j x ω) y := fun y _ => by
          rw [hX]; exact (hω y).sub_const _
        have h4 := (convex_cbox_zero (d := d) 20).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) hdX h2
          (x := 0) (mem_cbox_zero.2 fun i => by simp) hx
        have h5 : S.coarseAt z j 0 ω = 0 := by rw [Setup.coarseAt, smul_zero, add_zero, sub_self]
        rw [h5, sub_zero, sub_zero, Real.norm_eq_abs] at h4
        refine h4.trans ((mul_le_mul_of_nonneg_left (norm_le_of_mem_cbox (by norm_num) hx) (by positivity)).trans ?_)
        rw [div_mul_eq_mul_div, div_le_iff₀ hM0]
        exact mul_le_mul_of_nonneg_left (by rw [hM]; linarith) hv
      · congr 3
        field_simp
  · obtain ⟨Z, hZc, hZ, hZd⟩ := exists_coarse_partials S.whiteNoise K S.coarse (by
      filter_upwards [S.ae_contDiff_g] with ω h
      exact h.differentiable (by simp))
    exact (h₂ S.whiteNoise (fun x ω => S.g ω x) _ Z hZc hZ hZd hL₂ h0₂ v hv).trans
      (hmono c₂ C₂ v (min_le_right _ _) (le_max_right _ _))

end NonposCharge.Proofs
