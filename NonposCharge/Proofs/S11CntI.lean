import NonposCharge.Proofs.S11CntF
import NonposCharge.Proofs.S11CntH
import NonposCharge.Proofs.S02PinCoarse

/-!
# Proposition 11.17 (`prop:count`), part B4: contracted sub-labels of windows

`contract_windows`: outside an event of probability `C 2^{-Bm}`, for every `x ∈ C_12` at most `ϑ m` of the `j ∈ [m,2m]` with `θ^j ω ∉ 𝔅` have a sub-label at `z_j(x)` which is not `M`-contracted.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Cnt
open NonposCharge.Proofs.Sys NonposCharge.Proofs.Den NonposCharge.Proofs.Con

variable {d : ℕ}

/-- The functions `g` for which `g|_{C_17}` is in `𝔹_a`. -/
def clB (d : ℕ) (a : ℝ) : Set C(Space d, ℝ) := {g | IsCoarseFn a (g ∘ cubeProj 17)}

theorem isClosed_clB (a : ℝ) : IsClosed (clB d a) := by
  have he : ∀ x : Space d, Continuous fun g : C(Space d, ℝ) => g x := fun x => continuous_eval_const x
  have h : clB d a = (⋂ (x : Space d) (_ : x ∈ cbox (0 : Space d) 17), {g | |g (cubeProj 17 x)| ≤ a}) ∩
      ((⋂ (x : Space d) (_ : x ∈ cbox (0 : Space d) 17) (y : Space d) (_ : y ∈ cbox (0 : Space d) 17) (r : ℝ) (_ : y ∈ cbox x r), {g | |g (cubeProj 17 x) - g (cubeProj 17 y)| ≤ d * a * r}) ∩
        ⋂ x : Space d, {g | g (cubeProj 17 x) = g (cubeProj 17 (cubeProj 17 x))}) := by
    ext g
    simp only [mem_inter_iff, mem_iInter]
    exact Iff.rfl
  rw [h]
  refine IsClosed.inter (isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_le (he _).abs continuous_const)
    (IsClosed.inter (isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_iInter fun r => isClosed_iInter fun _ =>
      isClosed_le ((he _).sub (he _)).abs continuous_const) (isClosed_iInter fun x => isClosed_eq (he _) (he _)))

section
variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {v : ℕ → TestNoise d} {AP ℓ₀ ε₀ : ℝ}

omit [NeZero d] in
theorem nc_tilt' (hd : 2 ≤ d) (hξ : 0 ≤ ξ) (hv : ∀ i, NonposCharge.IsBump ((v i).T K)) (hε : 0 < ε₀) {M : ℕ} (hM : 2 ≤ M) {a a' : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') {D E : ExtMetric (Space d)}
    (hD : IsLocallyRegular D) (hE : IsLocallyRegular E) {g : C(Space d, ℝ)} (h3 : g ∈ clB d a)
    (h : NC K ξ v AP ℓ₀ ε₀ M a' (tiltMet ξ g D) (tiltMet ξ g E)) : NC K ξ v AP ℓ₀ ε₀ M (a + a') D E := by
  obtain ⟨g', h1, h2⟩ := h
  have hg' := coarse_continuous ha' h1
  have hp := coarse_continuous ha h3
  refine ⟨_, coarse_add h3 h1, fun h4 => h2 ?_⟩
  rw [tilt_tilt g.continuous hg' hD, tilt_tilt g.continuous hg' hE]
  refine (contracted_congr hd hξ hv hε hM (tilt_regular hD (g.continuous.add hg')) (tilt_regular hE (g.continuous.add hg')) (tilt_regular hD (hp.add hg')) (tilt_regular hE (hp.add hg')) ?_).2 h4
  exact annPair_congr hξ hD hE (h₁ := ⟨fun x => g x + g' x, g.continuous.add hg'⟩) (h₂ := ⟨fun x => (g ∘ cubeProj 17) x + g' x, hp.add hg'⟩) fun x hx => by
    change g x + g' x = g (cubeProj 17 x) + g' x
    rw [cubeProj_id (annA_sub17 hx)]

variable {O : Type*} {A : ScaleData d O}

/-- The coarse field of a window of a fixed type is bounded with large probability. -/
theorem coarse_small (hd : 3 ≤ d) (K : NoiseKernel d) {p₀ : ℝ} (hp₀ : 0 < p₀) : ∃ a₀ : ℝ, 1 ≤ a₀ ∧ ∀ {O : Type*} {A : ScaleData d O} {ω : O} (V : A.Field K ω) (b : ℕ),
    (A.law ω).map (V.coarseC b) (clB d a₀)ᶜ ≤ ENNReal.ofReal p₀ := by
  obtain ⟨c, C, hc, hC, h⟩ := coarse_field_at_label hd K
  have h1 : Tendsto (fun v : ℝ => C * Real.exp (-c * v ^ 2)) atTop (𝓝 (C * 0)) := by
    refine Tendsto.const_mul C (Real.tendsto_exp_atBot.comp ?_)
    exact (tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.2 hc)
  rw [mul_zero] at h1
  obtain ⟨a₀, h2, h3⟩ := ((h1.eventually (gt_mem_nhds hp₀)).and (eventually_ge_atTop 1)).exists
  refine ⟨a₀, h3, fun {O A ω} V b => ?_⟩
  have hm : Measurable (V.coarseC b) := by
    rw [Win.coarseC_eq]; exact Win.measurable_incr _ _ _
  rw [Measure.map_apply hm (isClosed_clB a₀).measurableSet.compl]
  refine le_trans (measure_mono_ae ?_) (((h V.1).1 0 b).2 a₀ (by linarith) |>.trans (ENNReal.ofReal_le_ofReal h2.le))
  filter_upwards [ae_contDiff_coarseIncr hd V.1 0 0 b] with p hp hp1 hp2
  have e : (V.coarseC b p : Space d → ℝ) = V.1.coarseIncr 0 0 b p := funext fun x => by
    rw [ScaleData.Field.coarseC_apply, Setup.coarseIncr, zero_add, Nat.sub_zero]
  have e' : V.1.coarseIncr 0 0 b p = fun x => V.1.coarseAt 0 b x p := by
    funext x; rw [Setup.coarseIncr, Setup.coarseAt, Nat.sub_zero]
  refine hp1 ?_
  change IsCoarseFn a₀ ((V.coarseC b p : Space d → ℝ) ∘ cubeProj 17)
  rw [e]
  refine coarse_of_star (by linarith) hp (iSup₂_le fun x hx => ?_)
  rw [e']
  obtain ⟨h4, h5⟩ := hp2 x fun i => (hx i).trans (by norm_num)
  exact max_le (ENNReal.ofReal_le_ofReal h4) (ENNReal.ofReal_le_ofReal h5)

/-- `exists_density` for the numbers `b` and `p₀`. -/
def DensP (K : NoiseKernel d) (b₀ : ℕ) (ϑ B : ℝ) (b : ℕ) (p₀ : ℝ) {O : Type*} (A : ScaleData d O) (ξ : ℝ) : Prop :=
  ∀ (ω : O) (V : A.Field K ω) (b₁ J₀ J : ℕ) (z : ℕ → Space d), b₀ ≤ b₁ →
      (∀ j j' : ℕ, j < j' → z j' ∈ cbox (z j) ((2 : ℝ) ^ (-(8 : ℝ)) * (2 : ℝ) ^ (-(j : ℝ)))) → b + b₀ ≤ J → J ≤ J₀ → ∀ (Ex : ℕ → Prop) (Bad Ev : ℕ → Set (Triple d)),
      (∀ j, J₀ ≤ j → DeterminedBy (A.law ω) (sigN ξ V.1 b₀ b₁ b (z j) j) (Ev j)) →
      (∀ j, J₀ ≤ j → ∀ᵐ p ∂A.law ω, p ∈ Bad j → starNorm (V.1.coarseIncr b (z j) j p) ≤ 1 → p ∈ Ev j) →
      (∀ j, J₀ ≤ j → ¬ Ex j → A.law ω (Ev j) ≤ ENNReal.ofReal p₀) →
        A.law ω {p | ϑ * J < (Set.ncard {j : ℕ | J₀ ≤ j ∧ j ≤ J₀ + J ∧ ¬ Ex j ∧ p ∈ Bad j} : ℝ)} ≤ ENNReal.ofReal ((b + b₀ : ℕ) * (3 * (2 : ℝ) ^ (-(B * J))))

omit [NeZero d] in
theorem measurable_pairC : Measurable fun t : Win.TC d => annPair t.2.1 t.2.2 :=
  measurable_pi_iff.2 fun F => (((measurable_pi_apply F.1).comp measurable_fam).comp (measurable_fst.comp measurable_snd)).prodMk
    (((measurable_pi_apply F.1).comp measurable_fam).comp (measurable_snd.comp measurable_snd))

/-- The probability that a window has no contract for some `g ∈ 𝔹_1`. -/
theorem window_nc (hd : 3 ≤ d) (hξ : 0 < ξ) (hA : IsScaleFamily K ξ A) (hv : ∀ i, NonposCharge.IsBump ((v i).T K)) (hε : 0 < ε₀) {M : ℕ} (hM : 2 ≤ M) {a₀ p₀ : ℝ} (ha₀ : 1 ≤ a₀) (hp₀ : 0 < p₀)
    {ω : O} (V : A.Field K ω) (b : ℕ)
    (h1 : (A.law ω).map (V.coarseC b) (clB d a₀)ᶜ ≤ ENNReal.ofReal (p₀ / 2))
    (h2 : A.law ω {p | NC K ξ v AP ℓ₀ ε₀ M (a₀ + 1) p.2.1 p.2.2} ≤ ENNReal.ofReal (p₀ / 2)) :
    V.windowLaw b {p | NC K ξ v AP ℓ₀ ε₀ M 1 (V.winD ξ p) (V.winE ξ p)} ≤ ENNReal.ofReal p₀ := by
  have := hA.isProbabilityMeasure ω
  have hm : Measurable (V.coarseC b) := by
    rw [Win.coarseC_eq]; exact Win.measurable_incr _ _ _
  have := (Measure.isProbabilityMeasure_map_iff (μ := A.law ω) hm.aemeasurable).2 inferInstance
  have hsub : V.windowLaw b {p | NC K ξ v AP ℓ₀ ε₀ M 1 (V.winD ξ p) (V.winE ξ p)} ≤
      V.windowLaw b ((clB d a₀)ᶜ ×ˢ univ ∪ univ ×ˢ {p | NC K ξ v AP ℓ₀ ε₀ M (a₀ + 1) p.2.1 p.2.2}) := by
    refine measure_mono_ae ?_
    filter_upwards [Win.ae_window hA V b (hA.regular _)] with p hp h3
    by_cases h4 : p.1 ∈ clB d a₀
    · exact Or.inr ⟨trivial, nc_tilt' (by omega) hξ.le hv hε hM (by linarith) zero_le_one hp.1 hp.2 h4 h3⟩
    · exact Or.inl ⟨h4, trivial⟩
  refine hsub.trans ((measure_union_le _ _).trans ?_)
  rw [ScaleData.Field.windowLaw, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul]
  refine (add_le_add h1 h2).trans_eq ?_
  rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring

/-- The probability that the label `(0,b)` has no contract for some `g ∈ 𝔹_1`. -/
theorem label_nc (hd : 3 ≤ d) (hξ : 0 < ξ) (hA : IsScaleFamily K ξ A) {M : ℕ} {p₀ : ℝ}
    {S : Set (FamA d)} (hS : IsUniversallyMeasurable S) (hSi : ∀ D E, IsLocallyRegular D → IsLocallyRegular E → (annPair D E ∈ S ↔ NC K ξ v AP ℓ₀ ε₀ M 1 D E)) {ω : O} (V' : A.Field K ω) (b : ℕ) (V : A.Field K (A.shift^[b] ω))
    (h : V.windowLaw b {p | NC K ξ v AP ℓ₀ ε₀ M 1 (V.winD ξ p) (V.winE ξ p)} ≤ ENNReal.ofReal p₀) :
    A.law ω {p | labPair A ξ ω V'.1 0 b p ∈ S} ≤ ENNReal.ofReal p₀ := by
  have h1 : V.windowLaw b {p | ¬ (Win.winC V ξ p) ∈ (fun t : Win.TC d => annPair t.2.1 t.2.2) ⁻¹' Sᶜ} = A.law ω {p | ¬ (Win.labC V' ξ 0 b p) ∈ (fun t : Win.TC d => annPair t.2.1 t.2.2) ⁻¹' Sᶜ} :=
    Win.transfer hd hξ.le hA b V' V (T := (fun t : Win.TC d => annPair t.2.1 t.2.2) ⁻¹' Sᶜ)
      (fun μ _ => (Win.um_preimage measurable_pairC (fun ν _ => hS ν) μ).compl) (Q := fun t => t ∈ (fun t : Win.TC d => annPair t.2.1 t.2.2) ⁻¹' Sᶜ) fun t _ => Iff.rfl
  have e : A.law ω {p | labPair A ξ ω V'.1 0 b p ∈ S} ≤ A.law ω {p | ¬ (Win.labC V' ξ 0 b p) ∈ (fun t : Win.TC d => annPair t.2.1 t.2.2) ⁻¹' Sᶜ} :=
    measure_mono fun p hp h => h hp
  refine e.trans (h1.symm.le.trans (le_trans (measure_mono_ae ?_) h))
  filter_upwards [Win.ae_reg_win (ξ := ξ) hA V b] with p hp h3
  exact (hSi _ _ hp.1 hp.2).1 (not_not.1 h3)

/-- One sequence of centers. -/
theorem contract_label (hd : 3 ≤ d) (hξ : 0 < ξ) (hA : IsScaleFamily K ξ A) (hv : ∀ i, NonposCharge.IsBump ((v i).T K)) (hε : 0 < ε₀) {M : ℕ} (hM : 2 ≤ M) {b₀ b : ℕ} {ϑ B p₀ : ℝ} (hb : 1 ≤ b)
    (hden : DensP K b₀ ϑ B b p₀ A ξ) {S₀ S₁ : Set (FamA d)} (hS : IsUniversallyMeasurable S₁)
    (hS₀ : ∀ D E, IsLocallyRegular D → IsLocallyRegular E → (annPair D E ∈ S₀ ↔ NC K ξ v AP ℓ₀ ε₀ M 0 D E))
    (hS₁ : ∀ D E, IsLocallyRegular D → IsLocallyRegular E → (annPair D E ∈ S₁ ↔ NC K ξ v AP ℓ₀ ε₀ M 1 D E)) {Bd : Set O}
    (hBd : ∀ (ω : O) (V' : A.Field K ω), A.shift^[b] ω ∉ Bd → A.law ω {p | labPair A ξ ω V'.1 0 b p ∈ S₁} ≤ ENNReal.ofReal p₀) (ω : O) (V : A.Field K ω)
    (J₀ J : ℕ) (hJ : b + b₀ ≤ J) (hJ₀ : J ≤ J₀) (y : Space d) :
    A.law ω {p | ϑ * J < (Set.ncard {j : ℕ | J₀ ≤ j ∧ j ≤ J₀ + J ∧ ¬ A.shift^[j] ω ∈ Bd ∧ labPair A ξ ω V.1 (centerAt j y) j p ∈ S₀} : ℝ)} ≤ ENNReal.ofReal ((b + b₀ : ℕ) * (3 * (2 : ℝ) ^ (-(B * J)))) := by
  classical
  have hdet : ∀ D' E' : ExtMetric (Space d), IsLocallyRegular D' → IsLocallyRegular E' → ∀ g : Space d → ℝ, ContDiff ℝ 1 g →
        annPair (weylMet D' fun x => Real.exp (ξ * g x)) (weylMet E' fun x => Real.exp (ξ * g x)) ∈ S₀ →
        starNorm g ≤ ENNReal.ofReal 1 → annPair D' E' ∈ S₁ := fun D' E' hD' hE' g hg h1 h2 => by
    refine (hS₁ _ _ hD' hE').2 ?_
    have h3 := (hS₀ _ _ (tilt_regular hD' hg.continuous) (tilt_regular hE' hg.continuous)).1 h1
    have h4 := nc_tilt (by omega) hξ.le hv hε hM zero_le_one le_rfl hD' hE' hg h2 h3
    rwa [add_zero] at h4
  let W : ∀ ω, A.Field K ω := fun ω' => if h : ω' = ω then h ▸ V else (hA.nonempty_field ω').some
  have hW : W ω = V := by simp [W]
  have hlab : ∀ j, ∃ Ev : Set (Triple d), J₀ ≤ j → DeterminedBy (A.law ω) (sigY ξ (W ω).1 (centerAt j y) j b₀ ⊔ Cor.sig (W ω).1 (j - b) j (centerAt j y)) Ev ∧
      A.law ω Ev = A.law (A.shift^[j - b] ω) {p | labPair A ξ (A.shift^[j - b] ω) (W (A.shift^[j - b] ω)).1 0 b p ∈ S₁} ∧
      ∀ᵐ p ∂A.law ω, labPair A ξ ω (W ω).1 (centerAt j y) j p ∈ S₀ → starNorm ((W ω).1.coarseIncr b (centerAt j y) j p) ≤ ENNReal.ofReal 1 → p ∈ Ev := fun j => by
    by_cases hj : J₀ ≤ j
    · obtain ⟨Ev, h⟩ := label_pack hd hξ hA hS hdet W ω (b := b) (j := j) b₀ hb (by omega) (isDyadic_centerAt j y)
      exact ⟨Ev, fun _ => h⟩
    · exact ⟨∅, fun h => absurd h hj⟩
  choose Ev hEv using hlab
  rw [hW] at hEv
  refine hden ω V b₀ J₀ J (fun j => centerAt j y) le_rfl (fun j j' h => ?_) hJ hJ₀ (fun j => A.shift^[j] ω ∈ Bd) (fun j => {p | labPair A ξ ω V.1 (centerAt j y) j p ∈ S₀}) Ev
    (fun j hj => ?_) (fun j hj => ?_) fun j hj hjB => ?_
  · have h1 := centerAt_near_centerAt (Int.ofNat_lt.2 h) y
    rwa [Int.cast_natCast] at h1
  · obtain ⟨B', h1, h2⟩ := (hEv j hj).1
    exact ⟨B', (sup_le_sup_right le_sup_right _ : _ ≤ sigN ξ V.1 b₀ b₀ b (centerAt j y) j) _ h1, h2⟩
  · have h1 := (hEv j hj).2.2
    rwa [ENNReal.ofReal_one] at h1
  · rw [(hEv j hj).2.1]
    refine hBd _ _ ?_
    rwa [← Function.iterate_add_apply, show b + (j - b) = j by omega]

end

end NonposCharge.Proofs.Cnt
