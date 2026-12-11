import LBMHigherDim.GMC.Moments.NegMoment

/-!
# Kahane for Laplace transforms on several pieces, one test function per piece (blueprint L1B, Lemma L1B.2)

MOM2's `IsLogCorrFamily.integral_exp_neg_regMass_pieces_le` and `IsGMCLimitOf.integral_exp_neg_pieces_le` use the same bump
`ψ₀` on every piece. Here each piece `i` carries its own test function `ψ₀ i ≥ 0` (continuous, compactly supported,
carried by `B̄(0,1)` in the coordinates `x = z_i + r u`); the proofs are MOM2's with `ψ₀` replaced by `ψ₀ i`. This is the
form used for the clock (blueprint L1B, Theorem L1B.8 Step 1 and Lemma L1B.9 (a)): along a fixed Brownian path the
mollified clock of a path piece is `∫ ψ dµ` for the continuous function `ψ = ∫ ρ_δ(B_s − ·) ds` (GMCTilings'
`pathKernel`), different on each piece.

Main results: `IsLogCorrFamily.integral_exp_neg_regMass_pieces_le_fam`, `IsGMCLimitOf.integral_exp_neg_pieces_le_fam`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open IsCGField

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section Pieces

variable {X : ℝ → Ω → EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {β : ℝ}

/-- **Lemma L1B.2 (Laplace form) for `m` pieces, one test function per piece** (blueprint L1B, Lemma L1B.2 (a) with
Lemma L1B.1): as `IsLogCorrFamily.integral_exp_neg_regMass_pieces_le`, with `ψ₀ i` on the piece `i`. -/
theorem IsLogCorrFamily.integral_exp_neg_regMass_pieces_le_fam (hX : IsLogCorrFamily P X C β) (R : ℝ) :
    ∃ c₀ κ : ℝ, 0 ≤ c₀ ∧ 0 < κ ∧ ∀ (m : ℕ) [NeZero m] (z : Fin m → EuclideanSpace ℝ (Fin d)),
      (∀ i, ‖z i‖ ≤ R) → ∀ r, 0 < r → r ≤ 1 → (∀ i j, i ≠ j → 3 * r ≤ ‖z i - z j‖) →
      ∀ ψ₀ : Fin m → EuclideanSpace ℝ (Fin d) → ℝ, (∀ i, Continuous (ψ₀ i)) → (∀ i, HasCompactSupport (ψ₀ i)) →
      (∀ i u, 0 ≤ ψ₀ i u) → (∀ i u, ψ₀ i u ≠ 0 → ‖u‖ ≤ 1) → ∀ ε, 0 < ε → ε ≤ r → ∀ s, 0 ≤ s →
      ∀ v : ℝ≥0, (v : ℝ) = β * Real.log (1 / r) + c₀ →
        ∫ ω, Real.exp (-(s * ∑ i, (regMass X β ε (pieceFun (ψ₀ i) (z i) r) ω).toReal)) ∂P ≤
          ∫ p, Real.exp (-(s * (κ * r ^ d * Real.exp (p.2 - v / 2) *
            ∑ i, (regMass X β (ε / r) (ψ₀ i) (p.1 i)).toReal)))
            ∂((Measure.pi fun _ : Fin m => P).prod (gaussianReal 0 v)) := by
  classical
  obtain ⟨c₁, hc₁, hcov₁⟩ := hX.cov_affMap_le R 1
  obtain ⟨c₂, hc₂, hlog₂⟩ := hX.logBound (R + 1)
  obtain ⟨c₃, hc₃, hw⟩ := hX.weight_ge R
  refine ⟨c₁ + c₂, Real.exp (-c₃), by positivity, Real.exp_pos _,
    fun m _ z hz r hr hr1 hsep ψ₀ hψ hψc hψ0 hψs ε hε hεr s hs v hv => ?_⟩
  have hε1 : ε ≤ 1 := hεr.trans hr1
  have hεr0 : 0 < ε / r := div_pos hε hr
  have hεr1 : ε / r ≤ 1 := (div_le_one hr).2 hεr
  have hP := (hX.field ε hε hε1).isProbabilityMeasure
  have hCm : Measurable fun x => C ε x x :=
    ((hX.cont ε hε hε1).comp (continuous_id.prodMk continuous_id)).measurable
  have hC'm : Measurable fun x => C (ε / r) x x :=
    ((hX.cont (ε / r) hεr0 hεr1).comp (continuous_id.prodMk continuous_id)).measurable
  have hXm : ∀ ε', 0 < ε' → ε' ≤ 1 → ∀ ω, Measurable (X ε' ω) := fun ε' h0 h1 ω =>
    (hX.field ε' h0 h1).measurable.comp (measurable_const.prodMk measurable_id)
  -- the two fields on `ℕ × ℝ^d`
  have hfX : Continuous fun p : ℕ × EuclideanSpace ℝ (Fin d) => affMap (z (pieceIdx m p.1)) r p.2 :=
    continuous_prod_of_discrete_left.2 fun n => (continuous_affMap (z (pieceIdx m n)) r :)
  have hXE := (hX.field ε hε hε1).comp hfX.measurable
  have hgY : Measurable fun p : ℕ × EuclideanSpace ℝ (Fin d) =>
      ((pieceIdx m p.1, p.2) : Fin m × EuclideanSpace ℝ (Fin d)) :=
    ((measurable_of_countable (pieceIdx m)).comp measurable_fst).prodMk measurable_snd
  have hYE := ((hX.field (ε / r) hεr0 hεr1).pi (ι := Fin m)).comp hgY
  have hCX : Continuous (Function.uncurry fun s t : ℕ × EuclideanSpace ℝ (Fin d) =>
      C ε (affMap (z (pieceIdx m s.1)) r s.2) (affMap (z (pieceIdx m t.1)) r t.2)) :=
    (hX.cont ε hε hε1).comp (hfX.prodMap hfX)
  have hCY : Continuous (Function.uncurry fun s t : ℕ × EuclideanSpace ℝ (Fin d) =>
      if (pieceIdx m s.1, s.2).1 = (pieceIdx m t.1, t.2).1 then
        C (ε / r) (pieceIdx m s.1, s.2).2 (pieceIdx m t.1, t.2).2 else 0) := by
    have h1 : Continuous fun w : (ℕ × ℕ) × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
        if pieceIdx m w.1.1 = pieceIdx m w.1.2 then C (ε / r) w.2.1 w.2.2 else 0 := by
      refine continuous_prod_of_discrete_left.2 fun a => ?_
      by_cases ha : pieceIdx m a.1 = pieceIdx m a.2
      · simp only [ha, ↓reduceIte]; exact hX.cont _ hεr0 hεr1
      · simp only [ha, ↓reduceIte]; exact continuous_const
    exact h1.comp (Homeomorph.prodProdProdComm _ _ _ _).continuous
  -- the reference measure
  have hνs : ∀ i : Fin m, IsFiniteMeasure (pieceRef C β ε r (ψ₀ i) (z i)) := fun i =>
    isFiniteMeasure_pieceRef (hψ i) (hψc i) (hX.cont ε hε hε1) (z i)
  set ν : Measure (ℕ × EuclideanSpace ℝ (Fin d)) :=
    ∑ i : Fin m, (pieceRef C β ε r (ψ₀ i) (z i)).map (Prod.mk (i : ℕ)) with hνdef
  have hνfin : IsFiniteMeasure ν := ⟨by
    rw [hνdef, Measure.coe_finsetSum, Finset.sum_apply]
    exact ENNReal.sum_lt_top.2 fun i _ => by have := hνs i; exact measure_lt_top _ _⟩
  set K : Set (ℕ × EuclideanSpace ℝ (Fin d)) :=
    ((Finset.range m : Finset ℕ) : Set ℕ) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 with hKdef
  have hK : IsCompact K := (Finset.finite_toSet _).isCompact.prod (isCompact_closedBall 0 1)
  have hνK : ν Kᶜ = 0 := by
    rw [hνdef, Measure.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Measure.map_apply measurable_prodMk_left hK.isClosed.measurableSet.compl]
    have : Prod.mk (i : ℕ) ⁻¹' Kᶜ = (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ := by
      ext u; simp [hKdef, i.2]
    rw [this]; exact pieceRef_compl_closedBall (hψs i) (z i)
  -- the covariance comparison on `K × K`
  have hβlog : 0 ≤ β * Real.log (1 / r) :=
    mul_nonneg hX.nonneg (Real.log_nonneg (by rw [one_div]; exact one_le_inv₀ hr |>.2 hr1))
  have hnormx : ∀ (i : Fin m) (u : EuclideanSpace ℝ (Fin d)), ‖u‖ ≤ 1 → ‖affMap (z i) r u‖ ≤ R + 1 := by
    intro i u hu
    unfold affMap
    calc ‖z i + r • u‖ ≤ ‖z i‖ + ‖r • u‖ := norm_add_le _ _
      _ = ‖z i‖ + r * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
      _ ≤ R + 1 * 1 := add_le_add (hz i) (mul_le_mul hr1 hu (norm_nonneg _) zero_le_one)
      _ = R + 1 := by ring
  have hcomp : ∀ s ∈ K, ∀ t ∈ K, C ε (affMap (z (pieceIdx m s.1)) r s.2) (affMap (z (pieceIdx m t.1)) r t.2) ≤
      (if (pieceIdx m s.1, s.2).1 = (pieceIdx m t.1, t.2).1 then
        C (ε / r) (pieceIdx m s.1, s.2).2 (pieceIdx m t.1, t.2).2 else 0) + (v : ℝ) := by
    rintro ⟨n, u⟩ ⟨-, hu⟩ ⟨n', u'⟩ ⟨-, hu'⟩
    have hu1 : ‖u‖ ≤ 1 := by simpa using hu
    have hu1' : ‖u'‖ ≤ 1 := by simpa using hu'
    rw [hv]
    simp only
    by_cases hii : pieceIdx m n = pieceIdx m n'
    · simp only [hii, ↓reduceIte]
      have h := hcov₁ (z (pieceIdx m n')) (hz _) r hr hr1 ε hε hεr u u' hu1 hu1'
      linarith
    · simp only [hii, ↓reduceIte, zero_add]
      have hx := hnormx (pieceIdx m n) u hu1
      have hy := hnormx (pieceIdx m n') u' hu1'
      have hsep' : r ≤ ‖affMap (z (pieceIdx m n)) r u - affMap (z (pieceIdx m n')) r u'‖ := by
        have h3 := hsep _ _ hii
        have e : z (pieceIdx m n) - z (pieceIdx m n') = (affMap (z (pieceIdx m n)) r u -
            affMap (z (pieceIdx m n')) r u') - r • (u - u') := by
          unfold affMap; rw [smul_sub]; abel
        have h4 : ‖r • (u - u')‖ ≤ 2 * r := by
          rw [norm_smul, Real.norm_of_nonneg hr.le]
          have := norm_sub_le u u'
          nlinarith
        rw [e] at h3
        have := norm_sub_le (affMap (z (pieceIdx m n)) r u - affMap (z (pieceIdx m n')) r u') (r • (u - u'))
        linarith
      have hl := abs_le.1 (hlog₂ ε hε hε1 _ _ hx hy)
      have hmax : Real.log (1 / max ε ‖affMap (z (pieceIdx m n)) r u - affMap (z (pieceIdx m n')) r u'‖) ≤
          Real.log (1 / r) := by
        have hpos : 0 < max ε ‖affMap (z (pieceIdx m n)) r u - affMap (z (pieceIdx m n')) r u'‖ :=
          lt_max_of_lt_left hε
        exact Real.log_le_log (by positivity) (one_div_le_one_div_of_le hr (hsep'.trans (le_max_right _ _)))
      have := mul_le_mul_of_nonneg_left hmax hX.nonneg
      linarith
  have hKah := integral_exp_neg_chaosMass_le hs hK hνK hXE hYE hCX hCY v hcomp
  -- identification of the `X`-side mass
  have hLid : ∀ ω, chaosMass ν (fun s t : ℕ × EuclideanSpace ℝ (Fin d) =>
      C ε (affMap (z (pieceIdx m s.1)) r s.2) (affMap (z (pieceIdx m t.1)) r t.2))
      (fun s => X ε ω (affMap (z (pieceIdx m s.1)) r s.2)) = ∑ i, regMass X β ε (pieceFun (ψ₀ i) (z i) r) ω := by
    intro ω
    have hmw := ENNReal.measurable_ofReal.comp ((hXE.measurable_wick_uncurry measurable_id).comp
      ((measurable_const (a := ω)).prodMk measurable_id))
    unfold chaosMass chaosMassAt
    rw [hνdef, lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lintegral_map ?_ measurable_prodMk_left]
    · simp only [id, wick, pieceIdx_val]
      exact lintegral_pieceRef_wick (hψ i).measurable (hψ0 i) hε.le hr hCm (z i) (hXm ε hε hε1 ω)
    · exact hmw
  -- the comparison-side mass from below
  have hRid : ∀ ω' : Fin m → Ω, ENNReal.ofReal (Real.exp (-c₃) * r ^ d) * ∑ i, regMass X β (ε / r) (ψ₀ i) (ω' i) ≤
      chaosMass ν (fun s t : ℕ × EuclideanSpace ℝ (Fin d) => if (pieceIdx m s.1, s.2).1 = (pieceIdx m t.1, t.2).1
        then C (ε / r) (pieceIdx m s.1, s.2).2 (pieceIdx m t.1, t.2).2 else 0)
        (fun s => X (ε / r) (ω' (pieceIdx m s.1, s.2).1) (pieceIdx m s.1, s.2).2) := by
    intro ω'
    have hmw := ENNReal.measurable_ofReal.comp ((hYE.measurable_wick_uncurry measurable_id).comp
      ((measurable_const (a := ω')).prodMk measurable_id))
    unfold chaosMass chaosMassAt
    rw [hνdef, lintegral_finsetSum_measure, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [lintegral_map ?_ measurable_prodMk_left]
    · simp only [id, wick, pieceIdx_val, ↓reduceIte]
      exact le_lintegral_pieceRef_wick (hψ i).measurable (hψ0 i) (hψs i) hε.le hr hCm (z i) (hXm _ hεr0 hεr1 (ω' i)) hC'm
        (Real.exp_pos _).le (fun u hu => hw (z i) (hz i) r hr hr1 ε hε hεr u hu)
    · exact hmw
  have hfinX := hXE.ae_chaosMassAt_lt_top (ν := ν) measurable_id
  have hfinY := hYE.ae_chaosMassAt_lt_top (ν := ν) measurable_id
  have hYm := (hYE.measurable_chaosMassAt (ν := ν) measurable_id).ennreal_toReal
  have hRm : ∀ i, Measurable fun ω' : Fin m → Ω => (regMass X β (ε / r) (ψ₀ i) (ω' i)).toReal := fun i =>
    ((measurable_regMass (hψ i).measurable (hX.field _ hεr0 hεr1).measurable).comp (measurable_pi_apply i)).ennreal_toReal
  have hgm : Measurable fun p : (Fin m → Ω) × ℝ => Real.exp (p.2 - v / 2) :=
    Real.measurable_exp.comp (measurable_snd.sub_const _)
  refine le_trans (le_of_eq ?_) (le_trans hKah ?_)
  · refine integral_congr_ae (hfinX.mono fun ω hω => ?_)
    have hlt : ∑ i, regMass X β ε (pieceFun (ψ₀ i) (z i) r) ω < ⊤ := by rw [← hLid ω]; exact hω
    simp only
    rw [hLid ω, ENNReal.toReal_sum fun i _ => ne_top_of_le_ne_top hlt.ne
      (Finset.single_le_sum (f := fun j => regMass X β ε (pieceFun (ψ₀ j) (z j) r) ω) (fun j _ => zero_le)
        (Finset.mem_univ i))]
  · have hint : ∀ F : (Fin m → Ω) × ℝ → ℝ, Measurable F → (∀ p, 0 ≤ F p) →
        Integrable (fun p => Real.exp (-F p)) ((Measure.pi fun _ : Fin m => P).prod (gaussianReal 0 v)) := by
      intro F hF hF0
      refine Integrable.mono' (integrable_const 1) (Real.measurable_exp.comp hF.neg).aestronglyMeasurable
        (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact neg_nonpos.2 (hF0 p)
    refine integral_mono_ae (hint _ (measurable_const.mul (hgm.mul (hYm.comp measurable_fst)))
      fun p => mul_nonneg hs (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg))
      (hint _ (measurable_const.mul ((measurable_const.mul hgm).mul
        (Finset.measurable_sum _ fun i _ => (hRm i).comp measurable_fst)))
      fun p => mul_nonneg hs (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
        (Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg))) ?_
    filter_upwards [Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hfinY] with p hp
    have hle := hRid p.1
    have hk : 0 < Real.exp (-c₃) * r ^ d := by positivity
    have hS : ∑ i, regMass X β (ε / r) (ψ₀ i) (p.1 i) < ⊤ :=
      ENNReal.lt_top_of_mul_ne_top_right (hle.trans_lt hp).ne (by simpa using hk)
    have h1 := ENNReal.toReal_mono hp.ne hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hk.le, ENNReal.toReal_sum fun i _ => ne_top_of_le_ne_top hS.ne
      (Finset.single_le_sum (f := fun j => regMass X β (ε / r) (ψ₀ j) (p.1 j)) (fun j _ => zero_le)
        (Finset.mem_univ i))] at h1
    refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hs))
    have he := (Real.exp_pos (p.2 - v / 2)).le
    calc Real.exp (-c₃) * r ^ d * Real.exp (p.2 - v / 2) * ∑ i, (regMass X β (ε / r) (ψ₀ i) (p.1 i)).toReal
        = Real.exp (p.2 - v / 2) * (Real.exp (-c₃) * r ^ d * ∑ i, (regMass X β (ε / r) (ψ₀ i) (p.1 i)).toReal) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 he

end Pieces


section Limit

variable {X : ℝ → Ω → EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {β : ℝ} {μ : Ω → Measure (EuclideanSpace ℝ (Fin d))}

/-- **Lemma L1B.2 (Laplace form, `m` pieces, one test function per piece) for the GMC limit** (blueprint L1B, Theorem
L1B.8 Step 1): `E exp(−s Σ_i ∫ ψ₀ i ((·−z_i)/r) dµ) ≤ E exp(−s κ r^d e^{G − v/2} Σ_i ∫ ψ₀ i dµ^{(i)})` with `m` independent
copies `µ^{(i)}` of `µ` and `G ~ N(0, v)`, `v = β log(1/r) + c₀`. -/
theorem IsGMCLimitOf.integral_exp_neg_pieces_le_fam (hμ : IsGMCLimitOf P X β μ) (hX : IsLogCorrFamily P X C β)
    (R : ℝ) :
    ∃ c₀ κ : ℝ, 0 ≤ c₀ ∧ 0 < κ ∧ ∀ (m : ℕ) [NeZero m] (z : Fin m → EuclideanSpace ℝ (Fin d)),
      (∀ i, ‖z i‖ ≤ R) → ∀ r, 0 < r → r ≤ 1 → (∀ i j, i ≠ j → 3 * r ≤ ‖z i - z j‖) →
      ∀ ψ₀ : Fin m → EuclideanSpace ℝ (Fin d) → ℝ, (∀ i, Continuous (ψ₀ i)) → (∀ i, HasCompactSupport (ψ₀ i)) →
      (∀ i u, 0 ≤ ψ₀ i u) → (∀ i u, ψ₀ i u ≠ 0 → ‖u‖ ≤ 1) → ∀ s, 0 ≤ s → ∀ v : ℝ≥0, (v : ℝ) = β * Real.log (1 / r) + c₀ →
        ∫ ω, Real.exp (-(s * ∑ i, ∫ x, pieceFun (ψ₀ i) (z i) r x ∂(μ ω))) ∂P ≤
          ∫ p, Real.exp (-(s * (κ * r ^ d * Real.exp (p.2 - v / 2) * ∑ i, ∫ x, ψ₀ i x ∂(μ (p.1 i)))))
            ∂((Measure.pi fun _ : Fin m => P).prod (gaussianReal 0 v)) := by
  obtain ⟨c₀, κ, hc₀, hκ, hmain⟩ := hX.integral_exp_neg_regMass_pieces_le_fam R
  refine ⟨c₀, κ, hc₀, hκ, fun m _ z hz r hr hr1 hsep ψ₀ hψ hψc hψ0 hψs s hs v hv => ?_⟩
  have hP := (hX.field 1 one_pos le_rfl).isProbabilityMeasure
  -- the sequence `u n = r/(n+1)`
  set u : ℕ → ℝ := fun n => r * (1 / ((n : ℝ) + 1)) with hudef
  have hu0 : ∀ n, 0 < u n := fun n => by positivity
  have hur : ∀ n, u n ≤ r := fun n => by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    calc u n ≤ r * 1 := mul_le_mul_of_nonneg_left this hr.le
      _ = r := mul_one r
  have hu1 : ∀ n, u n ≤ 1 := fun n => (hur n).trans hr1
  have hur0 : ∀ n, 0 < u n / r := fun n => div_pos (hu0 n) hr
  have hur1 : ∀ n, u n / r ≤ 1 := fun n => (div_le_one hr).2 (hur n)
  have hlim0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hu : Tendsto u atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hu0⟩
    show Tendsto (fun n : ℕ => r * (1 / ((n : ℝ) + 1))) atTop (𝓝 0)
    simpa using hlim0.const_mul r
  have hu' : Tendsto (fun n => u n / r) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hur0⟩
    have e : (fun n => u n / r) = fun n : ℕ => 1 / ((n : ℝ) + 1) := by
      funext n; simp only [hudef]; field_simp
    rw [e]; exact hlim0
  have hXm : ∀ ε', 0 < ε' → ε' ≤ 1 → ∀ ω, Measurable (X ε' ω) := fun ε' h0 h1 ω =>
    (hX.field ε' h0 h1).measurable.comp (measurable_const.prodMk measurable_id)
  -- coordinatewise convergence in measure
  have hLk : ∀ k : Fin m, TendstoInMeasure P (fun n ω => (regMass X β (u n) (pieceFun (ψ₀ k) (z k) r) ω).toReal)
      atTop fun ω => ∫ x, pieceFun (ψ₀ k) (z k) r x ∂(μ ω) := by
    intro k
    have h := (hμ _ (continuous_pieceFun (hψ k) (z k) r) (hasCompactSupport_pieceFun (hψc k) (z k) hr)).comp hu
    refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
    exact integral_eq_toReal_regMass (hu0 n).le (continuous_pieceFun (hψ k) (z k) r).measurable (fun x => hψ0 k _)
      (hXm _ (hu0 n) (hu1 n) ω)
  have hP0 : ∀ k : Fin m, TendstoInMeasure P (fun n ω => (regMass X β (u n / r) (ψ₀ k) ω).toReal) atTop
      fun ω => ∫ x, ψ₀ k x ∂(μ ω) := by
    intro k
    have h := (hμ _ (hψ k) (hψc k)).comp hu'
    refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
    exact integral_eq_toReal_regMass (hur0 n).le (hψ k).measurable (hψ0 k) (hXm _ (hur0 n) (hur1 n) ω)
  have hT : ∀ k : Fin m, MeasurePreserving (fun p : (Fin m → Ω) × ℝ => p.1 k)
      ((Measure.pi fun _ : Fin m => P).prod (gaussianReal 0 v)) P := fun k =>
    (measurePreserving_eval (fun _ : Fin m => P) k).comp measurePreserving_fst
  have hRk : ∀ k : Fin m, TendstoInMeasure ((Measure.pi fun _ : Fin m => P).prod (gaussianReal 0 v))
      (fun n p => (regMass X β (u n / r) (ψ₀ k) (p.1 k)).toReal) atTop fun p => ∫ x, ψ₀ k x ∂(μ (p.1 k)) :=
    fun k => (hP0 k).comp_measurePreserving (hT k)
  obtain ⟨ns, hns, haeL⟩ := (tendstoInMeasure_pi hLk).exists_seq_tendsto_ae
  obtain ⟨ms, hms, haeR⟩ := ((tendstoInMeasure_pi hRk).comp hns.tendsto_atTop).exists_seq_tendsto_ae
  have hwL : ∀ᵐ ω ∂P, Tendsto (fun k => fun i => (regMass X β (u (ns (ms k))) (pieceFun (ψ₀ i) (z i) r) ω).toReal)
      atTop (𝓝 fun i => ∫ x, pieceFun (ψ₀ i) (z i) r x ∂(μ ω)) :=
    haeL.mono fun ω h => h.comp hms.tendsto_atTop
  have hexp : ∀ (a : ℕ → ℝ) (A : ℝ), Tendsto a atTop (𝓝 A) →
      Tendsto (fun k => Real.exp (-(s * a k))) atTop (𝓝 (Real.exp (-(s * A)))) := fun a A h =>
    (Real.continuous_exp.tendsto _).comp ((h.const_mul s).neg)
  have hbd : ∀ x : ℝ, 0 ≤ x → ‖Real.exp (-(s * x))‖ ≤ 1 := fun x hx => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact neg_nonpos.2 (mul_nonneg hs hx)
  have hlimL : Tendsto (fun k => ∫ ω, Real.exp (-(s * ∑ i,
      (regMass X β (u (ns (ms k))) (pieceFun (ψ₀ i) (z i) r) ω).toReal)) ∂P) atTop
      (𝓝 (∫ ω, Real.exp (-(s * ∑ i, ∫ x, pieceFun (ψ₀ i) (z i) r x ∂(μ ω))) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_) (integrable_const 1)
      (fun k => Eventually.of_forall fun ω => hbd _ (Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg)) ?_
    · exact (Real.measurable_exp.comp ((measurable_const.mul (Finset.measurable_sum _ fun i _ =>
        (measurable_regMass (continuous_pieceFun (hψ i) (z i) r).measurable
          (hX.field _ (hu0 _) (hu1 _)).measurable).ennreal_toReal)).neg)).aestronglyMeasurable
    · filter_upwards [hwL] with ω hω
      exact hexp _ _ (tendsto_finsetSum _ fun i _ => ((continuous_apply i).tendsto _).comp hω)
  have hlimR : Tendsto (fun k => ∫ p, Real.exp (-(s * (κ * r ^ d * Real.exp (p.2 - v / 2) *
      ∑ i, (regMass X β (u (ns (ms k)) / r) (ψ₀ i) (p.1 i)).toReal)))
      ∂((Measure.pi fun _ : Fin m => P).prod (gaussianReal 0 v))) atTop
      (𝓝 (∫ p, Real.exp (-(s * (κ * r ^ d * Real.exp (p.2 - v / 2) * ∑ i, ∫ x, ψ₀ i x ∂(μ (p.1 i)))))
        ∂((Measure.pi fun _ : Fin m => P).prod (gaussianReal 0 v)))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_) (integrable_const 1)
      (fun k => Eventually.of_forall fun p => hbd _ (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
        (Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg))) ?_
    · exact (Real.measurable_exp.comp ((measurable_const.mul ((measurable_const.mul
        (Real.measurable_exp.comp (measurable_snd.sub_const _))).mul (Finset.measurable_sum _ fun i _ =>
        ((measurable_regMass (hψ i).measurable (hX.field _ (hur0 _) (hur1 _)).measurable).comp
          ((measurable_pi_apply i).comp measurable_fst)).ennreal_toReal))).neg)).aestronglyMeasurable
    · filter_upwards [haeR] with p hp
      exact hexp _ _ ((tendsto_finsetSum _ fun i _ => ((continuous_apply i).tendsto _).comp hp).const_mul _)
  exact le_of_tendsto_of_tendsto' hlimL hlimR fun k =>
    hmain m z hz r hr hr1 hsep ψ₀ hψ hψc hψ0 hψs (u (ns (ms k))) (hu0 _) (hur _) s hs v hv

end Limit

end LBMHigherDim
