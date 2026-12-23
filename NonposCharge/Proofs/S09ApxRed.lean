import NonposCharge.Defs.S09Cert
import NonposCharge.Proofs.S10NorA
import NonposCharge.Proofs.S08OccSca
import NonposCharge.Proofs.S06InsLevel
import NonposCharge.Proofs.S09LocPath
import PositiveQMetric.S01.StationarySplit

/-!
# Proposition 9.9 (`prop:certapprox`), part 1: reduction to the label `(0,0)`

`exists_label_setup`: for a label `(z,j)` there is a setup `S'` on the same probability space with `Ĥ^{z,j}_ℓ = c_{z,j} + H'_ℓ` and `d̂_t^{z,j} = e^{ξ c_{z,j}} · d'_{t-j}`, almost surely.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Apx

variable {d : ℕ}

/-- `(c D)(x,y;U) = c D(x,y;U)` for all points `x, y`. -/
theorem intDist_smulMet (c : PosReal) (D : ExtMetric (Space d)) (U : Set (Space d)) (x y : Space d) :
    intDist (smulMet c D) U x y = ENNReal.ofReal c * intDist D U x y := by
  let e : D.Space ≃ (smulMet c D).Space := Equiv.refl (Space d)
  have h := internalEDist_image_of_edist_eq e (c := ENNReal.ofReal c) (ENNReal.ofReal_pos.2 c.2).ne' ENNReal.ofReal_ne_top
    (fun a b => smulMet_apply c D a b) (D.pt '' U) (D.pt x) (D.pt y)
  rw [← image_comp] at h
  exact h

/-- The path metric of `f ∘ (z + r ·)`. -/
theorem affMet_pathMet (ξ : ℝ) (f g : C(Space d, ℝ)) (c r : PosReal) (z : Space d) (h : ∀ x, f (z + (r : ℝ) • x) = g x) :
    affMet c r z (pathMet ξ f) = smulMet (c * r) (pathMet ξ g) := by
  refine ExtMetric.ext fun ⟨x, y⟩ => ?_
  have h1 := S01.weightedDistanceIn_similarity ξ f.continuous z r.2 univ x y
  have hu : (fun u => z + (r : ℝ) • u) '' (univ : Set (Space d)) = univ :=
    image_univ_of_surjective fun w => ⟨(r : ℝ)⁻¹ • (w - z), by
      simp only [smul_smul, mul_inv_cancel₀ r.2.ne', one_smul, add_sub_cancel]⟩
  rw [hu] at h1
  rw [affMet_apply, smulMet_apply, pathMet_apply, pathMet_apply, h1, Nor.ofReal_mul, mul_assoc]
  simp only [h]

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- An upper bound for `d_t(x,y;U)`. -/
theorem intDist_dMet_le (S : Setup K P) {ξ : ℝ} (hξ : 0 < ξ) (t : ℝ≥0) (ω : Ω) (U : Set (Space d)) (x y : Space d) :
    intDist (S.dMet ξ t ω) U x y ≤ ENNReal.ofReal (S.a ξ t)⁻¹ * weightedDistanceIn ξ (S.sharp t ω) U x y := by
  have e : ENNReal.ofReal (((toPos (S.a ξ t))⁻¹ : PosReal) : ℝ) = ENNReal.ofReal (S.a ξ t)⁻¹ := by
    rw [Positive.coe_inv, coe_toPos (S.a_pos hξ t)]
  rw [Setup.dMet, intDist_smulMet, e]
  refine mul_le_mul' le_rfl ?_
  by_cases hxy : x ∈ U ∧ y ∈ U
  · rw [intDist_pathMet ξ _ hxy.1 hxy.2]
    refine (S04.fieldLfppMetric_internal_eq_euclidean_weightedDistOn ξ _ U x y).ge.trans ?_
    exact fieldLfppMetric_internal_le_weightedDistanceIn ξ _ U x y
  · have h : weightedDistanceIn ξ (S.sharp t ω) U x y = ∞ := by
      by_contra hne
      obtain ⟨Q, -⟩ := iInf_lt_iff.1 (lt_top_iff_ne_top.2 hne)
      exact hxy (Q.2.1.mem_of_mapsTo Q.2.2)
    rw [h]; exact le_top

theorem dMet_isLocallyRegular (S : Setup K P) (ξ : ℝ) (t : ℝ≥0) (ω : Ω) : IsLocallyRegular (S.dMet ξ t ω) :=
  Nor.isLocallyRegular_smulMet (pathMet_isLocallyRegular ξ _) _

theorem continuous_coarseAt (S : Setup K P) (z : Space d) (j : ℕ) (ω : Ω) : Continuous fun x => S.coarseAt z j x ω :=
  ((S.continuous_H j.cast_nonneg ω).comp (by fun_prop : Continuous fun x : Space d => z + (2 : ℝ) ^ (-(j : ℝ)) • x)).sub continuous_const

/-- **The label `(z,j)`** in terms of a setup `S'` on the same space. -/
theorem exists_label_setup (hd : 3 ≤ d) (S : Setup K P) (ξ : ℝ) (z : Space d) (j : ℕ) :
    ∃ S' : Setup K P, ∀ t : ℝ≥0, (j : ℝ≥0) ≤ t → ∀ᵐ ω ∂P,
      labelEta (S.levels ω) z j = (fun l x => S'.levels ω l x + S.coarseAt z j x ω) ∧
      labelMet ξ (S.kap ξ t) (S.levels ω) (S.dMet ξ t ω) z j =
        weylMet (S'.dMet ξ (t - j) ω) (fun x => Real.exp (ξ * S.coarseAt z j x ω)) := by
  obtain ⟨S', -, hS'⟩ := Occ.exists_scaled S j z
  refine ⟨S', fun t hjt => ?_⟩
  have h1 : ∀ᵐ ω ∂P, ∀ l : ℕ, ∀ y, S.H (j + 0) (j + (l : ℝ)) (Occ.aff z ((2 : ℝ) ^ (-(j : ℝ))) y) ω = S'.H 0 l y ω :=
    ae_all_iff.2 fun l => hS' 0 l l.cast_nonneg
  have h2 : ∀ᵐ ω ∂P, ∀ l : ℕ, ∀ k : ℕ, (k : ℝ≥0) ≤ ((j + l : ℕ) : ℝ≥0) → ∀ x : Space d,
      S.H 0 ((j + l : ℕ) : ℝ≥0) x ω = S.H 0 k x ω + S.H k ((j + l : ℕ) : ℝ≥0) x ω :=
    ae_all_iff.2 fun l => ae_band_split hd S _
  have hsub : ((t - j : ℝ≥0) : ℝ) = t - j := by rw [NNReal.coe_sub hjt, NNReal.coe_natCast]
  filter_upwards [h1, h2, hS' 0 ((t - j : ℝ≥0) : ℝ) (t - j : ℝ≥0).2, ae_band_split hd S t] with ω h1 h2 h3 h4
  constructor
  · funext l x
    have e1 := h1 l x
    have e2 := h2 l j (by exact_mod_cast Nat.le_add_right j l) (z + (2 : ℝ) ^ (-(j : ℝ)) • x)
    rw [NNReal.coe_natCast, Nat.cast_add] at e2
    rw [add_zero, Occ.aff] at e1
    simp only [labelEta, Setup.levels, Setup.coarseAt, Nat.cast_add]
    rw [e2, e1]; ring
  · let g : C(Space d, ℝ) := ⟨_, continuous_coarseAt S z j ω⟩
    let r : PosReal := twoPow (-(j : ℝ))
    have e : ∀ x, S.sharp t ω (z + (r : ℝ) • x) = (S'.sharp (t - j) ω + ContinuousMap.const (Space d) (S.H 0 j z ω) + g : C(Space d, ℝ)) x := fun x => by
      have e1 := h3 x
      have e2 := h4 j hjt (z + (2 : ℝ) ^ (-(j : ℝ)) • x)
      rw [add_zero, Occ.aff, hsub, add_sub_cancel] at e1
      change S.H 0 t (z + (2 : ℝ) ^ (-(j : ℝ)) • x) ω = S'.H 0 ((t - j : ℝ≥0) : ℝ) x ω + S.H 0 j z ω + S.coarseAt z j x ω
      rw [e2, e1, Setup.coarseAt, hsub]; ring
    have ha : S.a ξ (t - j) = S'.a ξ (t - j) := S.a_eq S' ξ _
    rw [labelMet, Setup.dMet, Nor.affMet_smulMet, affMet_pathMet ξ _ _ _ _ z e, pathMet_add, pathMet_add_const, Nor.weylMet_smulMet, Nor.smulMet_smulMet, Setup.dMet,
      Nor.weylMet_smulMet, unitAt, Setup.kap, ha]
    congr 1
    change (twoPow (-(j : ℝ)) * (toPos (S'.a ξ (t - j)) * (toPos (S.a ξ t))⁻¹) * expPos (ξ * S.H 0 j z ω))⁻¹ * (toPos (S.a ξ t))⁻¹ * twoPow (-(j : ℝ)) * expPos (ξ * S.H 0 j z ω) = _
    generalize twoPow (-(j : ℝ)) = A; generalize toPos (S'.a ξ (t - j)) = B; generalize toPos (S.a ξ t) = C; generalize expPos (ξ * S.H 0 j z ω) = E
    simp only [mul_inv, inv_inv]
    calc A⁻¹ * (B⁻¹ * C) * E⁻¹ * C⁻¹ * A * E = (A⁻¹ * A) * (C * C⁻¹) * (E⁻¹ * E) * B⁻¹ := by ac_rfl
      _ = B⁻¹ := by simp

end NonposCharge.Proofs.Apx
