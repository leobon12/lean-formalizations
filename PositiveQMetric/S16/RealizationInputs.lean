import PositiveQMetric.S16.Contract
import PositiveQMetric.S11.Realization

/-!
# Discharging SV-16 inputs on the §§12.1–12.4 realization

The landed §§12.1–12.4 results (packet PR-SV-11, `PositiveQMetric/S11/Realization.lean`) prove,
for the limiting metric of a realization `ρ : S11Realization d`:
* bounded metric balls (Proposition 12.7, SV-11.15), hence the continuity of `forget`
  (`S16ForgetContinuityInput`, via `LSCMetric.continuous_val_of_bounded_balls`);
* local intrinsic rational density (Proposition 12.7, SV-11.16) — exactly
  `S16LocalRationalDensityInput`;
* the bounded-path germ access of Lemma 12.10 (SV-11.23), stated with sup-norm boxes; the
  Euclidean-ball form `S16BoundedPathGermAccessInput` follows by comparing boxes and balls.
The canonical metric `E` of §13.6 is this limiting metric. The corollary below is Proposition
13.19 for it, conditional only on the two SV-12 inputs (§12.5) not yet landed.
-/

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology
open LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

open HigherDimLFPP S11

/-- A sup-norm box lies in a Euclidean ball of `d + 1` times its half-width. -/
theorem s16_obox_subset_ball {d : ℕ} (x : Rd d) {ε : ℝ} (hε : 0 < ε) :
    HigherDimLFPP.DGZ.obox x ε ⊆ ball x ((d + 2) * ε) := by
  intro z hz
  rw [mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
  have hsum : (∑ i, ‖(z - x) i‖ ^ 2) ≤ ((d + 1) * ε) ^ 2 := by
    calc (∑ i, ‖(z - x) i‖ ^ 2) ≤ ∑ _i : Fin d, ε ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          have h := hz i
          rw [PiLp.sub_apply, Real.norm_eq_abs]
          have h0 : 0 ≤ |z i - x i| := abs_nonneg _
          nlinarith
      _ = d * ε ^ 2 := by simp
      _ ≤ ((d + 1) * ε) ^ 2 := by
          have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          nlinarith [sq_nonneg ε]
  calc Real.sqrt (∑ i, ‖(z - x) i‖ ^ 2) ≤ Real.sqrt (((d + 1) * ε) ^ 2) :=
        Real.sqrt_le_sqrt hsum
    _ = (d + 1) * ε := Real.sqrt_sq (by positivity)
    _ < (d + 2) * ε := by nlinarith

/-- A Euclidean ball lies in the sup-norm box of the same half-width. -/
theorem s16_ball_subset_obox {d : ℕ} (x : Rd d) (r : ℝ) :
    ball x r ⊆ HigherDimLFPP.DGZ.obox x r := by
  intro z hz i
  have h := HigherDimLFPP.DGZ.abs_apply_le_norm (z - x) i
  rw [PiLp.sub_apply] at h
  exact h.trans_lt (by rwa [mem_ball, dist_eq_norm] at hz)

namespace S11.S11Realization
variable {d : ℕ} (ρ : S11Realization d)

/-- The canonical limiting metric of the realization, as the `E` of §13.6. -/
abbrev canonicalE (hd : 3 ≤ d) : ExtMetric (Rd d) := (ρ.metric (by omega)).toExtMetric

/-- `S16ForgetContinuityInput` for the realization metric (Proposition 12.7, SV-11.15). -/
theorem s16_forget (hd : 0 < d) : S16ForgetContinuityInput (ρ.metric hd).toExtMetric :=
  LSCMetric.continuous_val_of_bounded_balls _ (ρ.bounded_unit hd)

/-- `S16LocalRationalDensityInput` for the realization metric (Proposition 12.7, SV-11.16). -/
theorem s16_density (hd : 0 < d) : S16LocalRationalDensityInput (ρ.metric hd).toExtMetric := by
  intro U hU x hx η hη
  obtain ⟨q, hq, -, -, -, -, -, -, hint⟩ := ρ.local_rational_density hd hx hU x.2 hη
  exact ⟨q, hq, hint⟩

/-- `S16BoundedPathGermAccessInput` for the realization metric, from Lemma 12.10 (SV-11.23):
the box form is converted to Euclidean balls. -/
theorem s16_germ (hd : 3 ≤ d) :
    S16BoundedPathGermAccessInput (ρ.metric (by omega)).toExtMetric := by
  have hd0 : 0 < d := by omega
  have hforget : Continuous (ρ.metric (by omega)).toExtMetric.val := ρ.s16_forget hd0
  intro x hx O hO hxO T hT η hη
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.mp hO x hxO
  set ε : ℝ := ε₀ / (2 * (d + 2)) with hεdef
  have hε : 0 < ε := by positivity
  set R : ℝ := (d + 2) * ε with hRdef
  have hR : R = ε₀ / 2 := by
    rw [hRdef, hεdef]
    field_simp
  have hRpos : 0 < R := by rw [hR]; positivity
  have hclosure : closure (ball x R) ⊆ O := by
    rw [closure_ball x hRpos.ne']
    exact (closedBall_subset_ball (by rw [hR]; linarith)).trans hball
  obtain ⟨ρ', r, hρ', -, hbox, hacc⟩ := ρ.germAccess hd hx
    (HigherDimLFPP.DGZ.isOpen_obox x ε) (show x ∈ HigherDimLFPP.DGZ.obox x ε from fun i => by
      simpa using hε) hO hxO T hη
  have hboxε : HigherDimLFPP.DGZ.obox x r ⊆ HigherDimLFPP.DGZ.obox x ε :=
    fun z hz => (hbox (subset_closure hz)).1
  refine ⟨min ρ' (R / 2), R, lt_min hρ' (half_pos hRpos), (min_le_right _ _).trans_lt
    (half_lt_self hRpos), hclosure, ?_⟩
  intro P s t hP _ hfin hlen ⟨u₁, hu₁, hP₁⟩ ⟨u₂, hu₂, hP₂⟩
  obtain ⟨y, ⟨u, hu, rfl⟩, hy, γ, hγ, hγl, -⟩ := hacc P s t hP (lt_top_iff_ne_top.mpr hfin)
    (ENNReal.toReal_le_of_le_ofReal hT hlen)
    ⟨P u₁, ⟨u₁, hu₁, rfl⟩, s16_ball_subset_obox x ρ' (ball_subset_ball (min_le_left _ _) hP₁)⟩
    ⟨P u₂, ⟨u₂, hu₂, rfl⟩, fun hbx => hP₂ ((s16_obox_subset_ball x hε) (hboxε hbx))⟩
  refine ⟨u, hu, fun v => (ρ.metric (by omega)).toExtMetric.val (γ.extend v), 0, 1,
    s16_isCurve_path _ γ, hforget.comp_continuousOn γ.continuous_extend.continuousOn,
    fun v _ => (hγ (Set.projIcc 0 1 zero_le_one v)).2, by simp, by simp, hγl⟩

end S11.S11Realization

/-- SV-16.17 (Proposition 13.19) for the canonical limiting metric of the §§12.1–12.4
realization: `S16ForgetContinuityInput`, `S16LocalRationalDensityInput` and
`S16BoundedPathGermAccessInput` are discharged by the landed PR-SV-11 results; only the two
§12.5 inputs (SV-12.2 rational buffered boxes, SV-12.3 internal lower semicontinuity) remain. -/
theorem s16_signed_local_contract_realization {d : ℕ} (hd : 3 ≤ d) (ρ : S11Realization d)
    (D : LSCMetric (Rd d))
    (hbox : S16RationalBufferedBoxInput (ρ.canonicalE hd))
    (hls : S16InternalLowerSemicontinuityInput (ρ.canonicalE hd))
    {cstar C : ℝ} (hcstar : 0 < cstar) (hcC : cstar < C)
    (hDE : ∀ x y, ENNReal.ofReal cstar * D (x, y) ≤ ρ.canonicalE hd (x, y))
    (hED : ∀ x y, ρ.canonicalE hd (x, y) ≤ ENNReal.ofReal C * D (x, y))
    {V U W : Set (Rd d)} (hO : IsOpen (V ∩ U)) (hOc : IsConnected (V ∩ U)) (hVW : V ⊆ W)
    {I : Type*} [Fintype I] [DecidableEq I]
    (S Fa : I → S16JoiningArc (ρ.canonicalE hd)) (α β : I → ℝ)
    (hαβ : ∀ i, 0 < α i ∧ α i < β i ∧ β i < 1)
    (p r : I → Fin d → ℚ) (hp : ∀ i, (Fa i).curve 1 = ratPt (p i))
    (hr : ∀ i, (S i).curve 1 = ratPt (r i))
    (hSO : ∀ i, (S i).carrier ⊆ V ∩ U) (hpO : ∀ i, ratPt (p i) ∈ V ∩ U)
    (hSS : Pairwise fun i j => Disjoint (S i).carrier (S j).carrier)
    (hFF : Pairwise fun i j => Disjoint (Fa i).carrier (Fa j).carrier)
    (hSF : ∀ i j, Disjoint (S i).carrier (Fa j).carrier)
    (aR : I → ℝ) {c₀ c₁ : ℝ} (hc₀₁ : c₀ < c₁) (haR : ∀ i, 0 < aR i)
    (hshort : ∀ i, (ρ.canonicalE hd).len (S i).curve (α i) (β i) < ENNReal.ofReal (c₀ * aR i))
    (hend : ∀ i, ENNReal.ofReal (aR i) < D ((S i).curve (α i), (S i).curve (β i)))
    {ξ A a ε₀ η₀ : ℝ} (hξ : 0 < ξ) (hA : 0 < A) (ha : 0 < a) (hε₀ : 0 < ε₀)
    (hη₀ : 0 ≤ η₀) (hreserve : 2 * η₀ < cstar * a / 4)
    {Contact : Type*} (leaf : Contact → I) (contact : Contact → Rd d)
    (access : ∀ x, Path ((ρ.canonicalE hd).pt (contact x)) ((ρ.canonicalE hd).pt (ratPt (p (leaf x)))))
    (haccess : ∀ x, pathLength (access x) ≤ ENNReal.ofReal η₀)
    (haccessRange : ∀ x t, (ρ.canonicalE hd).val (access x t) ∈ Vᶜ ∪ ⋃ i, (Fa i).carrier)
    (haccessW : ∀ x t, (ρ.canonicalE hd).val (access x t) ∈ W) :
    ∃ f : Rd d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ V ∩ U ∧
      ∃ (b Arest δ L_T : ℝ), 0 < b ∧ 0 ≤ Arest ∧ Arest = 2 * δ + L_T + 1 ∧
        (∀ x y : Contact, ∀ g : Rd d → ℝ, (∀ z ∈ W, g z = 0) →
          ∃ Q : Path (D.toExtMetric.pt (contact x)) (D.toExtMetric.pt (contact y)),
            (∀ t, D.toExtMetric.val (Q t) ∈ W) ∧
            D.toExtMetric.len (D.toExtMetric.val ∘ Q.extend) 0 1 ≠ ∞ ∧
            D.toExtMetric.weightedLen (fun z => Real.exp (-ξ * (f z + g z)))
              (D.toExtMetric.val ∘ Q.extend) 0 1 < ENNReal.ofReal (a / 2)) ∧
        (∀ (P : ℝ → Rd d) (p₀ p₁ : ℝ), p₀ ≤ p₁ → MapsTo P (Icc p₀ p₁) Vᶜ →
          D.toExtMetric.weightedLen (fun x => Real.exp (-ξ * f x)) P p₀ p₁ =
            D.toExtMetric.len P p₀ p₁) ∧
        (∀ (P : ℝ → Rd d) (p₀ p₁ : ℝ),
          S16BAdmissibleOriginalPath D.toExtMetric (fun x => Real.exp (-ξ * f x)) W A P p₀ p₁ →
          S16BActiveWitness D.toExtMetric (ρ.canonicalE hd) (fun x => Real.exp (-ξ * f x)) U b c₁ P p₀ p₁ ∨
            ∃ L : S16BOriginalLedger (ρ.canonicalE hd) P p₀ p₁, L.count ≤ Fintype.card I ∧
              L.Covers {x | 0 < f x} ∧ L.InRegion W ∧ L.insertedCost < ε₀) ∧
        (∀ (P : ℝ → Rd d) (p₀ p₁ : ℝ),
          S16BAdmissibleOriginalPath D.toExtMetric (fun x => Real.exp (-ξ * f x)) W A P p₀ p₁ →
          ∃ L : S16BOriginalLedger (ρ.canonicalE hd) P p₀ p₁, L.count ≤ 1 ∧
            L.Covers {x | 0 < f x} ∧ L.InRegion W ∧ L.insertedCost ≤ Arest) ∧
        S16BDisjointHybridStability D.toExtMetric (ρ.canonicalE hd) f W U {x | 0 < f x} ξ A b c₁ ε₀ δ L_T := s16_signed_local_contract hd D (ρ.canonicalE hd) (ρ.s16_forget _) hbox (ρ.s16_density _)
    (ρ.s16_germ hd) hls hcstar hcC hDE hED hO hOc hVW S Fa α β hαβ p r hp hr hSO hpO hSS hFF hSF
    aR hc₀₁ haR hshort hend hξ hA ha hε₀ hη₀ hreserve leaf contact access haccess haccessRange
    haccessW

#print axioms s16_signed_local_contract_realization

end PositiveQMetric
