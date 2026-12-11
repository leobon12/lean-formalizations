import PositiveQMetric.S15.BridgedCentreRule
import PositiveQMetric.S21.LscCode

/-!
# PR-SV-15 round 4: the §12 local rule from S21's sublevel locality

`CentreLocalRuleInput` asks for the §12 local rule on annular buffers: a code `F_k` of the
normalized internal metric of a buffer `U_k ⊇ annulusBox(x, ρ_{k+1}, ρ_k)`, measurable for the field
modulo constants on `W_k ⊆ ann(x, ρ_k/128, 2(√d+1)ρ_k)`. Take `U_k` the (compact) annulus box itself
and `W_k = ann(x, ρ_k/128, (√d+1)ρ_k)` (open, containing `U_k` and the sphere `∂B(x, ρ_{k+1})`);
then S21's Cantor code (`S21LscCode`, `s21LscEncode`; the lower semicontinuity of the normalized
internal metric is A.2) turns S21's **`S21LocalSublevelInput`** (each sublevel event of
`e^{-ξ h_r(z)} ρ_A` is a.s. equal to an event of the field modulo constants on `U`) into the local
rule, exactly as in S21's `s21_chainAnnularMetricLocality_of_sublevel`. The cores of the chain are
then the cores of the annulus boxes themselves, and their (13.1) domination is a statement about
one annulus at a time (`CentreCoreDominationInput`).

* `le_dist_of_not_mem_obox`.
* `CentreCoreDominationInput ξ0 cp Y`: for some `κ > 0`, every centre `x`, radius `r` and
  `ε > 0`, a.s. the core excess of the annulus box `annulusBox(x, r, 64r)` normalized by
  `cp(κr) e^{ξ h_r(x)}` is at most `|Y_{r,x,ε}|` ((13.1) admissibility, SV-13.2).
* **`centreLocalRule_of_sublevel`**.
* **`i11_cappedSpanEnvelope_of_sublevel`** (`d ≤ 3`, `0 ≤ Q`): the capped span envelope from
  `S21LocalSublevelInput`, `CentreCoreDominationInput`, `CanonicalCoreMomentsInput` and (13.2);
  **`i11_cappedSpanEnvelope_final`**: the same with `0 < Q` taken from XFER-1 (`d = 3`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric.S15

variable {d : ℕ}

/-- Points outside the open cube of radius `r` are at distance at least `r`. -/
theorem le_dist_of_not_mem_obox {x z : Space d} {r : ℝ}
    (hz : z ∉ HigherDimLFPP.DGZ.obox x r) : r ≤ dist z x := by
  refine not_lt.mp fun h => hz fun i => ?_
  have hc : ‖(fun j : Fin d => (z - x) j) i‖ = |z i - x i| := by simp [Real.norm_eq_abs]
  have h1 := norm_le_pi_norm (fun j : Fin d => (z - x) j) i
  rw [hc] at h1
  have h2 := PositiveQMetric.cubicalRadius_le_norm (z - x)
  rw [dist_eq_norm] at h
  unfold cubicalRadius at h2
  linarith

/-- **The (13.1) domination of the annulus-box cores**: for some `κ > 0`, every centre `x`, radius
`r > 0` and `ε > 0`, almost surely the core excess of `annulusBox(x, r, 64r)` (internal metric of
the box itself) normalized by `cp(κ r) e^{ξ h_r(x)}` is at most `|Y_{r,x,ε}|`. -/
def CentreCoreDominationInput (ξ0 : ℝ) (cp : ℝ → ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (h : Ω → HigherDimLQGMetric.DistRd d) (A : Ω → ExtMetric (Space d))
    (Y : ℝ → Space d → ℝ → Ω → ℝ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ (x : Space d) (r : ℝ), 0 < r → ∀ ε : ℝ, 0 < ε →
    ∀ᵐ ω ∂P, localCoreExcess (localRho (A ω) (annulusBox x r (64 * r)))
      (annulusBox x r (64 * r)) (HigherDimLFPP.DGZ.cbox x r) (HigherDimLFPP.DGZ.obox x (64 * r)) ε
      (cp (κ * r) * Real.exp (ξ0 * HigherDimLQGMetric.sphereAvg (h ω) r x)) ≤
      ENNReal.ofReal |Y r x ε ω|

/-- **The §12 local rule from S21's sublevel locality** (code space `S21LscCode`). -/
theorem centreLocalRule_of_sublevel {p : Assembly.Parameters} {D : Assembly.Rule p}
    (hsub : S21LocalSublevelInput p D) {cp : ℝ → ℝ}
    {Y : ℝ → Space p.d → ℝ → HigherDimLQGMetric.DistRd p.d → ℝ}
    (hdom : CentreCoreDominationInput p.ξ.1 cp (Interfaces.i11Law p) id
      (Interfaces.i11Metric D) Y) :
    CentreLocalRuleInput p.ξ.1 cp (Interfaces.i11Law p) id (Interfaces.i11Metric D)
      (S := S21LscCode) (fun s x y => s21LscEval s (x, y)) Y := by
  obtain ⟨κ, hκ, hdom⟩ := hdom
  refine ⟨κ, hκ, fun ρm hρm Rr hRr x ρ jtop hρ hmarg hlow hcl => ?_⟩
  have hsd : 0 ≤ Real.sqrt (p.d : ℝ) := Real.sqrt_nonneg _
  have hρpos : ∀ k, 0 < ρ k := fun k => by rw [hρ]; positivity
  have hρ1 : ∀ k, ρ (k + 1) = ρ k / 64 := by
    intro k
    rw [hρ, hρ]
    have : jtop - ((k + 1 : ℕ) : ℤ) = (jtop - (k : ℤ)) - 1 := by push_cast; ring
    rw [this, zpow_sub_one₀ (by norm_num : (64 : ℝ) ≠ 0)]
    ring
  have hρle : ∀ k, ρ k ≤ ρ 0 := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [hρ1]; linarith [hρpos k]
  set U : ℕ → Set (Space p.d) := fun k => annulusBox x (ρ (k + 1)) (ρ k) with hUdef
  set W : ℕ → Set (Space p.d) := fun k =>
    HigherDimLQGMetric.ann x ((1 / 128 : ℝ) * ρ k) ((Real.sqrt p.d + 1) * ρ k) with hWdef
  have hUc : ∀ k, IsCompact (U k) := fun k => isCompact_annulusBox _ _ _
  have hWo : ∀ k, IsOpen (W k) := fun k => HigherDimLQGMetric.isOpen_ann _ _ _
  have hUW : ∀ k, U k ⊆ W k := by
    intro k y hy
    have h1 := le_dist_of_not_mem_obox hy.2
    have h2 := dist_le_of_mem_cbox (hρpos k).le hy.1
    rw [dist_eq_norm] at h1 h2
    rw [hρ1] at h1
    have := hρpos k
    exact ⟨by linarith, by nlinarith⟩
  have hSW : ∀ k, Metric.sphere x (ρ (k + 1)) ⊆ W k := fun k =>
    s21_sphere_subset_ann x (by rw [hρ1]; linarith [hρpos k])
      (by rw [hρ1]; nlinarith [hρpos k])
  have key : ∀ (k : ℕ) (i : ℚ × ℕ), ∃ T : Set (HigherDimLQGMetric.DistRd p.d),
      MeasurableSet[restrictionSigma (id : HigherDimLQGMetric.DistRd p.d → _) (W k)] T ∧
      T =ᵐ[Interfaces.i11Law p] {g | s21BasisEnum (Space p.d × Space p.d) i.2 ⊆
        {q | ENNReal.ofReal (i.1 : ℝ) <
          ENNReal.ofReal (Real.exp (-p.ξ.1 * HigherDimLQGMetric.sphereAvg g (ρ (k + 1)) x)) *
            localRho (D g).toExtMetric (U k) q.1 q.2}} := fun k i =>
    hsub (W k) (hWo k) (U k) (hUc k) (hUW k) x (ρ (k + 1)) (hρpos _) (hSW k) i
  choose T hTm hTeq using key
  refine ⟨U, W, fun k g => fun i => @ite ℝ (g ∈ T k i) (Classical.dec _) 1 0,
    ?_, fun k => subset_rfl, ?_, ?_, ?_, ?_⟩
  · -- the boxes lie in the constraint
    intro k y hy
    by_contra hn
    have h1 := hcl y hn
    have h2 := dist_le_of_mem_cbox (hρpos k).le hy.1
    rw [dist_comm] at h1
    have := hρle k
    have := hρpos 0
    nlinarith
  · intro k
    refine ann_subset_ann le_rfl ?_
    nlinarith [hρpos k]
  · intro k
    have hcoord : ∀ i : ℚ × ℕ, Measurable[restrictionSigma
        (id : HigherDimLQGMetric.DistRd p.d → _) (W k)]
          (fun g => @ite ℝ (g ∈ T k i) (Classical.dec _) 1 0) := fun i =>
      Measurable.ite (hTm k i) measurable_const measurable_const
    let _ : MeasurableSpace (HigherDimLQGMetric.DistRd p.d) :=
      restrictionSigma (id : HigherDimLQGMetric.DistRd p.d → _) (W k)
    exact measurable_pi_iff.mpr hcoord
  · intro k
    have hall : ∀ᵐ g ∂Interfaces.i11Law p, ∀ i : ℚ × ℕ, (g ∈ T k i ↔ g ∈
        {g | s21BasisEnum (Space p.d × Space p.d) i.2 ⊆
          {q | ENNReal.ofReal (i.1 : ℝ) <
            ENNReal.ofReal (Real.exp (-p.ξ.1 * HigherDimLQGMetric.sphereAvg g (ρ (k + 1)) x)) *
              localRho (D g).toExtMetric (U k) q.1 q.2}}) :=
      ae_all_iff.mpr fun i => (hTeq k i).mem_iff
    filter_upwards [hall] with g hg y _ z _
    set f : HigherDimLQGMetric.DistRd p.d → Space p.d × Space p.d → ℝ≥0∞ := fun g q =>
      ENNReal.ofReal (Real.exp (-p.ξ.1 * HigherDimLQGMetric.sphereAvg g (ρ (k + 1)) x)) *
        localRho (D g).toExtMetric (U k) q.1 q.2 with hf
    have hcode : (fun i => @ite ℝ (g ∈ T k i) (Classical.dec _) 1 0) = s21LscEncode (f g) := by
      funext i
      unfold s21LscEncode
      by_cases h : g ∈ T k i
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true ((hg i).mp h))]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
          ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h ((hg i).mpr h')))]
    have h1 : s21LscEval (s21LscEncode (f g)) (y, z) = f g (y, z) :=
      s21_lscEval_encode (s21_normLocalRho_lsc p D g (hUc k) _ ENNReal.ofReal_ne_top) (y, z)
    rw [← hcode] at h1
    exact h1
  · intro ε hε k
    have e : ρ k = 64 * ρ (k + 1) := by rw [hρ1]; ring
    show ∀ᵐ ω ∂Interfaces.i11Law p, localCoreExcess
      (localRho (Interfaces.i11Metric D ω) (annulusBox x (ρ (k + 1)) (ρ k)))
      (annulusBox x (ρ (k + 1)) (ρ k))
      (HigherDimLFPP.DGZ.cbox x (ρ (k + 1))) (HigherDimLFPP.DGZ.obox x (ρ k)) ε
      (cp (κ * ρ (k + 1)) * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (id ω) (ρ (k + 1)) x)) ≤
      ENNReal.ofReal |Y (ρ (k + 1)) x ε ω|
    rw [e]
    exact hdom x (ρ (k + 1)) (hρpos _) ε hε

/-- **Lemma 13.14 in SV-18.5's capped form for a canonical rule, from S21's sublevel locality,
the (13.1) domination of the annulus-box cores, the §10 core moments and (13.2)** (`d ≤ 3`,
`0 ≤ Q`). The local rule (S21's code), the core moments' use, the profile ratios, the initial
envelope, the centre units, their ratios and moments (Lemma 2.1), the unit cover and the dense
count (Lemma 2.3) are proved. -/
theorem i11_cappedSpanEnvelope_of_sublevel {p : Assembly.Parameters} (hd3 : p.d ≤ 3)
    (hQ : 0 ≤ Assembly.Q p) (H : Interfaces.XferS11Inputs p)
    {D : Assembly.Rule p} (hD : Assembly.Canonical p D) (hDpre : Assembly.PreStrong p D)
    {cp : ℝ → ℝ} (hc0 : ∀ r, 0 < r → 0 ≤ cp r) {ξ Q : ℝ} (hraw : RawProfileRatioInput cp ξ Q)
    {Y : ℝ → Space p.d → ℝ → HigherDimLQGMetric.DistRd p.d → ℝ}
    (hY : CanonicalCoreMomentsInput (Interfaces.i11Law p) Y)
    (hsub : S21LocalSublevelInput p D)
    (hdom : CentreCoreDominationInput p.ξ.1 cp (Interfaces.i11Law p) id
      (Interfaces.i11Metric D) Y) :
    ∃ AH₀ : ℝ, ∀ AH : ℝ, AH₀ ≤ AH →
      S18CappedSpanEnvelopeInput (Interfaces.i11Law p) (Interfaces.i11Metric D)
        (Interfaces.i11RawUnit p cp) AH :=
  i11_cappedSpanEnvelope_of_localRule hd3 hQ H hD hDpre hc0 hraw hY
    (fun s x y => s21LscEval s (x, y)) (s21_lscCode_ev_lsc p.d)
    (centreLocalRule_of_sublevel hsub hdom)

/-- **The final form for IF-11** (`d ≤ 3`, i.e. `d = 3` since `Parameters.dimension : 3 ≤ d`; the
sign of `Q` comes from the transfer bundle's `0 < Q`): Lemma 13.14 in SV-18.5's capped form for a
canonical rule from XFER-1, S21's sublevel locality (PR-SV-21), the (13.1) domination of the
annulus-box cores (SV-13.2), the §10 core moments and (13.2). -/
theorem i11_cappedSpanEnvelope_final {p : Assembly.Parameters} (hd3 : p.d ≤ 3)
    (H : Interfaces.XferS11Inputs p)
    {D : Assembly.Rule p} (hD : Assembly.Canonical p D) (hDpre : Assembly.PreStrong p D)
    {cp : ℝ → ℝ} (hc0 : ∀ r, 0 < r → 0 ≤ cp r) {ξ Q : ℝ} (hraw : RawProfileRatioInput cp ξ Q)
    {Y : ℝ → Space p.d → ℝ → HigherDimLQGMetric.DistRd p.d → ℝ}
    (hY : CanonicalCoreMomentsInput (Interfaces.i11Law p) Y)
    (hsub : S21LocalSublevelInput p D)
    (hdom : CentreCoreDominationInput p.ξ.1 cp (Interfaces.i11Law p) id
      (Interfaces.i11Metric D) Y) :
    ∃ AH₀ : ℝ, ∀ AH : ℝ, AH₀ ≤ AH →
      S18CappedSpanEnvelopeInput (Interfaces.i11Law p) (Interfaces.i11Metric D)
        (Interfaces.i11RawUnit p cp) AH :=
  i11_cappedSpanEnvelope_of_sublevel hd3 H.hQ.le H hD hDpre hc0 hraw hY hsub hdom

end PositiveQMetric.S15

#print axioms PositiveQMetric.S15.i11_cappedSpanEnvelope_final
#print axioms PositiveQMetric.S15.le_dist_of_not_mem_obox
#print axioms PositiveQMetric.S15.centreLocalRule_of_sublevel
#print axioms PositiveQMetric.S15.i11_cappedSpanEnvelope_of_sublevel
