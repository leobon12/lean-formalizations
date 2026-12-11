import PositiveQMetric.S14.MeshAssembly
import PositiveQMetric.Prelim.E24LocalLabels

/-!
# SV-14.11 with literal labels: marginals from SV-14.10, products from SV-12.16

Lemma 13.7, item 1 (paper text lines 3050–3065). The upper good labels are
now the literal events of SV-14.11: a level-`m` site outside the inspected box
`|a|∞ ≤ 3·2^m` is artificially good; an inspected site is good when all its
`2d` signed fine edge distances, normalized by `cᴱ_(r2^-m)`, are at most `T`.
Nice labels are `NiceSitesOf` of two consecutive levels (`niceEvent`).

* **Marginals (SV-14.10 → SV-14.11).** A uniform moment bound for the
  normalized fine edge distances (the conclusion form of
  `fine_point_moment_bound`) gives one deterministic `T` with good-label
  failure `≤ ε/(1+13^d)` (`goodEdge_threshold_uniform`) and nice-label failure
  `≤ ε` (`niceEvent_failure_le`).
* **Products (SV-12.16 → SV-14.11).** `ProductBound` follows from independence
  of the bad events of sites at separation `R` (`productBound_of_separated`).
  That independence is the named input `SeparatedLabelIndependence`; it is
  produced from SV-12.16's local conditional kernels through E-24's
  `e24_permitted_labels_independent` whenever the labels are permitted on
  disjoint fine footprints (`separatedLabelIndependence_of_permitted`).
* **Structure.** The finite-range clauses `hNG`/`hNN` and the good-edge bound
  `hedge` hold by construction (`literalGood_*`).

`meshCoreEventBound_of_literal_labels` feeds all of this into
`meshCoreEventBound_of_steps`, choosing the Peierls constants
`θ = (2·3^d)⁻¹`, `ε = θ^{(R+1)^d}` itself.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
open HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt obox cbox)
open HigherDimLQGMetric.DGZ

namespace PositiveQMetric.S14

/-- `goodEdge_threshold_of_moments` with an arbitrary index type, so that one
deterministic threshold serves every annulus, level and site. -/
theorem goodEdge_threshold_uniform {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (Y : ι → Fin d → Bool → Ω → ℝ≥0∞) {p : ℝ} (hp : 0 < p) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hY : ∀ j i neg, AEMeasurable (fun ω => Y j i neg ω ^ p) P)
    (hmom : ∀ j i neg, (∫⁻ ω, Y j i neg ω ^ p ∂P) ≤ C)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ T : ℝ≥0∞, T ≠ 0 ∧ T ≠ ⊤ ∧ ∀ j, P {ω | ¬ ∀ i neg, Y j i neg ω ≤ T} ≤ ε := by
  set K : ℝ≥0∞ := (2 * d : ℝ≥0∞) * C with hK
  have hKt : K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
    (ENNReal.natCast_ne_top d)) hC
  set T : ℝ≥0∞ := (K / ε + 1) ^ (1 / p) with hT
  have hbase0 : K / ε + 1 ≠ 0 := by simp
  have hbaset : K / ε + 1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top hKt hε.ne', by simp⟩
  have hT0 : T ≠ 0 := by
    rw [hT]; exact (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hbase0) hbaset).ne'
  have hTt : T ≠ ⊤ := by
    rw [hT]; exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hbaset
  refine ⟨T, hT0, hTt, fun j => ?_⟩
  have hb := fine_vertex_failure_of_edge_moments P (Y j) hp C T hT0 hTt (hY j) (hmom j)
  refine hb.trans ?_
  have hTp : T ^ p = K / ε + 1 := by
    rw [hT, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  rw [hTp, ← hK]
  calc K / (K / ε + 1) ≤ K / (K / ε) := ENNReal.div_le_div_left le_self_add _
    _ ≤ ε := by
        by_cases hK0 : K = 0
        · simp [hK0]
        · rw [ENNReal.div_div_cancel hK0 hKt]

/-- The physical level-`m` lattice node of the annulus `(z,r)`. -/
def latNode {d : ℕ} (z : Fin d → ℝ) (r : ℝ) (m : ℕ) (a : Zd d) : Fin d → ℝ :=
  fun i => z i + r * latPt (rscale m) a i

/-- SV-14.10's object: a signed fine edge distance of the annulus `(z,r)` at
level `m`, in the actual weighted metric `e^{-ξG}·E` constrained to the edge
buffer, normalized by `cᴱ_(r2^-m)`. -/
def fineEdgeNorm {d : ℕ} {Ω : Type*} (E : Ω → LSCMetric (Fin d → ℝ)) (ξ : ℝ)
    (G : (Fin d → ℝ) → ℝ → ℕ → Space d → Ω → ℝ) (cE : ℝ → ℝ)
    (z : Fin d → ℝ) (r : ℝ) (m : ℕ) (a : Zd d) (i : Fin d) (neg : Bool) (ω : Ω) : ℝ≥0∞ :=
  (E ω).toExtMetric.weightedDistOn (fun y => Real.exp (-ξ * G z r m (coordEquiv d y) ω))
    {y | ‖y - latNode z r m a‖ < 2 * r * rscale m}
    (latNode z r m a, latNode z r m (coreEdgeTarget a i neg)) /
    ENNReal.ofReal (cE (r * rscale m))

/-- The literal SV-14.11 good label with threshold `T`. -/
def literalGood {d : ℕ} {Ω : Type*}
    (Y : (Fin d → ℝ) → ℝ → ℕ → Zd d → Fin d → Bool → Ω → ℝ≥0∞) (T : ℝ≥0∞)
    (z : Fin d → ℝ) (r : ℝ) (m : ℕ) (a : Zd d) : Set Ω :=
  {ω | ¬ WithinInf ((3 * 2 ^ m : ℕ) : ℤ) a 0 ∨ ∀ i neg, Y z r m a i neg ω ≤ T}

theorem literalGood_measurable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Y : (Fin d → ℝ) → ℝ → ℕ → Zd d → Fin d → Bool → Ω → ℝ≥0∞) (T : ℝ≥0∞)
    (hY : ∀ z r m a i neg, Measurable (Y z r m a i neg)) (z : Fin d → ℝ) (r : ℝ) (m : ℕ)
    (a : Zd d) : MeasurableSet (literalGood Y T z r m a) := by
  classical
  have : literalGood Y T z r m a = {_ω : Ω | ¬ WithinInf ((3 * 2 ^ m : ℕ) : ℤ) a 0} ∪
      ⋂ i, ⋂ neg, {ω | Y z r m a i neg ω ≤ T} := by
    ext ω
    simp only [literalGood, Set.mem_setOf_eq, mem_union, mem_iInter]
  rw [this]
  exact (MeasurableSet.const _).union (MeasurableSet.iInter fun i => MeasurableSet.iInter
    fun neg => measurableSet_le (hY z r m a i neg) measurable_const)

theorem niceEvent_measurable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (GoodEv : ℕ → Zd d → Set Ω) (hG : ∀ m a, MeasurableSet (GoodEv m a)) (m : ℕ) (a : Zd d) :
    MeasurableSet (niceEvent GoodEv m a) := by
  classical
  have : niceEvent GoodEv m a = GoodEv m a ∩
      ⋂ w : Zd d, ({_ω : Ω | ¬ WithinInf 6 w (2 • a)} ∪ GoodEv (m + 1) w) := by
    ext ω
    simp only [niceEvent, NiceSitesOf, Set.mem_setOf_eq, mem_inter_iff, mem_iInter, mem_union,
      imp_iff_not_or]
  rw [this]
  exact (hG m a).inter (MeasurableSet.iInter fun w => (MeasurableSet.const _).union (hG (m + 1) w))

/-- A failed good label is inspected. -/
theorem literalGood_inspected {d : ℕ} {Ω : Type*}
    (Y : (Fin d → ℝ) → ℝ → ℕ → Zd d → Fin d → Bool → Ω → ℝ≥0∞) (T : ℝ≥0∞)
    (z : Fin d → ℝ) (r : ℝ) (m : ℕ) (a : Zd d) (ω : Ω) (h : ω ∉ literalGood Y T z r m a) :
    WithinInf ((3 * 2 ^ m : ℕ) : ℤ) a 0 := by
  by_contra hw
  exact h (Or.inl hw)

/-- The finite-range clause for good labels (with `N = 6`). -/
theorem literalGood_finiteRange {d : ℕ} {Ω : Type*}
    (Y : (Fin d → ℝ) → ℝ → ℕ → Zd d → Fin d → Bool → Ω → ℝ≥0∞) (T : ℝ≥0∞)
    (z : Fin d → ℝ) (r : ℝ) (m : ℕ) (a : Zd d) (ω : Ω) (h : ω ∉ literalGood Y T z r m a) :
    WithinInf ((6 * 2 ^ m : ℕ) : ℤ) a 0 := by
  intro i
  have := literalGood_inspected Y T z r m a ω h i
  have h2 : (1 : ℤ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  push_cast at this ⊢
  linarith

/-- The finite-range clause for nice labels (with `N = 6`). -/
theorem literalNice_finiteRange {d : ℕ} {Ω : Type*}
    (Y : (Fin d → ℝ) → ℝ → ℕ → Zd d → Fin d → Bool → Ω → ℝ≥0∞) (T : ℝ≥0∞)
    (z : Fin d → ℝ) (r : ℝ) (m : ℕ) (a : Zd d) (ω : Ω)
    (h : ω ∉ niceEvent (literalGood Y T z r) m a) :
    WithinInf ((6 * 2 ^ m : ℕ) : ℤ) a 0 := by
  classical
  simp only [niceEvent, NiceSitesOf, mem_setOf_eq, not_and, not_forall] at h
  by_cases hg : ω ∈ literalGood Y T z r m a
  · obtain ⟨w, hw, hwg⟩ := h hg
    have hw' := literalGood_inspected Y T z r (m + 1) w ω hwg
    intro i
    have h1 := hw' i
    have h2 := hw i
    have h3 : (1 : ℤ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    simp only [Pi.zero_apply, sub_zero, Pi.smul_apply, nsmul_eq_mul] at h1 h2 ⊢
    push_cast at h1 h2 ⊢
    rw [pow_succ] at h1
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    rw [abs_le]
    constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2]
  · exact literalGood_finiteRange Y T z r m a ω hg

/-- The good-edge bound holds by construction at inspected sites, and every
node of the working annulus is inspected. -/
theorem literalGood_edge {d : ℕ} {Ω : Type*} (E : Ω → LSCMetric (Fin d → ℝ)) (ξ : ℝ)
    (G : (Fin d → ℝ) → ℝ → ℕ → Space d → Ω → ℝ) (cE : ℝ → ℝ) {T : ℝ≥0∞} (hT : T ≠ ⊤)
    {z : Fin d → ℝ} {r : ℝ} {m : ℕ} {a : Zd d} (hr : 0 < r) (hc : 0 < cE (r * rscale m))
    (ω : Ω) (hω : ω ∈ literalGood (fineEdgeNorm E ξ G cE) T z r m a)
    (hnode : (fun i => z i + r * latPt (rscale m) a i) ∈ workingAnnulus z r)
    (a' : Zd d) (hadj : LAdj a a') :
    (E ω).toExtMetric.weightedDistOn (fun y => Real.exp (-ξ * G z r m (coordEquiv d y) ω))
        {y | ‖y - (fun i => z i + r * latPt (rscale m) a i)‖ < 2 * r * rscale m}
        ((fun i => z i + r * latPt (rscale m) a i),
          (fun i => z i + r * latPt (rscale m) a' i)) ≤
      ENNReal.ofReal (T.toReal * cE (r * rscale m)) := by
  have hins : WithinInf ((3 * 2 ^ m : ℕ) : ℤ) a 0 := by
    intro i
    have hn : ‖(fun i => z i + r * latPt (rscale m) a i) - z‖ < 3 * r := hnode.2
    have hi := (norm_le_pi_norm ((fun i => z i + r * latPt (rscale m) a i) - z) i).trans_lt hn
    have hi' : |r * (rscale m * (a i : ℝ))| < 3 * r := by
      simpa [HigherDimLFPP.DGZ.latPt_apply, Real.norm_eq_abs] using hi
    rw [abs_mul, abs_mul, abs_of_pos hr, abs_of_pos (rscale_pos m)] at hi'
    have hpos := rscale_pos m
    have h' : rscale m * |(a i : ℝ)| < 3 := by
      by_contra hc
      push Not at hc
      nlinarith
    have h2 : rscale m * (2 : ℝ) ^ m = 1 := by unfold rscale; rw [← mul_pow]; norm_num
    have hp : (0 : ℝ) < 2 ^ m := by positivity
    have hia : |(a i : ℝ)| < 3 * (2 : ℝ) ^ m := by
      have heq : |(a i : ℝ)| = (rscale m * |(a i : ℝ)|) * 2 ^ m := by
        rw [mul_comm (rscale m), mul_assoc, h2, mul_one]
      rw [heq]
      nlinarith
    simp only [Pi.zero_apply, sub_zero]
    have : (|a i| : ℝ) < ((3 * 2 ^ m : ℕ) : ℝ) := by push_cast; simpa using hia
    exact_mod_cast this.le
  have hall : ∀ i neg, fineEdgeNorm E ξ G cE z r m a i neg ω ≤ T := by
    rcases hω with hno | hall
    · exact absurd hins hno
    · exact hall
  obtain ⟨i, neg, rfl⟩ := exists_coreEdgeTarget hadj
  have h1 := hall i neg
  unfold fineEdgeNorm at h1
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top] at h1
  calc _ ≤ T * ENNReal.ofReal (cE (r * rscale m)) := h1
    _ = ENNReal.ofReal (T.toReal * cE (r * rscale m)) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hT]

/-- SV-12.16 → SV-14.11 (named input): the bad events of sites at mutual
`∞`-distance more than `R` are independent. -/
def SeparatedLabelIndependence {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (bad : Zd d → Set Ω) (R : ℕ) : Prop :=
  ∀ S : Finset (Zd d), (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ WithinInf (R : ℤ) x y) →
    iIndepSet (fun x : S => bad x.1) P

/-- The product bound of §3 from separated independence. -/
theorem productBound_of_separated {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (bad : Zd d → Set Ω) (R : ℕ) (h : SeparatedLabelIndependence P bad R) :
    ProductBound P bad R := by
  classical
  intro S hS
  have heq := (h S hS).meas_biInter Finset.univ
  have hset : (⋂ x ∈ (Finset.univ : Finset S), bad x.1) = ⋂ x ∈ S, bad x := by
    ext ω; simp only [mem_iInter, Finset.mem_univ, true_implies, Subtype.forall]
  rw [hset] at heq
  rw [heq]
  exact le_of_eq (Finset.prod_coe_sort S (fun a => P (bad a)))

/-- The SV-12.16 route to the input: labels that are E-24-permitted on fine
footprints which are disjoint for separated sites are independent
(`e24_permitted_labels_independent`). -/
theorem separatedLabelIndependence_of_permitted {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WN d → Ω → ℝ}
    (hW : HigherDimLFPP.IsWhiteNoise P W) (bad : Zd d → Set Ω) (R : ℕ)
    (foot : Zd d → Set (Rd d)) (scale : Zd d → Scale)
    (hdisj : ∀ x y, x ≠ y → ¬ WithinInf (R : ℤ) x y → Disjoint (foot x) (foot y))
    (hperm : ∀ S : Finset (Zd d), (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ WithinInf (R : ℤ) x y) →
      E24PermittedLabels P W (fun x : S => foot x.1) (fun x : S => scale x.1)
        (fun x : S => bad x.1)) :
    SeparatedLabelIndependence P bad R := by
  intro S hS
  refine e24_permitted_labels_independent hW _ _ ?_ _ (hperm S hS)
  intro x y hxy
  exact hdisj x.1 y.1 (fun h => hxy (Subtype.ext h)) (hS x.1 x.2 y.1 y.2 fun h => hxy
    (Subtype.ext h))

/-- SV-14.11–13 jointly with the literal SV-14.11 labels
(`meshCoreEventBound_of_literal_labels`). The label marginals come from a
uniform `p`-th moment bound of the normalized fine edge distances (SV-14.10),
the product bounds from separated independence (SV-12.16 via
`separatedLabelIndependence_of_permitted`); the Peierls constants, the
threshold `T`, the inspection box and `N = 6` are chosen here. All other
hypotheses are those of `meshCoreEventBound_of_steps`. -/
theorem meshCoreEventBound_of_literal_labels {d : ℕ} (hd : 3 ≤ d) [NeZero d] {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (h : Ω → Distribution d) (hh : Measurable h)
    (hsph : CoarseSphereAverageIncrementInput P W K h)
    (D E : Ω → LSCMetric (Fin d → ℝ))
    {ξ Q τ a C₀ Cprof : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hτ : 0 < τ) (ha : 0 < a)
    (hdecay : (d : ℝ) - a * τ < 0) (hC₀ : 0 < C₀) (hCprof : 1 ≤ Cprof)
    (cD cE : ℝ → ℝ) (hcD : ∀ r, 0 < r → 0 < cD r) (hcE : ∀ r, 0 < r → 0 < cE r)
    (hprofE : ∀ s r : ℝ, 0 < s → s ≤ r → cE s / cE r ≤ C₀ * (s / r) ^ (ξ * Q - 1))
    (hprofR : ∀ r, 0 < r → ∀ ℓ : ℕ, cE (r * rscale (ℓ + 1)) / cD (r * rscale (ℓ + 1)) ≤
      Cprof * (cE r / cD r) * (2 : ℝ) ^ (2 * τ * ((ℓ : ℝ) + 1)))
    (hns : ∀ q, ∀ᵐ ω ∂P, (E ω).toExtMetric.Nonsingular q)
    (G : (Fin d → ℝ) → ℝ → ℕ → Space d → Ω → ℝ)
    (hGc : ∀ z r n ω, Continuous fun x => G z r n x ω)
    (hGm : ∀ z r n x, Measurable (G z r n x))
    (hGa : ∀ z r n x, G z r n x =ᵐ[P] W (KernelBand.wnsPt K (r * rscale n) x))
    (hcont : ∀ z r (m : Bool) n ω, Continuous ((fun x => Real.exp (-(ξ * G z r n x ω))) ∘
      (toSpace (cond m (E ω) (D ω)).toExtMetric).val))
    -- SV-14.10 for the fine edges: a uniform moment bound
    {p : ℝ} (hp : 0 < p) (Cm : ℝ≥0∞) (hCm : Cm ≠ ⊤)
    (hYm : ∀ z r m a i neg, Measurable (fineEdgeNorm E ξ G cE z r m a i neg))
    (hmomY : ∀ z r m a i neg, (∫⁻ ω, fineEdgeNorm E ξ G cE z r m a i neg ω ^ p ∂P) ≤ Cm)
    -- SV-12.16: independence of the labels of separated sites, for every threshold
    (R : ℕ)
    (hind : ∀ T z r m,
      SeparatedLabelIndependence P (fun b => (literalGood (fineEdgeNorm E ξ G cE) T z r m b)ᶜ) R ∧
      SeparatedLabelIndependence P
        (fun b => (niceEvent (literalGood (fineEdgeNorm E ξ G cE) T z r) m b)ᶜ) R)
    -- SV-14.10: inverse moments of the fine shell crossings
    (Cinv : ℝ≥0∞) (hCinv : Cinv ≠ ⊤) (Lm : ℕ)
    (hY : ∀ z r (m : Bool) ℓ v, AEMeasurable (fun ω =>
      (ENNReal.ofReal (cond m (cE (r * rscale (ℓ + 1))) (cD (r * rscale (ℓ + 1)))) /
        fineShellCrossing D E ξ (G z r) r m ℓ v ω (hcont z r m (ℓ + 1) ω)) ^ a) P)
    (hmom : ∀ z r, 0 < r → ∀ ℓ, Lm ≤ ℓ → ∀ (m : Bool) v,
      (∫⁻ ω, (ENNReal.ofReal (cond m (cE (r * rscale (ℓ + 1))) (cD (r * rscale (ℓ + 1)))) /
        fineShellCrossing D E ξ (G z r) r m ℓ v ω (hcont z r m (ℓ + 1) ω)) ^ a ∂P) ≤ Cinv) :
    ∃ Cτ : ℝ, 0 < Cτ ∧ MeshCoreEventBound P D E rscale (fun ℓ => Cτ * (2 : ℝ) ^ (5 * τ * ℓ))
      (fun r => cE r / cD r)
      (fun z r ω => cD r * Real.exp (ξ * HigherDimLQGMetric.sphereAvg (h ω) r (coordEquiv d z))) := by
  classical
  -- Peierls constants
  set θ : ℝ≥0∞ := (2 * 3 ^ d)⁻¹ with hθdef
  have h3d : (3 : ℝ≥0∞) ^ d ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3dt : (3 : ℝ≥0∞) ^ d ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have hθ0 : θ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.mul_ne_top (by norm_num) h3dt)
  have hθ1 : θ ≤ 1 := by
    rw [hθdef]
    apply ENNReal.inv_le_one.mpr
    calc (1 : ℝ≥0∞) ≤ 2 := by norm_num
      _ ≤ 2 * 3 ^ d := le_mul_of_one_le_right' (one_le_pow₀ (by norm_num))
  have h3 : (3 : ℝ≥0∞) ^ d * θ ≤ 2⁻¹ := by
    rw [hθdef, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      mul_comm (2⁻¹ : ℝ≥0∞), ← mul_assoc, ENNReal.mul_inv_cancel h3d h3dt, one_mul]
  set ε : ℝ≥0∞ := θ ^ ((R + 1) ^ d) with hεdef
  have hε0 : ε ≠ 0 := pow_ne_zero _ hθ0
  have hεt : ε ≠ ⊤ := ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hθ1)
  set c13 : ℝ≥0∞ := 1 + 13 ^ d with hc13
  have hc13t : c13 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨by norm_num, ENNReal.pow_ne_top (by norm_num)⟩
  have hc130 : c13 ≠ 0 := by simp [hc13]
  set εg : ℝ≥0∞ := ε / c13 with hεg
  have hεg0 : 0 < εg := ENNReal.div_pos hε0 hc13t
  -- the deterministic good-edge threshold
  obtain ⟨T₀, hT00, hT0t, hT0⟩ := goodEdge_threshold_uniform P
    (ι := (Fin d → ℝ) × ℝ × ℕ × Zd d)
    (fun j => fineEdgeNorm E ξ G cE j.1 j.2.1 j.2.2.1 j.2.2.2) hp Cm hCm
    (fun j i neg => ((hYm _ _ _ _ i neg).pow_const p).aemeasurable)
    (fun j i neg => hmomY _ _ _ _ i neg) εg hεg0
  have hTpos : 0 < T₀.toReal := ENNReal.toReal_pos hT00 hT0t
  let Good := fun z r m b => literalGood (fineEdgeNorm E ξ G cE) T₀ z r m b
  have hgoodfail : ∀ z r m b, P (Good z r m b)ᶜ ≤ εg := by
    intro z r m b
    refine (measure_mono fun ω hω => ?_).trans (hT0 (z, r, m, b))
    intro hall
    exact hω (Or.inr hall)
  have hεG : ∀ z r m b, P (Good z r m b)ᶜ ≤ ε :=
    fun z r m b => (hgoodfail z r m b).trans (ENNReal.div_le_of_le_mul
      (le_mul_of_one_le_right' (by rw [hc13]; exact le_self_add)))
  have hεN : ∀ z r m b, P (niceEvent (Good z r) m b)ᶜ ≤ ε := by
    intro z r m b
    refine (niceEvent_failure_le P (Good z r) εg (hgoodfail z r) m b).trans (le_of_eq ?_)
    rw [← hc13, hεg, ENNReal.mul_div_cancel hc130 hc13t]
  exact meshCoreEventBound_of_steps hd P hW K h hh hsph D E hξ hQ hτ ha hdecay hTpos hC₀ hCprof
    cD cE hcD hcE hprofE hprofR hns G hGc hGm hGa hcont Good R 6 ε θ hθ1 le_rfl h3
    (fun z r m b => literalGood_measurable _ T₀ hYm z r m b)
    (fun z r m b => niceEvent_measurable _ (literalGood_measurable _ T₀ hYm z r) m b)
    hεG hεN
    (fun z r m => productBound_of_separated P _ R (hind T₀ z r m).1)
    (fun z r m => productBound_of_separated P _ R (hind T₀ z r m).2)
    (fun z r m b ω hω => literalGood_finiteRange _ T₀ z r m b ω hω)
    (fun z r m b ω hω => literalNice_finiteRange _ T₀ z r m b ω hω)
    (fun z r ω m b hω hnode b' hadj => by
      have hr : 0 < r := by
        have h1 := hnode.1
        have h2 := hnode.2
        linarith [norm_nonneg ((fun i => z i + r * latPt (rscale m) b i) - z)]
      exact literalGood_edge E ξ G cE hT0t hr (hcE _ (mul_pos hr (rscale_pos m))) ω hω hnode
        b' hadj)
    Cinv hCinv Lm hY hmom

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.goodEdge_threshold_uniform
#print axioms PositiveQMetric.S14.literalGood_measurable
#print axioms PositiveQMetric.S14.niceEvent_measurable
#print axioms PositiveQMetric.S14.literalGood_inspected
#print axioms PositiveQMetric.S14.literalGood_finiteRange
#print axioms PositiveQMetric.S14.literalNice_finiteRange
#print axioms PositiveQMetric.S14.literalGood_edge
#print axioms PositiveQMetric.S14.productBound_of_separated
#print axioms PositiveQMetric.S14.separatedLabelIndependence_of_permitted
#print axioms PositiveQMetric.S14.meshCoreEventBound_of_literal_labels
