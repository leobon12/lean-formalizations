import PositiveQMetric.S18.T18PDc3bR4
import PositiveQMetric.S18.AssemblyLedgerLabelCore
import PositiveQMetric.S17.ProfileBounds

/-!
# L2-Transport: the label certificate carried to the base field (QAUDIT-9 §H2.5 L2, §H2.3(iv))

At an output field `g = ω + F_Z` the label's certificate `g ∈ t18pdc3bEvent D E r z θ` (R4-a's
working event, `S18/T18PDc3bR4.lean`) is S17's local working event for the **recentred** metrics
`D (t18wlRec r z g)`, `E (t18wlRec r z g)` with the label's weight `θ.base.w = e^{−ξ f_i}`.
The ledger clause `hobl` of `S18LedgerLabelCoreWV` (`S18/AssemblyLedgerLabelCoreWV.lean`) asks for
S17's hybrid obligations at the **base** field `ω`, with weight `1`, in the macro unit.

`t18_certificate_transport` converts one into the other at every good base field
(`ω ∈ s18GoodField p D ∩ s18GoodField p E`), deterministically:

* `t18wlRec r z (ω + F) = ω + (F − c)` with `c = h_r(z)(ω + F)` (`addConst_addFun`), so by the Weyl
  identity at `ω` (`s18_shiftField_eq_weighted`) the recentred metrics are `D_ω`, `E_ω` reweighted by
  `ψ = e^{ξ(F − c)}`;
* **domain** (base → certificate): local rectifiability passes to the reweighted metric
  (`t18tr_localRectifiableIn`), and where `w · e^{ξF} = 1` (the data buffer `B`, on which
  `F_Z = f_i`) the certificate's local budget is `e^{−ξc}` times the weight-1 budget at `ω`
  (`t18tr_localBudget_le`), so the ledger's budget `A'` with `e^{−ξc} A' ≤ θ.A` suffices; confinement
  to `Oth ⊆ θ.other n j`;
* **obligation** (certificate → base): the certificate's *general* strict restoration converts to a
  strict restoration for `E_ω` with budget `e^{ξ(c + fb)} · θ.rGeneral` when `F ≥ −fb` on the
  restoration buffers (`t18tr_strictRestoration`; endpoint costs compare through
  `internal_weighted` and `weightedDistOn_const_mul`); the inactive alternative is discharged with the
  ledger's `rI := ⊤` by the same restoration, so the activity predicate is never converted.

No measure theory is used: the statement is pointwise at a good base field.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped _root_.ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ## Generic transfer lemmas for a continuously reweighted metric -/

section Generic

variable {X : Type*} [TopologicalSpace X]

/-- Local rectifiability in a region passes from an lsc metric to any continuous positive
reweighting of it (finite length gives metric continuity, `continuousOn_of_finite_len`, and then
`rectifiable_weighted_iff`). -/
theorem t18tr_localRectifiableIn (M N : LSCMetric X) (ψ : X → ℝ)
    (hψ : Continuous (ψ ∘ M.toExtMetric.val)) (hpos : ∀ x, 0 < ψ x)
    (hN : N.toExtMetric = M.toExtMetric.weighted ψ hψ hpos) {B : Set X} {P : ℝ → X}
    (hP : Continuous P) (h : S17.LocalRectifiableIn M.toExtMetric B P) :
    S17.LocalRectifiableIn N.toExtMetric B P := by
  intro a b ha hab hb hmaps
  have hfin := h a b ha hab hb hmaps
  have hc := M.continuousOn_of_finite_len hP.continuousOn hfin
  have hw := (M.toExtMetric.rectifiable_weighted_iff ψ hψ hpos hab).mpr ⟨hc, hfin.ne⟩
  rw [hN]
  exact lt_top_iff_ne_top.mpr hw.2

/-- **The local budget under reweighting.** If the weight `w` times the reweighting `ψ` is the
constant `κ > 0` on the data buffer `B`, the local `w`-budget of the reweighted metric is at most
`κ` times the weight-1 budget of the original metric (in fact equal, termwise). -/
theorem t18tr_localBudget_le (M N : LSCMetric X) (ψ : X → ℝ)
    (hψ : Continuous (ψ ∘ M.toExtMetric.val)) (hpos : ∀ x, 0 < ψ x)
    (hN : N.toExtMetric = M.toExtMetric.weighted ψ hψ hpos) (w : X → ℝ)
    (hw : Continuous (w ∘ M.toExtMetric.val)) (hwpos : ∀ x, 0 < w x) {κ : ℝ} (hκ : 0 < κ)
    {B W : Set X} (hwψ : ∀ x ∈ B, w x * ψ x = κ) {P : ℝ → X} (hP : Continuous P)
    (hloc : S17.LocalRectifiableIn M.toExtMetric B P) :
    S17.LocalBudget N.toExtMetric w B W P ≤
      ENNReal.ofReal κ * S17.LocalBudget M.toExtMetric (fun _ => 1) B W P := by
  have hterm : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → MapsTo P (Icc a b) B →
      weightedLengthWith (S17.restorationEndpointCost N.toExtMetric B) w P a b =
        ENNReal.ofReal κ *
          weightedLengthWith (S17.restorationEndpointCost M.toExtMetric B) (fun _ => 1) P a b := by
    intro a b ha hab hb hmaps
    have hfin := hloc a b ha hab hb hmaps
    have hc := M.continuousOn_of_finite_len hP.continuousOn hfin
    have hcN : ContinuousOn (N.toExtMetric.pt ∘ P) (Icc a b) := by
      rw [hN]
      exact M.toExtMetric.continuousOn_weighted_of_len_ne_top ψ hψ hpos hab hc hfin.ne
    rw [S17.weightedLengthWith_restorationEndpointCost N.toExtMetric B w P hcN hmaps,
      S17.weightedLengthWith_restorationEndpointCost M.toExtMetric B _ P hc hmaps, hN,
      M.toExtMetric.weightedLen_weighted ψ w hψ hw hpos hwpos hab hc,
      M.toExtMetric.weightedLen_congr_weight (v := fun _ => κ * 1)
        (fun t ht => by rw [hwψ _ (hmaps ht), mul_one])]
    exact M.toExtMetric.weightedLen_const_mul (fun _ => 1) P a b hκ
  unfold S17.LocalBudget
  rw [ENNReal.mul_iSup]
  refine iSup_mono fun l => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_mono fun hl => ?_
  rw [← List.sum_map_mul_left]
  refine le_of_eq (congrArg List.sum (List.map_congr_left fun q hq => ?_))
  obtain ⟨h0, hord, h1, hBW⟩ := hl.2 q hq
  exact hterm _ _ h0 (by exact_mod_cast hord) h1 fun t ht => (hBW ht).1

end Generic

/-- **Endpoint costs under reweighting.** On a buffer `U` where `1 ≤ K ψ`, the intrinsic endpoint
cost of the original metric is at most `K` times that of the `ψ`-reweighted metric. -/
theorem t18tr_restorationEndpointCost_le {X : Type*} (M : ExtMetric X) (ψ : X → ℝ)
    (hψ : Continuous (ψ ∘ M.val)) (hpos : ∀ x, 0 < ψ x) {U : Set X} {K : ℝ} (hK : 0 < K)
    (hKψ : ∀ x ∈ U, 1 ≤ K * ψ x) {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    S17.restorationEndpointCost M U x y ≤
      ENNReal.ofReal K * S17.restorationEndpointCost (M.weighted ψ hψ hpos) U x y := by
  rw [← S17.weightedDistOn_one_eq_restorationEndpointCost]
  have h1 := M.weightedDistOn_mono_weight (w := fun _ => (1 : ℝ)) (v := fun x => K * ψ x) U
    hKψ (x, y)
  rw [M.weightedDistOn_const_mul ψ U (x, y) hK] at h1
  refine h1.trans (le_of_eq ?_)
  congr 1
  exact (M.internal_weighted ψ hψ hpos U ⟨x, hx⟩ ⟨y, hy⟩).symm

section GenericExt

variable {X : Type*} [MetricSpace X]

/-- **Strict restoration under reweighting.** A strict restoration of the `ψ`-reweighted metric
with budget `r` is a strict restoration of the original metric with any budget `r'` exceeding `K·a`
for every `a < r`, provided `1 ≤ K ψ` on every buffer; the profile may be replaced by any `fL` whose
nonpositive set contains that of `f`. -/
theorem t18tr_strictRestoration (M : ExtMetric X) (ψ : X → ℝ)
    (hψ : Continuous (ψ ∘ M.val)) (hpos : ∀ x, 0 < ψ x) {f fL : X → ℝ}
    (hfL : ∀ x, f x ≤ 0 → fL x ≤ 0) {buffers : ℕ → Set X} {K : ℝ} (hK : 0 < K)
    (hKψ : ∀ k, ∀ x ∈ buffers k, 1 ≤ K * ψ x) {r r' : ℝ≥0∞}
    (hr' : ∀ a : ℝ≥0∞, a < r → ENNReal.ofReal K * a < r') {P : C(unitInterval, X)}
    (h : S17.StrictRestoration (M.weighted ψ hψ hpos) f buffers r P) :
    S17.StrictRestoration M fL buffers r' P := by
  obtain ⟨n, s, t, labels, htimes, hcov, hsafe, hsum⟩ := h
  have hmono : ∀ U : Set X, S17.restorationSafe f U ⊆ S17.restorationSafe fL U :=
    fun U => interior_mono fun x hx => ⟨hx.1, hfL x hx.2⟩
  refine ⟨n, s, t, labels, htimes, fun u hu => hfL _ (hcov u hu),
    fun i => ⟨hmono _ (hsafe i).1, hmono _ (hsafe i).2⟩, ?_⟩
  calc ∑ i, S17.restorationEndpointCost M (buffers (labels i))
        (IccExtend zero_le_one P (s i)) (IccExtend zero_le_one P (t i))
      ≤ ∑ i, ENNReal.ofReal K * S17.restorationEndpointCost (M.weighted ψ hψ hpos)
          (buffers (labels i)) (IccExtend zero_le_one P (s i))
          (IccExtend zero_le_one P (t i)) :=
        Finset.sum_le_sum fun i _ => t18tr_restorationEndpointCost_le M ψ hψ hpos hK (hKψ _)
          (interior_subset (hsafe i).1).1 (interior_subset (hsafe i).2).1
    _ = ENNReal.ofReal K * ∑ i, S17.restorationEndpointCost (M.weighted ψ hψ hpos)
          (buffers (labels i)) (IccExtend zero_le_one P (s i))
          (IccExtend zero_le_one P (t i)) := (Finset.mul_sum _ _ _).symm
    _ < r' := hr' _ hsum

end GenericExt

/-! ## Lemma L2 -/

/-- **Lemma L2 (QAUDIT-9 §H2.5, in the form of §H2.3(iv)): the label certificate carried to the
base field.** Let `ω` be a good base field for `D` and `E` and let the output field
`addFun ω F` carry the label's certificate `t18pdc3bEvent D E r z θ`. Write
`c = h_r(z)(ω + F)` (`sphereAvg (addFun ω F) r z`). If the certificate's weight undoes the shift on
the data buffer (`θ.w · e^{ξF} = 1` on `θ.B`, i.e. `θ.w = e^{−ξ f_i}` and `F = f_i` there) and
`F ≥ −fb` on the restoration buffers, then every hybrid code of the **weight-1** hybrid domain at
`ω` (budget `A'` with `e^{−ξc} A' ≤ θ.A`, inserted pieces confined to `Oth ⊆ θ.other n j`) meets the
**weight-1** hybrid obligation at `ω` with inactive budget `⊤`, general budget any
`rG ≥ e^{ξ(c + fb)} · θ.rGeneral`, any profile `fL` that is `≤ 0` where `θ.f` is, and any activity
data `U' b' c1'`. This is the body of the ledger's `hobl` (`S18LedgerLabelCoreWV`) at one label,
with `wS i := 1`, `rI i := ⊤`, `B i, W i, Bt i, buffers i := θ.B, θ.W, θ.Bt, θ.buffers`. -/
theorem t18_certificate_transport (p : Parameters) (D E : Rule p) {ω : Distribution p.d}
    (hωD : ω ∈ s18GoodField p D) (hωE : ω ∈ s18GoodField p E) (F : C(Space p.d, ℝ))
    {r : ℝ} {z : Space p.d} {θ : T18PDc3bArmData p.d}
    (hcert : addFun ω F ∈ t18pdc3bEvent D E r z θ)
    (hwF : ∀ x ∈ θ.base.B, θ.base.w.toContinuousMap x * Real.exp (p.ξ.1 * F x) = 1)
    {fb : ℝ} (hfb : ∀ k, ∀ x ∈ θ.base.buffers k, -fb ≤ F x)
    {fL : Space p.d → ℝ} (hfL : ∀ x, θ.base.f x ≤ 0 → fL x ≤ 0)
    {Oth : Set (Space p.d)} (hOth : ∀ n (j : Fin n), Oth ⊆ θ.base.other n j)
    {A' : ℝ} (hA' : Real.exp (-(p.ξ.1 * sphereAvg (addFun ω F) r z)) * A' ≤ θ.base.A)
    {rG : ℝ≥0∞}
    (hrG : ENNReal.ofReal (Real.exp (p.ξ.1 * (sphereAvg (addFun ω F) r z + fb))) *
      θ.base.rGeneral ≤ rG)
    (U' : Set (Space p.d)) (b' c1' : ℝ) :
    ∀ (n : ℕ) (cd : S17.FiniteHybridCode (Space p.d) n),
      (ω, cd) ∈ S17.localHybridDomain D E (fun _ => 1) θ.base.B θ.base.W θ.base.Bt A'
        (fun _ => Oth) →
      (ω, cd) ∈ S17.localHybridObligation D E (fun _ => 1) U' b' c1' fL θ.base.buffers ⊤ rG := by
  intro n cd hdom
  set c := sphereAvg (addFun ω F) r z with hc
  set G : C(Space p.d, ℝ) := F + ContinuousMap.const (Space p.d) (-c) with hG
  have hrec : t18wlRec r z (addFun ω F) = addFun ω G := addConst_addFun ω F (-c)
  have hDeq := s18_shiftField_eq_weighted p D hωD G
  have hEeq := s18_shiftField_eq_weighted p E hωE G
  rw [← hrec] at hDeq hEeq
  have hGx : ∀ x, G x = F x + -c := fun x => rfl
  -- the certificate's hybrid clause
  obtain ⟨-, hhyb, -⟩ := hcert
  obtain ⟨hinc, hconf, ⟨⟨hrect, hbud, h0, h1⟩, hrectE⟩, hrectBt⟩ := hdom
  have hPc : Continuous (IccExtend zero_le_one (S17.hybridOriginal cd)) :=
    (S17.hybridOriginal cd).continuous.Icc_extend'
  have hAc : Continuous (IccExtend zero_le_one (S17.hybridAssembled cd)) :=
    (S17.hybridAssembled cd).continuous.Icc_extend'
  -- the budget: weight `θ.w · e^{ξ(F − c)} = e^{−ξc}` on `B`
  have hκ : 0 < Real.exp (-(p.ξ.1 * c)) := Real.exp_pos _
  have hwψ : ∀ x ∈ θ.base.B,
      θ.base.w.toContinuousMap x * Real.exp (p.ξ.1 * G x) = Real.exp (-(p.ξ.1 * c)) := by
    intro x hx
    rw [hGx, mul_add, Real.exp_add, ← mul_assoc, hwF x hx, one_mul, mul_neg]
  have hbudg : S17.LocalBudget (D (t18wlRec r z (addFun ω F))).toExtMetric
      (⇑θ.base.w.toContinuousMap) θ.base.B θ.base.W (IccExtend zero_le_one (S17.hybridOriginal cd))
      ≤ ENNReal.ofReal θ.base.A := by
    calc _ ≤ ENNReal.ofReal (Real.exp (-(p.ξ.1 * c))) *
          S17.LocalBudget (D ω).toExtMetric (fun _ => 1) θ.base.B θ.base.W
            (IccExtend zero_le_one (S17.hybridOriginal cd)) :=
          t18tr_localBudget_le (D ω) _ _ _ _ hDeq _
            (θ.base.w.toContinuousMap.continuous.comp hωD.2.2) θ.base.w.pos hκ hwψ hPc hrect
      _ ≤ ENNReal.ofReal (Real.exp (-(p.ξ.1 * c))) * ENNReal.ofReal A' := by gcongr
      _ = ENNReal.ofReal (Real.exp (-(p.ξ.1 * c)) * A') := (ENNReal.ofReal_mul hκ.le).symm
      _ ≤ ENNReal.ofReal θ.base.A := ENNReal.ofReal_le_ofReal hA'
  have hdomg := hhyb n cd ⟨hinc, fun j => (hconf j).mono_right (hOth n j),
    ⟨⟨t18tr_localRectifiableIn (D ω) _ _ _ _ hDeq hPc hrect, hbudg, h0, h1⟩,
      t18tr_localRectifiableIn (E ω) _ _ _ _ hEeq hPc hrectE⟩,
    t18tr_localRectifiableIn (E ω) _ _ _ _ hEeq hAc hrectBt⟩
  obtain ⟨-, hgen⟩ := hdomg
  -- the general restoration converts with `K = e^{ξ(c + fb)}`
  have hK : 0 < Real.exp (p.ξ.1 * (c + fb)) := Real.exp_pos _
  have hKψ : ∀ k, ∀ x ∈ θ.base.buffers k,
      1 ≤ Real.exp (p.ξ.1 * (c + fb)) * Real.exp (p.ξ.1 * G x) := by
    intro k x hx
    rw [← Real.exp_add, hGx]
    apply Real.one_le_exp
    have := hfb k x hx
    nlinarith [p.ξ.2]
  have hgen' := hgen
  dsimp only at hgen'
  rw [hEeq] at hgen'
  refine ⟨Or.inr ?_, ?_⟩
  · refine t18tr_strictRestoration _ _ _ _ hfL hK hKψ (fun a ha => ?_) hgen'
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ha.trans_le le_top)
  · refine t18tr_strictRestoration _ _ _ _ hfL hK hKψ (fun a ha => ?_) hgen'
    refine lt_of_lt_of_le ?_ hrG
    exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hK).ne' ENNReal.ofReal_ne_top ha

/-- **Lemma L2 in the ledger's units.** The same transport with the certificate's thresholds in the
label's unit (`θ.A = AL · c(r)`, `θ.rGeneral ≤ AL_rest · c(r)`): the weight-1 budget at `ω` is
`AL · u_r(z)(ω + F)` with `u = i11RawUnit` (the label unit at the output field), and when that unit
is at most `2 q S` (D3c) the general budget is the ledger's literal `ofReal (2 · Arest · q · S)` for
every `Arest ≥ e^{ξ fb} · AL_rest` (QAUDIT-9 §H2.3(iv): `Arest_ledger := 2 e^{ξ fb} Arest_label`
qualifies). This is exactly `hobl`'s body at one label of `S18LedgerLabelCoreWV`. -/
theorem t18_certificate_transport_unit (p : Parameters) (D E : Rule p) {ω : Distribution p.d}
    (hωD : ω ∈ s18GoodField p D) (hωE : ω ∈ s18GoodField p E) (F : C(Space p.d, ℝ))
    {r : ℝ} {z : Space p.d} {θ : T18PDc3bArmData p.d}
    (hcert : addFun ω F ∈ t18pdc3bEvent D E r z θ)
    (hwF : ∀ x ∈ θ.base.B, θ.base.w.toContinuousMap x * Real.exp (p.ξ.1 * F x) = 1)
    {fb : ℝ} (hfb : ∀ k, ∀ x ∈ θ.base.buffers k, -fb ≤ F x)
    {fL : Space p.d → ℝ} (hfL : ∀ x, θ.base.f x ≤ 0 → fL x ≤ 0)
    {Oth : Set (Space p.d)} (hOth : ∀ n (j : Fin n), Oth ⊆ θ.base.other n j)
    (cf : ℝ → ℝ) (hcf : 0 ≤ cf r) {AL ArestL Arest q S : ℝ} (hA : θ.base.A = AL * cf r)
    (hrest : θ.base.rGeneral ≤ ENNReal.ofReal (ArestL * cf r)) (hArestL : 0 ≤ ArestL)
    (hArest : Real.exp (p.ξ.1 * fb) * ArestL ≤ Arest)
    (hunit : i11RawUnit p cf r z (addFun ω F) ≤ 2 * q * S)
    (U' : Set (Space p.d)) (b' c1' : ℝ) :
    ∀ (n : ℕ) (cd : S17.FiniteHybridCode (Space p.d) n),
      (ω, cd) ∈ S17.localHybridDomain D E (fun _ => 1) θ.base.B θ.base.W θ.base.Bt
        (AL * i11RawUnit p cf r z (addFun ω F)) (fun _ => Oth) →
      (ω, cd) ∈ S17.localHybridObligation D E (fun _ => 1) U' b' c1' fL θ.base.buffers ⊤
        (ENNReal.ofReal (2 * Arest * q * S)) := by
  set c := sphereAvg (addFun ω F) r z with hc
  have hu : i11RawUnit p cf r z (addFun ω F) = cf r * Real.exp (p.ξ.1 * c) := rfl
  have hu0 : 0 ≤ i11RawUnit p cf r z (addFun ω F) := by
    rw [hu]; exact mul_nonneg hcf (Real.exp_pos _).le
  refine t18_certificate_transport p D E hωD hωE F hcert hwF hfb hfL hOth ?_ ?_ U' b' c1'
  · rw [hA, hu, show Real.exp (-(p.ξ.1 * c)) * (AL * (cf r * Real.exp (p.ξ.1 * c))) =
      AL * cf r * (Real.exp (-(p.ξ.1 * c)) * Real.exp (p.ξ.1 * c)) by ring, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, mul_one]
  · have hK0 : 0 ≤ Real.exp (p.ξ.1 * (c + fb)) := (Real.exp_pos _).le
    have hfbL : 0 ≤ Real.exp (p.ξ.1 * fb) * ArestL := mul_nonneg (Real.exp_pos _).le hArestL
    calc ENNReal.ofReal (Real.exp (p.ξ.1 * (c + fb))) * θ.base.rGeneral
        ≤ ENNReal.ofReal (Real.exp (p.ξ.1 * (c + fb))) * ENNReal.ofReal (ArestL * cf r) := by
          gcongr
      _ = ENNReal.ofReal (Real.exp (p.ξ.1 * fb) * ArestL * i11RawUnit p cf r z (addFun ω F)) := by
          rw [← ENNReal.ofReal_mul hK0, hu, mul_add, Real.exp_add]
          congr 1
          ring
      _ ≤ ENNReal.ofReal (2 * Arest * q * S) := by
          apply ENNReal.ofReal_le_ofReal
          calc Real.exp (p.ξ.1 * fb) * ArestL * i11RawUnit p cf r z (addFun ω F)
              ≤ Real.exp (p.ξ.1 * fb) * ArestL * (2 * q * S) :=
                mul_le_mul_of_nonneg_left hunit hfbL
            _ ≤ Arest * (2 * q * S) :=
                mul_le_mul_of_nonneg_right hArest (hu0.trans hunit)
            _ = 2 * Arest * q * S := by ring

end PositiveQMetric

#print axioms PositiveQMetric.t18tr_localRectifiableIn
#print axioms PositiveQMetric.t18tr_localBudget_le
#print axioms PositiveQMetric.t18tr_restorationEndpointCost_le
#print axioms PositiveQMetric.t18tr_strictRestoration
#print axioms PositiveQMetric.t18_certificate_transport
#print axioms PositiveQMetric.t18_certificate_transport_unit
