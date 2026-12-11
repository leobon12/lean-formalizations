import PositiveQMetric.Bridges.IndepMixedScale
import PositiveQMetric.Prelim.E24I11Density

/-!
# INDEP-1: intrinsic tests for zero seed cost (`A ≤ 0`)

E-24's sandwich quantifies over every real `A`. For `A ≤ 0` both coefficients `A` and `A/2` enter
mixed success through `ofReal`, i.e. as `0`: the seed clause asks for an `E`-nonsingular point on
every `D`-arm (connector of cost `0`), and when also `ε ≤ 0` the connector clause asks that every
`D`-arm meets every `E`-arm. The tests of `IndepIntrinsic` have no reserve there, so two variants:

* `IntrinsicSuccess2 … ε A₁ A₂ C`: connector clause at `(ε, A₁)`, seed clause at `A₂` (the seed
  clause at `A₂ = 1` certifies a nonsingular arm point: a distinct point at finite internal cost);
* `IntrinsicMeet … A₂ C`: every coded `D`-arm meets every coded `E`-arm, and the seed clause.

For each: universal measurability in the code, invariance under a positive finite constant, (I)
(test ⇒ literal mixed success) and (S) (literal mixed success ⇒ test) in inequality form.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.Bridges

open S14

variable {d : ℕ}

/-! ### The two tests -/

/-- Connector clause at `(ε, A₁)`, seed clause at `A₂`. -/
def IntrinsicSuccess2 (dA eA : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (eK : ℕ → ℕ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞) (ε A₁ A₂ C : ℝ) (z : Fin d → ℝ) (r : ℝ) :
    Prop :=
  (∀ P R : ArmCodeSpace d, ArmOK dA z r P → ArmOK eA z r R →
    ∃ j : ℕ, ∃ t u : unitInterval, eKlim eK j (R t) (P u) <
      ENNReal.ofReal ε * armLen eA R + ENNReal.ofReal A₁ * armLen dA P) ∧
  (∀ P : ArmCodeSpace d, ArmOK dA z r P →
    ∃ j n : ℕ, ∃ q ∈ Metric.closedBall z (C * r), ∃ u : unitInterval,
      eKlim eK j q (P u) + sepPen n q (P u) < ENNReal.ofReal A₂ * armLen dA P)

/-- Every coded `D`-arm meets every coded `E`-arm; seed clause at `A₂`. -/
def IntrinsicMeet (dA eA : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (eK : ℕ → ℕ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞) (A₂ C : ℝ) (z : Fin d → ℝ) (r : ℝ) :
    Prop :=
  (∀ P R : ArmCodeSpace d, ArmOK dA z r P → ArmOK eA z r R → ∃ t u : unitInterval, R t = P u) ∧
  (∀ P : ArmCodeSpace d, ArmOK dA z r P →
    ∃ j n : ℕ, ∃ q ∈ Metric.closedBall z (C * r), ∃ u : unitInterval,
      eKlim eK j q (P u) + sepPen n q (P u) < ENNReal.ofReal A₂ * armLen dA P)

/-! ### Measurability -/

theorem isClosed_armMeet :
    IsClosed {PR : ArmCodeSpace d × ArmCodeSpace d | ∃ t u : unitInterval, PR.2 t = PR.1 u} := by
  have hc : IsClosed {x : (ArmCodeSpace d × ArmCodeSpace d) × (unitInterval × unitInterval) |
      x.1.2 x.2.1 = x.1.1 x.2.2} :=
    isClosed_eq (continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd.fst))
      (continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd.snd))
  have h := isClosedMap_fst_of_compactSpace _ hc
  convert h using 1
  ext PR
  simp only [mem_ofPred_eq, mem_image, Prod.exists]
  constructor
  · rintro ⟨t, u, h⟩
    exact ⟨PR.1, PR.2, t, u, h, rfl⟩
  · rintro ⟨P, R, t, u, h, rfl⟩
    exact ⟨t, u, h⟩

theorem uMeasurableSet_intrinsicSuccess2 {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    (dA eA : S → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (eK : S → ℕ → ℕ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (hdAt : ∀ s, LowerSemicontinuous (fun xy : (Fin d → ℝ) × (Fin d → ℝ) => dA s xy.1 xy.2))
    (hdAm : Measurable (fun p : S × ((Fin d → ℝ) × (Fin d → ℝ)) => dA p.1 p.2.1 p.2.2))
    (heAt : ∀ s, LowerSemicontinuous (fun xy : (Fin d → ℝ) × (Fin d → ℝ) => eA s xy.1 xy.2))
    (heAm : Measurable (fun p : S × ((Fin d → ℝ) × (Fin d → ℝ)) => eA p.1 p.2.1 p.2.2))
    (heKt : ∀ s j n, Continuous (fun xy : (Fin d → ℝ) × (Fin d → ℝ) => eK s j n xy.1 xy.2))
    (heKm : ∀ j n, Measurable (fun p : S × ((Fin d → ℝ) × (Fin d → ℝ)) =>
      eK p.1 j n p.2.1 p.2.2))
    (heKmono : ∀ s j x y, Monotone (fun n => eK s j n x y))
    (ε A₁ A₂ C : ℝ) (z : Fin d → ℝ) (r : ℝ) :
    LQGMetric.UMeasurableSet {s | IntrinsicSuccess2 (dA s) (eA s) (eK s) ε A₁ A₂ C z r} :=
  S14.allArm_success_universallyMeasurable
    (armD := fun s P => ArmOK (dA s) z r P) (armE := fun s P => ArmOK (eA s) z r P)
    (connect := fun s P R => ∃ j : ℕ, ∃ t u : unitInterval, eKlim (eK s) j (R t) (P u) <
      ENNReal.ofReal ε * armLen (eA s) R + ENNReal.ofReal A₁ * armLen (dA s) P)
    (seed := fun s P => ∃ j n : ℕ, ∃ q ∈ Metric.closedBall z (C * r), ∃ u : unitInterval,
      eKlim (eK s) j q (P u) + sepPen n q (P u) < ENNReal.ofReal A₂ * armLen (dA s) P)
    (measurableSet_armOK dA hdAt hdAm z r) (measurableSet_armOK eA heAt heAm z r)
    (measurableSet_connect dA eA eK hdAt hdAm heAt heAm heKt heKm heKmono ε A₁)
    (measurableSet_seed dA eK hdAt hdAm heKt heKm heKmono A₂ C z r)

theorem uMeasurableSet_intrinsicMeet {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    (dA eA : S → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (eK : S → ℕ → ℕ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (hdAt : ∀ s, LowerSemicontinuous (fun xy : (Fin d → ℝ) × (Fin d → ℝ) => dA s xy.1 xy.2))
    (hdAm : Measurable (fun p : S × ((Fin d → ℝ) × (Fin d → ℝ)) => dA p.1 p.2.1 p.2.2))
    (heAt : ∀ s, LowerSemicontinuous (fun xy : (Fin d → ℝ) × (Fin d → ℝ) => eA s xy.1 xy.2))
    (heAm : Measurable (fun p : S × ((Fin d → ℝ) × (Fin d → ℝ)) => eA p.1 p.2.1 p.2.2))
    (heKt : ∀ s j n, Continuous (fun xy : (Fin d → ℝ) × (Fin d → ℝ) => eK s j n xy.1 xy.2))
    (heKm : ∀ j n, Measurable (fun p : S × ((Fin d → ℝ) × (Fin d → ℝ)) =>
      eK p.1 j n p.2.1 p.2.2))
    (heKmono : ∀ s j x y, Monotone (fun n => eK s j n x y))
    (A₂ C : ℝ) (z : Fin d → ℝ) (r : ℝ) :
    LQGMetric.UMeasurableSet {s | IntrinsicMeet (dA s) (eA s) (eK s) A₂ C z r} :=
  S14.allArm_success_universallyMeasurable
    (armD := fun s P => ArmOK (dA s) z r P) (armE := fun s P => ArmOK (eA s) z r P)
    (connect := fun _ P R => ∃ t u : unitInterval, R t = P u)
    (seed := fun s P => ∃ j n : ℕ, ∃ q ∈ Metric.closedBall z (C * r), ∃ u : unitInterval,
      eKlim (eK s) j q (P u) + sepPen n q (P u) < ENNReal.ofReal A₂ * armLen (dA s) P)
    (measurableSet_armOK dA hdAt hdAm z r) (measurableSet_armOK eA heAt heAm z r)
    ((isClosed_armMeet (d := d)).measurableSet.preimage measurable_snd)
    (measurableSet_seed dA eK hdAt hdAm heKt heKm heKmono A₂ C z r)

/-! ### Invariance under a constant -/

theorem intrinsicSuccess2_const_mul_iff {dA eA : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞}
    {eK : ℕ → ℕ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞} {μ : ℝ≥0∞} (h0 : μ ≠ 0) (ht : μ ≠ ⊤)
    {ε A₁ A₂ C : ℝ} {z : Fin d → ℝ} {r : ℝ} :
    IntrinsicSuccess2 (fun x y => μ * dA x y) (fun x y => μ * eA x y)
      (fun j n x y => μ * eK j n x y) ε A₁ A₂ C z r ↔
        IntrinsicSuccess2 dA eA eK ε A₁ A₂ C z r := by
  have h1 : ∀ a b c : ℝ≥0∞, μ * a < ENNReal.ofReal ε * (μ * b) + ENNReal.ofReal A₁ * (μ * c) ↔
      a < ENNReal.ofReal ε * b + ENNReal.ofReal A₁ * c := by
    intro a b c
    rw [show ENNReal.ofReal ε * (μ * b) + ENNReal.ofReal A₁ * (μ * c) =
      μ * (ENNReal.ofReal ε * b + ENNReal.ofReal A₁ * c) by ring]
    exact ENNReal.mul_lt_mul_iff_right h0 ht
  have h2 : ∀ a c : ℝ≥0∞, ∀ (n : ℕ) (q x : Fin d → ℝ),
      μ * a + sepPen n q x < ENNReal.ofReal A₂ * (μ * c) ↔
        a + sepPen n q x < ENNReal.ofReal A₂ * c := by
    intro a c n q x
    have e1 : μ * a + sepPen n q x = μ * (a + sepPen n q x) := by
      rw [mul_add, sepPen_eq_const_mul h0 n q x]
    rw [e1, show ENNReal.ofReal A₂ * (μ * c) = μ * (ENNReal.ofReal A₂ * c) by ring]
    exact ENNReal.mul_lt_mul_iff_right h0 ht
  unfold IntrinsicSuccess2
  simp only [armOK_const_mul_iff h0 ht, armLen_const_mul, eKlim_const_mul, h1, h2]

theorem intrinsicMeet_const_mul_iff {dA eA : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞}
    {eK : ℕ → ℕ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞} {μ : ℝ≥0∞} (h0 : μ ≠ 0) (ht : μ ≠ ⊤)
    {A₂ C : ℝ} {z : Fin d → ℝ} {r : ℝ} :
    IntrinsicMeet (fun x y => μ * dA x y) (fun x y => μ * eA x y)
      (fun j n x y => μ * eK j n x y) A₂ C z r ↔ IntrinsicMeet dA eA eK A₂ C z r := by
  have h2 : ∀ a c : ℝ≥0∞, ∀ (n : ℕ) (q x : Fin d → ℝ),
      μ * a + sepPen n q x < ENNReal.ofReal A₂ * (μ * c) ↔
        a + sepPen n q x < ENNReal.ofReal A₂ * c := by
    intro a c n q x
    have e1 : μ * a + sepPen n q x = μ * (a + sepPen n q x) := by
      rw [mul_add, sepPen_eq_const_mul h0 n q x]
    rw [e1, show ENNReal.ofReal A₂ * (μ * c) = μ * (ENNReal.ofReal A₂ * c) by ring]
    exact ENNReal.mul_lt_mul_iff_right h0 ht
  unfold IntrinsicMeet
  simp only [armOK_const_mul_iff h0 ht, armLen_const_mul, eKlim_const_mul, h2]

/-! ### (I): the tests give literal mixed success -/

/-- The constant connector at a band point. -/
theorem actualConnector_self {E : ExtMetric (Fin d → ℝ)} {z : Fin d → ℝ} {r : ℝ} (hr : 0 < r)
    {x : Fin d → ℝ} (hx : x ∈ testBand z r) (c : ℝ≥0∞) : ActualConnector E z r x x c := by
  refine ⟨fun _ => x, 0, 0, ⟨le_rfl, continuousOn_const⟩, rfl, rfl, ?_, ?_⟩
  · intro t _
    exact testBand_subset_workingAnnulus z hr hx
  · rw [ExtMetric.len_self]
    exact bot_le

/-- The seed clause at any `A₂` certifies an `E`-nonsingular point on every actual `D`-arm, which
is a seed of cost `0`. -/
theorem seed_of_intrinsic (D E : ExtMetric (Fin d → ℝ)) (hvalD : Continuous D.val)
    {z : Fin d → ℝ} {r : ℝ} (hr : 0 < r)
    (W : ℕ → Set (Fin d → ℝ)) (dA : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (eK : ℕ → ℕ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (hdA : ∀ x ∈ testBand z r, ∀ y ∈ testBand z r,
      dA x y ≤ internalEDist (D.pt '' testBand z r) (D.pt x) (D.pt y))
    (heK : ∀ j x y, internalEDist (E.pt '' W j) (E.pt x) (E.pt y) ≤ eKlim eK j x y)
    {A₁ A₂ C : ℝ} (hC : 2 ≤ C)
    (h : ∀ P : ArmCodeSpace d, ArmOK dA z r P →
      ∃ j n : ℕ, ∃ q ∈ Metric.closedBall z (C * r), ∃ u : unitInterval,
        eKlim eK j q (P u) + sepPen n q (P u) < ENNReal.ofReal A₂ * armLen dA P)
    (AD : RectArm D z r) :
    ∃ q, E.Nonsingular q ∧ ‖q - z‖ ≤ C * r ∧
      ∃ u ∈ Icc (0 : ℝ) AD.duration,
        ActualConnector E z r q (AD.curve u) (ENNReal.ofReal A₁ * D.len AD.curve 0 AD.duration) := by
  obtain ⟨P, hP, hPlen, hPv⟩ := exists_armCode_of_rectArm' D hvalD hr dA hdA AD
  obtain ⟨j, n, q, -, u, hlt⟩ := h P hP
  obtain ⟨u', hu', hPu⟩ := hPv u
  have hpen : sepPen n q (P u) = 0 := by
    by_contra hne
    have htop : sepPen n q (P u) = ⊤ := by
      unfold sepPen at hne ⊢
      split_ifs at hne ⊢ with hc
      · rfl
      · exact absurd rfl hne
    rw [htop, add_top] at hlt
    exact not_top_lt hlt
  have hsep := (sepPen_eq_zero_iff n q (P u)).mp hpen
  have hne : q ≠ P u := by
    intro heq
    rw [heq, sub_self, norm_zero] at hsep
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  rw [hpen, add_zero] at hlt
  have hfin : ENNReal.ofReal A₂ * armLen dA P < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt hPlen AD.finite_length)
  have hlt' := ((heK j q (P u)).trans_lt hlt).trans hfin
  have hband : P u ∈ testBand z r := hP.2 u
  refine ⟨P u, ⟨q, hne, ?_⟩, ?_, u', hu', ?_⟩
  · change E (P u, q) < ∞
    rw [E.comm]
    exact lt_of_le_of_lt (edist_le_internalEDist _ (E.pt q) (E.pt (P u))) hlt'
  · have h2 := hband.2
    nlinarith
  · rw [← hPu]
    exact actualConnector_self hr hband _

/-- **(I) for the two-coefficient test.** -/
theorem mixedSuccess_of_intrinsic2 (D E : ExtMetric (Fin d → ℝ))
    (hvalD : Continuous D.val) (hvalE : Continuous E.val) {z : Fin d → ℝ} {r : ℝ} (hr : 0 < r)
    (W : ℕ → Set (Fin d → ℝ)) (hWV : ∀ j, W j ⊆ workingAnnulus z r)
    (dA eA : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (eK : ℕ → ℕ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (hdA : ∀ x ∈ testBand z r, ∀ y ∈ testBand z r,
      dA x y ≤ internalEDist (D.pt '' testBand z r) (D.pt x) (D.pt y))
    (heA : ∀ x ∈ testBand z r, ∀ y ∈ testBand z r,
      eA x y ≤ internalEDist (E.pt '' testBand z r) (E.pt x) (E.pt y))
    (heK : ∀ j x y, internalEDist (E.pt '' W j) (E.pt x) (E.pt y) ≤ eKlim eK j x y)
    {ε A₁ A₂ C : ℝ} (hC : 2 ≤ C) (h : IntrinsicSuccess2 dA eA eK ε A₁ A₂ C z r) :
    MixedSuccess D E ε A₁ C z r := by
  refine ⟨fun AD AE => ?_, fun AD => seed_of_intrinsic D E hvalD hr W dA eK hdA heK hC h.2 AD⟩
  obtain ⟨P, hP, hPlen, hPv⟩ := exists_armCode_of_rectArm' D hvalD hr dA hdA AD
  obtain ⟨R, hR, hRlen, hRv⟩ := exists_armCode_of_rectArm' E hvalE hr eA heA AE
  obtain ⟨j, t, u, hlt⟩ := h.1 P R hP hR
  obtain ⟨v', hv', hRt⟩ := hRv t
  obtain ⟨u', hu', hPu⟩ := hPv u
  refine ⟨u', hu', v', hv', ?_⟩
  have hlt' := (heK j (R t) (P u)).trans_lt hlt
  rw [hRt, hPu] at hlt'
  refine (actualConnector_of_internalEDist_lt E (hWV j) hlt').mono_cost ?_
  exact add_le_add (mul_le_mul' le_rfl hRlen) (mul_le_mul' le_rfl hPlen)

/-- **(I) for the meeting test**, at every pair of coefficients. -/
theorem mixedSuccess_of_intrinsicMeet (D E : ExtMetric (Fin d → ℝ))
    (hvalD : Continuous D.val) (hvalE : Continuous E.val) {z : Fin d → ℝ} {r : ℝ} (hr : 0 < r)
    (W : ℕ → Set (Fin d → ℝ))
    (dA eA : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (eK : ℕ → ℕ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (hdA : ∀ x ∈ testBand z r, ∀ y ∈ testBand z r,
      dA x y ≤ internalEDist (D.pt '' testBand z r) (D.pt x) (D.pt y))
    (heA : ∀ x ∈ testBand z r, ∀ y ∈ testBand z r,
      eA x y ≤ internalEDist (E.pt '' testBand z r) (E.pt x) (E.pt y))
    (heK : ∀ j x y, internalEDist (E.pt '' W j) (E.pt x) (E.pt y) ≤ eKlim eK j x y)
    {ε A A₂ C : ℝ} (hC : 2 ≤ C) (h : IntrinsicMeet dA eA eK A₂ C z r) :
    MixedSuccess D E ε A C z r := by
  refine ⟨fun AD AE => ?_, fun AD => seed_of_intrinsic D E hvalD hr W dA eK hdA heK hC h.2 AD⟩
  obtain ⟨P, hP, -, hPv⟩ := exists_armCode_of_rectArm' D hvalD hr dA hdA AD
  obtain ⟨R, hR, -, hRv⟩ := exists_armCode_of_rectArm' E hvalE hr eA heA AE
  obtain ⟨t, u, hmeet⟩ := h.1 P R hP hR
  obtain ⟨v', hv', hRt⟩ := hRv t
  obtain ⟨u', hu', hPu⟩ := hPv u
  refine ⟨u', hu', v', hv', ?_⟩
  rw [← hRt, ← hPu, hmeet]
  exact actualConnector_self hr (hP.2 u) _

/-! ### (S): literal mixed success gives the tests -/

/-- The seed clause at `A₂ = 1` from literal seeds of cost `0`. -/
theorem seed_of_mixedSuccess (D E : ExtMetric (Fin d → ℝ))
    (hvalE : Continuous E.val) (hEL : E.IsLength) {z : Fin d → ℝ} {r : ℝ} (hr : 0 < r)
    (K : ℕ → Set (Fin d → ℝ))
    (hKcov : ∀ S, IsCompact S → S ⊆ workingAnnulus z r → ∃ j, S ⊆ K j)
    (dA : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (eK : ℕ → ℕ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (hdA : ∀ x ∈ testBand z r, ∀ y ∈ testBand z r, D (x, y) ≤ dA x y)
    (heK : ∀ j, ∀ x ∈ K j, ∀ y ∈ K j,
      eKlim eK j x y ≤ internalEDist (E.pt '' K j) (E.pt x) (E.pt y))
    {A' C : ℝ} (hA' : A' ≤ 0) (hC : 3 ≤ C)
    (h : ∀ AD : RectArm D z r, ∃ q, E.Nonsingular q ∧ ‖q - z‖ ≤ C * r ∧
      ∃ u ∈ Icc (0 : ℝ) AD.duration,
        ActualConnector E z r q (AD.curve u) (ENNReal.ofReal A' * D.len AD.curve 0 AD.duration))
    (P : ArmCodeSpace d) (hP : ArmOK dA z r P) :
    ∃ j n : ℕ, ∃ q ∈ Metric.closedBall z (C * r), ∃ u : unitInterval,
      eKlim eK j q (P u) + sepPen n q (P u) < ENNReal.ofReal 1 * armLen dA P := by
  have hpathmem : ∀ (P : ArmCodeSpace d) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1),
      armPath P u = P ⟨u, hu⟩ := by
    intro P u hu
    simp only [armPath, IccExtend_of_mem _ _ hu]
  obtain ⟨AD, hADd, hADc, -, -, hPpos⟩ := exists_rectArm_of_armOK' D hr dA hdA P hP
  obtain ⟨q, hns, hqz, u, hu, hcon⟩ := h AD
  rw [hADd] at hu
  have hpu : AD.curve u = P ⟨u, hu⟩ := by rw [hADc, hpathmem P u hu]
  have hcpos : 0 < ENNReal.ofReal 1 * armLen dA P := by
    rw [ENNReal.ofReal_one, one_mul]
    exact pos_iff_ne_zero.mpr hPpos
  have hcost : ENNReal.ofReal A' * D.len AD.curve 0 AD.duration <
      ENNReal.ofReal 1 * armLen dA P := by
    rw [ENNReal.ofReal_of_nonpos hA', zero_mul]
    exact hcpos
  have hband : P ⟨u, hu⟩ ∈ testBand z r := hP.2 _
  by_cases hq : q = P ⟨u, hu⟩
  · subst hq
    obtain ⟨Q, t, ht0, hQc, hQ0, hQt, hmaps, hlenQ⟩ :=
      exists_near_seed E hvalE hEL hns (by positivity : 0 < r / 4) hcpos
    have hsub : MapsTo (E.val ∘ Q) (Icc 0 t) (workingAnnulus z r) :=
      hmaps.mono_right (ball_subset_workingAnnulus hr hband)
    obtain ⟨j, hj⟩ := hKcov _ (isCompact_Icc.image_of_continuousOn
      (hvalE.comp_continuousOn hQc)) (image_subset_iff.mpr hsub)
    have hQK : MapsTo Q (Icc 0 t) (E.pt '' K j) := fun s hs =>
      ⟨E.val (Q s), hj (mem_image_of_mem _ hs), rfl⟩
    have hint := internalEDist_le_curveLength_of_mapsTo ht0 hQc hQK
    set q' := E.val (Q t) with hq'
    have hq'K : q' ∈ K j := hj (mem_image_of_mem _ ⟨ht0, le_rfl⟩)
    have hqK : E.val (Q 0) ∈ K j := hj (mem_image_of_mem _ ⟨le_rfl, ht0⟩)
    have hQ0v : E.val (Q 0) = P ⟨u, hu⟩ := by rw [hQ0]; rfl
    rw [hQ0v] at hqK
    have hne : 0 < ‖q' - P ⟨u, hu⟩‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hQt)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hne
    refine ⟨j, n, q', ?_, ⟨u, hu⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have hq'ball : ‖q' - P ⟨u, hu⟩‖ < r / 4 := by
        have := hmaps ⟨ht0, le_rfl⟩
        rwa [Metric.mem_ball, dist_eq_norm] at this
      have h1 := norm_sub_le_norm_sub_add_norm_sub q' (P ⟨u, hu⟩) z
      have h2 := hband.2
      nlinarith
    · have hpen : sepPen n q' (P ⟨u, hu⟩) = 0 := (sepPen_eq_zero_iff n _ _).mpr hn.le
      rw [hpen, add_zero]
      refine lt_of_le_of_lt (heK j _ hq'K _ hqK) ?_
      rw [internalEDist_comm]
      have e0 : E.pt (P ⟨u, hu⟩) = Q 0 := hQ0.symm
      have et : E.pt q' = Q t := rfl
      rw [e0, et]
      exact lt_of_le_of_lt hint hlenQ
  · obtain ⟨σ, a, b, hσ, hσa, hσb, hV, hlen⟩ := hcon
    obtain ⟨j, hj⟩ := exists_index_of_curve E hvalE K hKcov hσ.2 hV
    have hint := internalEDist_le_len E hσ.1 hσ.2 hj
    have haK : σ a ∈ K j := hj ⟨le_rfl, hσ.1⟩
    have hbK : σ b ∈ K j := hj ⟨hσ.1, le_rfl⟩
    have hint' := (heK j _ haK _ hbK).trans hint
    rw [hσa, hσb, hpu] at hint'
    have hne : 0 < ‖q - P ⟨u, hu⟩‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hne
    refine ⟨j, n, q, ?_, ⟨u, hu⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]; exact hqz
    · have hpen : sepPen n q (P ⟨u, hu⟩) = 0 := (sepPen_eq_zero_iff n _ _).mpr hn.le
      rw [hpen, add_zero]
      exact lt_of_le_of_lt (hint'.trans hlen) hcost

/-- **(S) for the two-coefficient test**, reserve from `ε`, seed cost `0`. -/
theorem intrinsic2_of_mixedSuccess (D E : ExtMetric (Fin d → ℝ))
    (hvalE : Continuous E.val) (hEL : E.IsLength) {z : Fin d → ℝ} {r : ℝ} (hr : 0 < r)
    (K : ℕ → Set (Fin d → ℝ))
    (hKcov : ∀ S, IsCompact S → S ⊆ workingAnnulus z r → ∃ j, S ⊆ K j)
    (dA eA : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (eK : ℕ → ℕ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (hdA : ∀ x ∈ testBand z r, ∀ y ∈ testBand z r, D (x, y) ≤ dA x y)
    (heA : ∀ x ∈ testBand z r, ∀ y ∈ testBand z r, E (x, y) ≤ eA x y)
    (heK : ∀ j, ∀ x ∈ K j, ∀ y ∈ K j,
      eKlim eK j x y ≤ internalEDist (E.pt '' K j) (E.pt x) (E.pt y))
    {ε ε' A' C : ℝ} (hε0 : 0 < ε) (hε : ε' < ε) (hA' : A' ≤ 0) (hC : 3 ≤ C)
    (h : MixedSuccess D E ε' A' C z r) : IntrinsicSuccess2 dA eA eK ε 0 1 C z r := by
  have hpathmem : ∀ (P : ArmCodeSpace d) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1),
      armPath P u = P ⟨u, hu⟩ := by
    intro P u hu
    simp only [armPath, IccExtend_of_mem _ _ hu]
  refine ⟨fun P R hP hR => ?_,
    seed_of_mixedSuccess D E hvalE hEL hr K hKcov dA eK hdA heK hA' hC h.2⟩
  obtain ⟨AD, hADd, hADc, -, -, -⟩ := exists_rectArm_of_armOK' D hr dA hdA P hP
  obtain ⟨AE, hAEd, hAEc, hAElen, hRfin, hRpos⟩ := exists_rectArm_of_armOK' E hr eA heA R hR
  obtain ⟨u, hu, v, hv, hcon⟩ := h.1 AD AE
  rw [hADd] at hu
  rw [hAEd] at hv
  obtain ⟨σ, a, b, hσ, hσa, hσb, hV, hlen⟩ := hcon
  obtain ⟨j, hj⟩ := exists_index_of_curve E hvalE K hKcov hσ.2 hV
  have hint := internalEDist_le_len E hσ.1 hσ.2 hj
  have haK : σ a ∈ K j := hj ⟨le_rfl, hσ.1⟩
  have hbK : σ b ∈ K j := hj ⟨hσ.1, le_rfl⟩
  have hint' := (heK j _ haK _ hbK).trans hint
  rw [hσa, hσb, hAEc, hADc, hpathmem R v hv, hpathmem P u hu] at hint'
  refine ⟨j, ⟨v, hv⟩, ⟨u, hu⟩, lt_of_le_of_lt (hint'.trans hlen) ?_⟩
  rw [ENNReal.ofReal_of_nonpos hA', zero_mul, add_zero, ENNReal.ofReal_zero, zero_mul, add_zero]
  calc ENNReal.ofReal ε' * E.len AE.curve 0 AE.duration
      ≤ ENNReal.ofReal ε' * armLen eA R := mul_le_mul' le_rfl hAElen
    _ < ENNReal.ofReal ε * armLen eA R := by
        rw [mul_comm (ENNReal.ofReal ε'), mul_comm (ENNReal.ofReal ε)]
        exact ENNReal.mul_lt_mul_right hRpos hRfin
          (by
            rcases le_or_gt ε' 0 with h0 | h0
            · rw [ENNReal.ofReal_of_nonpos h0]; exact ENNReal.ofReal_pos.mpr hε0
            · exact (ENNReal.ofReal_lt_ofReal_iff hε0).mpr hε)

/-- **(S) for the meeting test**: literal mixed success with both coefficients `≤ 0`. -/
theorem intrinsicMeet_of_mixedSuccess (D E : ExtMetric (Fin d → ℝ))
    (hvalE : Continuous E.val) (hEL : E.IsLength) {z : Fin d → ℝ} {r : ℝ} (hr : 0 < r)
    (K : ℕ → Set (Fin d → ℝ))
    (hKcov : ∀ S, IsCompact S → S ⊆ workingAnnulus z r → ∃ j, S ⊆ K j)
    (dA eA : (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (eK : ℕ → ℕ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞)
    (hdA : ∀ x ∈ testBand z r, ∀ y ∈ testBand z r, D (x, y) ≤ dA x y)
    (heA : ∀ x ∈ testBand z r, ∀ y ∈ testBand z r, E (x, y) ≤ eA x y)
    (heK : ∀ j, ∀ x ∈ K j, ∀ y ∈ K j,
      eKlim eK j x y ≤ internalEDist (E.pt '' K j) (E.pt x) (E.pt y))
    {ε' A' C : ℝ} (hε' : ε' ≤ 0) (hA' : A' ≤ 0) (hC : 3 ≤ C)
    (h : MixedSuccess D E ε' A' C z r) : IntrinsicMeet dA eA eK 1 C z r := by
  have hpathmem : ∀ (P : ArmCodeSpace d) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1),
      armPath P u = P ⟨u, hu⟩ := by
    intro P u hu
    simp only [armPath, IccExtend_of_mem _ _ hu]
  refine ⟨fun P R hP hR => ?_,
    seed_of_mixedSuccess D E hvalE hEL hr K hKcov dA eK hdA heK hA' hC h.2⟩
  obtain ⟨AD, hADd, hADc, -, -, -⟩ := exists_rectArm_of_armOK' D hr dA hdA P hP
  obtain ⟨AE, hAEd, hAEc, -, -, -⟩ := exists_rectArm_of_armOK' E hr eA heA R hR
  obtain ⟨u, hu, v, hv, hcon⟩ := h.1 AD AE
  rw [hADd] at hu
  rw [hAEd] at hv
  have hzero := hcon.distance_le
  rw [ENNReal.ofReal_of_nonpos hε', ENNReal.ofReal_of_nonpos hA', zero_mul, zero_mul,
    add_zero, nonpos_iff_eq_zero, E.eq_zero_iff] at hzero
  rw [hAEc, hADc, hpathmem R v hv, hpathmem P u hu] at hzero
  exact ⟨⟨v, hv⟩, ⟨u, hu⟩, hzero⟩

end PositiveQMetric.Bridges

#print axioms PositiveQMetric.Bridges.uMeasurableSet_intrinsicSuccess2
#print axioms PositiveQMetric.Bridges.uMeasurableSet_intrinsicMeet
#print axioms PositiveQMetric.Bridges.intrinsicSuccess2_const_mul_iff
#print axioms PositiveQMetric.Bridges.intrinsicMeet_const_mul_iff
#print axioms PositiveQMetric.Bridges.mixedSuccess_of_intrinsic2
#print axioms PositiveQMetric.Bridges.mixedSuccess_of_intrinsicMeet
#print axioms PositiveQMetric.Bridges.intrinsic2_of_mixedSuccess
#print axioms PositiveQMetric.Bridges.intrinsicMeet_of_mixedSuccess
