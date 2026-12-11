import PositiveQMetric.S18.Constrained
import PositiveQMetric.Assembly.Vocab
import PositiveQMetric.S11.LFPPScaling
import LQGMetric.Metric.InternalOps
import LQGMetric.Metric.WeylConcat
import HigherDimLQGMetric.Field.SphereBump
import HigherDimLQGMetric.Sphere.Conv
import HigherDimLQGMetric.Frozen.SphereAvgSpec

/-!
# TRANS-1, deterministic and field-level core of the translation law

Packet TRANS-1 proves the joint translation law of canonical pairs
(`S18BufferedTranslationInput`, SV-18.11, paper text lines 4173–4233 and
Proposition 13.31's proof) directly from the LFPP construction, without
interfaces I11, I12 or I15. This file holds the parts that involve no
probability on the rule:

* `tl_bufferedWitness_translate`: if `A(x+v, y+v) = l A'(x,y)` and
  `B(x+v, y+v) = l B'(x,y)` with `l > 0`, a buffered witness of `(A,B)` in the
  constraint `K + v` with unit `l s` gives one of `(A',B')` in `K` with unit `s`
  (time rescaled by `l⁻¹`). This is the general-constraint form of the argument
  of `i15_bufferedWitness_translate` (I15Translation, which this packet may not
  import).
* `tl_not_bufferedWitness_nonpos`: no buffered witness in a capped constraint of
  nonpositive radius.
* epigraph convergence under scalars converging in `(0,∞)` and homeomorphisms
  (`tl_epiConverges_smul_comp`), and the joint continuity of
  `(x, f) ↦ e^x f(·+v, ·+v)` on `ℝ ×` Lemma A.4's epigraph space
  (`tl_continuous_epiShift`);
* the pinned translation `T_v h = h(·+v) − h_1(v)` (`tlShift`), its law
  (`tl_map_shift`, F-0's `wholeSpace_scaling` at `r = 1`), the exact LFPP identity
  `a_ε⁻¹ D^ε_h(x+v, y+v) = e^{ξ h_1(v)} a_ε⁻¹ D^ε_{T_v h}(x,y)`
  (`tl_normalizedLFPP_shift`), and the unit identity
  `h_R(w) = (T_v h)_R(w − v) + h_1(v)` a.s. (`tl_ae_sphereAvg_shift`);
* spherical averages of coupled fields converge along a subsequence
  (`tl_sphereAvg_subseq`), the same argument as IF-12-c's
  `i12c_sphereAvg_subseq` (an I12 file, not importable here).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric.Interfaces

open Assembly

/-! ## Deterministic translation of buffered witnesses -/

section Deterministic

variable {d : ℕ}

/-- The reverse of an equivalence scaling `A` to `l A'` multiplies distances by `l⁻¹`. -/
theorem tl_edist_equiv_symm (A A' : ExtMetric (Space d)) (e : Space d ≃ Space d) {l : ℝ}
    (hl : 0 < l) (hA : ∀ x y, A (e x, e y) = ENNReal.ofReal l * A' (x, y)) (x y : A.Space) :
    edist (A'.pt (e.symm (A.val x))) (A'.pt (e.symm (A.val y))) =
      ENNReal.ofReal l⁻¹ * edist x y := by
  change A' (e.symm (A.val x), e.symm (A.val y)) = ENNReal.ofReal l⁻¹ * A (A.val x, A.val y)
  have h := hA (e.symm (A.val x)) (e.symm (A.val y))
  rw [e.apply_symm_apply, e.apply_symm_apply] at h
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hl.le), inv_mul_cancel₀ hl.ne',
    ENNReal.ofReal_one, one_mul]

theorem tl_len_equiv (A A' : ExtMetric (Space d)) (e : Space d ≃ Space d) {l : ℝ}
    (hl : 0 < l) (hA : ∀ x y, A (e x, e y) = ENNReal.ofReal l * A' (x, y))
    (f : ℝ → Space d) {s t : ℝ} (hst : s ≤ t) :
    A'.len (fun τ => e.symm (f (l * τ))) s t = ENNReal.ofReal l⁻¹ * A.len f (l * s) (l * t) := by
  unfold ExtMetric.len
  have h1 : (A'.pt ∘ fun τ => e.symm (f (l * τ))) =
      (fun x : A.Space => A'.pt (e.symm (A.val x))) ∘ ((A.pt ∘ f) ∘ fun τ => l * τ) := rfl
  rw [h1, curveLength_comp_of_edist_eq (tl_edist_equiv_symm A A' e hl hA),
    curveLength_comp_of_continuousOn_monotoneOn (A.pt ∘ f) (φ := fun τ => l * τ) hst
      (show Continuous fun τ : ℝ => l * τ from continuous_const.mul continuous_id).continuousOn
      (fun x _ y _ hxy => mul_le_mul_of_nonneg_left hxy hl.le)]

theorem tl_continuousOn_equiv (A A' : ExtMetric (Space d)) (e : Space d ≃ Space d) {l : ℝ}
    (hl : 0 < l) (hA : ∀ x y, A (e x, e y) = ENNReal.ofReal l * A' (x, y))
    (f : ℝ → Space d) {s t : ℝ} (hf : ContinuousOn (A.pt ∘ f) (Icc (l * s) (l * t))) :
    ContinuousOn (A'.pt ∘ fun τ => e.symm (f (l * τ))) (Icc s t) := by
  have hlip : LipschitzWith (Real.toNNReal l⁻¹)
      (fun x : A.Space => A'.pt (e.symm (A.val x))) := fun x y =>
    (tl_edist_equiv_symm A A' e hl hA x y).le
  have hmaps : MapsTo (fun τ : ℝ => l * τ) (Icc s t) (Icc (l * s) (l * t)) :=
    fun τ hτ => ⟨mul_le_mul_of_nonneg_left hτ.1 hl.le, mul_le_mul_of_nonneg_left hτ.2 hl.le⟩
  exact hlip.continuous.comp_continuousOn
    (hf.comp (show Continuous fun τ : ℝ => l * τ from
      continuous_const.mul continuous_id).continuousOn hmaps)

theorem tl_internal_equiv (A A' : ExtMetric (Space d)) (e : Space d ≃ Space d) {l : ℝ}
    (hl : 0 < l) (hA : ∀ x y, A (e x, e y) = ENNReal.ofReal l * A' (x, y))
    (K : Set (Space d)) (x y : Space d) :
    internalEDist (A.pt '' (e '' K)) (A.pt (e x)) (A.pt (e y)) =
      ENNReal.ofReal l * internalEDist (A'.pt '' K) (A'.pt x) (A'.pt y) := by
  let e' : A'.Space ≃ A.Space := e
  have he : ∀ a b, edist (e' a) (e' b) = ENNReal.ofReal l * edist a b := fun a b => hA a b
  have key := internalEDist_image_of_edist_eq e' (ENNReal.ofReal_pos.mpr hl).ne'
    ENNReal.ofReal_ne_top he (A'.pt '' K) (A'.pt x) (A'.pt y)
  have himage : e' '' (A'.pt '' K) = A.pt '' (e '' K) := by
    rw [image_image, image_image]
    rfl
  rw [himage] at key
  exact key

/-- **Transport of a buffered witness along an isometry.** If `e` is a Euclidean isometry,
`A(e x, e y) = l A'(x,y)` and `B(e x, e y) = l B'(x,y)` with `l > 0`, a buffered witness of
`(A,B)` in `e '' K` with unit `l s` gives a buffered witness of `(A',B')` in `K` with unit `s`
(time rescaled by `l⁻¹`). -/
theorem tl_bufferedWitness_equiv (A B A' B' : ExtMetric (Space d)) (e : Space d ≃ Space d)
    (hiso : ∀ a b, dist (e a) (e b) = dist a b)
    (K : Set (Space d)) {l : ℝ} (hl : 0 < l)
    (hAe : ∀ x y, A (e x, e y) = ENNReal.ofReal l * A' (x, y))
    (hBe : ∀ x y, B (e x, e y) = ENNReal.ofReal l * B' (x, y))
    {c s aBuf ABuf ρB ρE : ℝ}
    (hW : BufferedWitness A B (e '' K) c (l * s) aBuf ABuf ρB ρE) :
    BufferedWitness A' B' K c s aBuf ABuf ρB ρE := by
  obtain ⟨hρB, hρE, L, P, hpos, hlow, hup, ⟨hcurve, hgeo⟩, hunit, hcont, hwit, hclear,
    hend⟩ := hW
  have hdist : ∀ a b : Space d, dist (e.symm a) (e.symm b) = dist a b := fun a b => by
    rw [← hiso (e.symm a) (e.symm b), e.apply_symm_apply, e.apply_symm_apply]
  have hecont : Continuous (e.symm : Space d → Space d) :=
    (Isometry.of_dist_eq hdist).continuous
  set f : ℝ → Space d := fun t => (P t : Space d) with hf
  have hL : ∀ τ : ℝ, l * (τ / l) = τ := fun τ => by field_simp
  have hmem : ∀ τ : ℝ, e.symm (f (l * τ)) ∈ K := fun τ => by
    have h : f (l * τ) ∈ e '' K := (P (l * τ)).2
    rw [Equiv.image_eq_preimage_symm] at h
    exact h
  let P' : ℝ → K := fun τ => ⟨e.symm (f (l * τ)), hmem τ⟩
  have hP'val : (fun τ => (P' τ : Space d)) = fun τ => e.symm (f (l * τ)) := rfl
  have hinv : ENNReal.ofReal l⁻¹ * ENNReal.ofReal l = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hl.le), inv_mul_cancel₀ hl.ne', ENNReal.ofReal_one]
  have hint : ∀ (M : ExtMetric (Space d)) (M' : ExtMetric (Space d)),
      (∀ x y, M (e x, e y) = ENNReal.ofReal l * M' (x, y)) → ∀ τ₁ τ₂ : ℝ,
      M.internal (e '' K) (P (l * τ₁), P (l * τ₂)) =
        ENNReal.ofReal l * M'.internal K (P' τ₁, P' τ₂) := by
    intro M M' hM τ₁ τ₂
    unfold ExtMetric.internal
    have h := tl_internal_equiv M M' e hl hM K
      (e.symm (f (l * τ₁))) (e.symm (f (l * τ₂)))
    rw [e.apply_symm_apply, e.apply_symm_apply] at h
    exact h
  have hL0 : 0 ≤ L := le_trans (le_of_lt hpos) hlow
  have hLl : 0 ≤ L / l := div_nonneg hL0 hl.le
  refine ⟨hρB, hρE, L / l, P', ?_, ?_, ?_, ⟨⟨hLl, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have : aBuf * s = aBuf * (l * s) / l := by field_simp
    rw [this]
    exact div_pos hpos hl
  · rw [le_div_iff₀ hl]
    linarith [hlow]
  · rw [div_le_iff₀ hl]
    linarith [hup]
  · rw [hP'val]
    apply tl_continuousOn_equiv A A' e hl hAe f
    rw [mul_zero, hL]
    exact hcurve.2
  · rw [hP'val, tl_len_equiv A A' e hl hAe f hLl, mul_zero, hL, hgeo]
    have h := hint A A' hAe 0 (L / l)
    rw [mul_zero, hL] at h
    rw [h, ← mul_assoc, hinv, one_mul]
  · rw [hasUnitSpeedOn_Icc_iff'] at hunit ⊢
    intro x y hx hxy hy
    have hx' : 0 ≤ l * x := mul_nonneg hl.le hx
    have hy' : l * y ≤ L := by
      have := mul_le_mul_of_nonneg_left hy hl.le
      rwa [hL] at this
    have hlxy : l * x ≤ l * y := mul_le_mul_of_nonneg_left hxy hl.le
    have h := tl_len_equiv A A' e hl hAe f hxy
    unfold ExtMetric.len at h
    rw [hP'val, h, hunit (l * x) (l * y) hx' hlxy hy', ← ENNReal.ofReal_mul (inv_nonneg.2 hl.le)]
    congr 1
    field_simp
  · rw [hP'val]
    have hmaps : MapsTo (fun τ : ℝ => l * τ) (Icc 0 (L / l)) (Icc 0 L) := fun τ hτ => by
      constructor
      · exact mul_nonneg hl.le hτ.1
      · have := mul_le_mul_of_nonneg_left hτ.2 hl.le
        rwa [hL] at this
    exact hecont.comp_continuousOn
      (hcont.comp (show Continuous fun τ : ℝ => l * τ from
        continuous_const.mul continuous_id).continuousOn hmaps)
  · have h := hint B B' hBe 0 (L / l)
    rw [mul_zero, hL] at h
    change ENNReal.ofReal c * ENNReal.ofReal L < B.internal (e '' K) (P 0, P L) at hwit
    rw [h] at hwit
    have hl0 : ENNReal.ofReal l⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 hl)).ne'
    have hlt := ENNReal.mul_lt_mul_left hl0 ENNReal.ofReal_ne_top hwit
    have hLdiv : ENNReal.ofReal (L / l) = ENNReal.ofReal L * ENNReal.ofReal l⁻¹ := by
      rw [div_eq_mul_inv, ENNReal.ofReal_mul hL0]
    calc ENNReal.ofReal c * ENNReal.ofReal (L / l)
        = (ENNReal.ofReal c * ENNReal.ofReal L) * ENNReal.ofReal l⁻¹ := by rw [hLdiv]; ring
      _ < (ENNReal.ofReal l * B'.internal K (P' 0, P' (L / l))) * ENNReal.ofReal l⁻¹ := by
          exact hlt
      _ = B'.internal K (P' 0, P' (L / l)) := by
        rw [mul_comm, ← mul_assoc, hinv, one_mul]
  · intro τ hτ y hy
    have hlτ : l * τ ∈ Icc 0 L := by
      constructor
      · exact mul_nonneg hl.le hτ.1
      · have := mul_le_mul_of_nonneg_left hτ.2 hl.le
        rwa [hL] at this
    have hy' : e y ∉ e '' K := by
      rintro ⟨w, hw, hwe⟩
      rw [e.injective hwe] at hw
      exact hy hw
    have h := hclear (l * τ) hlτ (e y) hy'
    change ρB ≤ dist (e.symm (f (l * τ))) y
    rw [← hdist (f (l * τ)) (e y), e.symm_apply_apply] at h
    exact h
  · intro τ hτ
    have hlτ : l * τ ∈ Icc (L / 4) (3 * L / 4) := by
      constructor
      · have := mul_le_mul_of_nonneg_left hτ.1 hl.le
        have e1 : l * (L / l / 4) = L / 4 := by field_simp
        linarith
      · have := mul_le_mul_of_nonneg_left hτ.2 hl.le
        have e1 : l * (3 * (L / l) / 4) = 3 * L / 4 := by field_simp
        linarith
    obtain ⟨h1, h2⟩ := hend (l * τ) hlτ
    change ρE ≤ dist (e.symm (f (l * τ))) (e.symm (f (l * 0))) ∧
      ρE ≤ dist (e.symm (f (l * τ))) (e.symm (f (l * (L / l))))
    rw [hdist, hdist, mul_zero, hL]
    exact ⟨h1, h2⟩

/-- **Translation of a buffered witness, any constraint.** If `A(x+v, y+v) = l A'(x,y)` and
`B(x+v, y+v) = l B'(x,y)` with `l > 0`, a buffered witness of `(A,B)` in `K + v` with unit
`l s` gives a buffered witness of `(A',B')` in `K` with unit `s`. -/
theorem tl_bufferedWitness_translate (A B A' B' : ExtMetric (Space d)) (v : Space d)
    (K : Set (Space d)) {l : ℝ} (hl : 0 < l)
    (hA : ∀ x y, A (x + v, y + v) = ENNReal.ofReal l * A' (x, y))
    (hB : ∀ x y, B (x + v, y + v) = ENNReal.ofReal l * B' (x, y))
    {c s aBuf ABuf ρB ρE : ℝ}
    (hW : BufferedWitness A B ((Equiv.addRight v) '' K) c (l * s) aBuf ABuf ρB ρE) :
    BufferedWitness A' B' K c s aBuf ABuf ρB ρE :=
  tl_bufferedWitness_equiv A B A' B' (Equiv.addRight v)
    (fun a b => by simp only [Equiv.coe_addRight, dist_add_right]) K hl hA hB hW

/-- Translating a capped constraint moves its centre. -/
theorem tl_addRight_image_cappedConstraint (v w : Space d) (N : ℝ) :
    (Equiv.addRight v) '' cappedConstraint w N = cappedConstraint (w + v) N := by
  ext x
  rw [Equiv.image_eq_preimage_symm]
  have hx : (Equiv.addRight v).symm x - w = x - (w + v) := by
    rw [Equiv.addRight_symm, Equiv.coe_addRight]
    beta_reduce
    rw [← sub_eq_add_neg, sub_sub, add_comm v w]
  simp only [cappedConstraint, mem_preimage, Set.mem_ofPred_eq, hx]

/-- The capped constraint of nonpositive radius is at most its centre. -/
theorem tl_mem_cappedConstraint_nonpos {z a : Space d} {R : ℝ} (hR : R ≤ 0)
    (ha : a ∈ cappedConstraint z R) : a = z := by
  have h2 := ha.2
  have hn : 0 ≤ cubicalRadius (a - z) := norm_nonneg _
  have h0 : ‖(fun i : Fin d => (a - z) i)‖ = 0 :=
    le_antisymm (by change cubicalRadius (a - z) ≤ 0; linarith) hn
  have h' : (fun i : Fin d => (a - z) i) = 0 := norm_eq_zero.mp h0
  have hz : a - z = 0 := by
    ext i
    exact congrFun h' i
  exact sub_eq_zero.mp hz

/-- No buffered witness lives in a capped constraint of nonpositive radius: the middle of
the path would sit at distance `≥ ρ_end > 0` from its start, inside a single point. -/
theorem tl_not_bufferedWitness_nonpos {A B : ExtMetric (Space d)} {z : Space d} {R : ℝ}
    (hR : R ≤ 0) {c s aBuf ABuf ρB ρE : ℝ} :
    ¬ BufferedWitness A B (cappedConstraint z R) c s aBuf ABuf ρB ρE := by
  rintro ⟨-, hρE, L, P, hp0, hlow, -, -, -, -, -, -, hend⟩
  have hL : 0 < L := lt_of_lt_of_le hp0 hlow
  have hmid : L / 2 ∈ Icc (L / 4) (3 * L / 4) := ⟨by linarith, by linarith⟩
  have h1 := (hend _ hmid).1
  rw [tl_mem_cappedConstraint_nonpos hR (P (L / 2)).2, tl_mem_cappedConstraint_nonpos hR (P 0).2,
    dist_self] at h1
  linarith

end Deterministic

/-! ## Epigraph convergence under scalars and translations -/

section Epigraph

local instance tlEpiMeasurableSpace {α : Type*} [TopologicalSpace α] [LocallyCompactSpace α]
    [SecondCountableTopology α] : MeasurableSpace (Appendix.EpigraphFun α) := borel _

local instance tlEpiBorelSpace {α : Type*} [TopologicalSpace α] [LocallyCompactSpace α]
    [SecondCountableTopology α] : BorelSpace (Appendix.EpigraphFun α) := ⟨rfl⟩

/-- Epigraph convergence is preserved by multiplying with scalars converging in `(0,∞)` and by
composing with a homeomorphism of the base. -/
theorem tl_epiConverges_smul_comp {α : Type*} [TopologicalSpace α]
    {F : ℕ → α → ℝ≥0∞} {f : α → ℝ≥0∞} (hF : EpiConverges F f) (Φ : α ≃ₜ α)
    {s : ℕ → ℝ≥0∞} {s₀ : ℝ≥0∞} (hs : Tendsto s atTop (𝓝 s₀)) (hs0 : s₀ ≠ 0)
    (hstop : s₀ ≠ ⊤) :
    EpiConverges (fun n q => s n * F n (Φ q)) (fun q => s₀ * f (Φ q)) := by
  refine ⟨fun p q hp => ?_, fun q => ?_⟩
  · have hΦ : Tendsto (fun n => Φ (p n)) atTop (𝓝 (Φ q)) :=
      (Φ.continuous.tendsto q).comp hp
    have hL := hF.1 (fun n => Φ (p n)) (Φ q) hΦ
    set u : ℕ → ℝ≥0∞ := fun n => F n (Φ (p n))
    set L := liminf u atTop
    have hbound : ∀ s' < s₀, s' * L ≤ liminf (fun n => s n * u n) atTop := by
      intro s' hs'
      have hev : ∀ᶠ n in atTop, s' * u n ≤ s n * u n := by
        filter_upwards [hs.eventually (lt_mem_nhds hs')] with n hn
        exact mul_le_mul_left hn.le _
      calc s' * L = liminf (fun n => s' * u n) atTop :=
            (ENNReal.liminf_const_mul_of_ne_top (ne_top_of_lt hs')).symm
        _ ≤ _ := liminf_le_liminf hev
    have hne : (𝓝[<] s₀).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.mpr hs0⟩
    have hlim : Tendsto (fun s' => s' * L) (𝓝[<] s₀) (𝓝 (s₀ * L)) :=
      ENNReal.Tendsto.mul_const (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) (Or.inl hs0)
    have h1 : s₀ * L ≤ liminf (fun n => s n * u n) atTop :=
      le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun s' hs' => hbound s' hs')
    exact (mul_le_mul_right hL _).trans h1
  · obtain ⟨w, hw, hFw⟩ := hF.2 (Φ q)
    refine ⟨fun n => Φ.symm (w n), ?_, ?_⟩
    · have := (Φ.symm.continuous.tendsto (Φ q)).comp hw
      simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using this
    · simp only [Homeomorph.apply_symm_apply]
      exact ENNReal.Tendsto.mul hs (Or.inl hs0) hFw (Or.inr hstop)

/-- The translation `(x,y) ↦ (x+v, y+v)` of pairs. -/
def tlPairShift {d : ℕ} (v : Space d) : (Space d × Space d) ≃ₜ (Space d × Space d) :=
  (Homeomorph.addRight v).prodCongr (Homeomorph.addRight v)

theorem tlPairShift_apply {d : ℕ} (v : Space d) (q : Space d × Space d) :
    tlPairShift v q = (q.1 + v, q.2 + v) := rfl

/-- `e^x f(·+v, ·+v)` on Lemma A.4's epigraph space. -/
def tlEpiShift {d : ℕ} (v : Space d) (x : ℝ) (f : Appendix.EpigraphFun (Space d × Space d)) :
    Appendix.EpigraphFun (Space d × Space d) :=
  ⟨fun q => ENNReal.ofReal (Real.exp x) * f (tlPairShift v q),
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp_lowerSemicontinuous
      (f.2.comp (tlPairShift v).continuous) fun _ _ h => mul_le_mul_right h _⟩

theorem tlEpiShift_apply {d : ℕ} (v : Space d) (x : ℝ)
    (f : Appendix.EpigraphFun (Space d × Space d)) (q : Space d × Space d) :
    tlEpiShift v x f q = ENNReal.ofReal (Real.exp x) * f (q.1 + v, q.2 + v) := rfl

/-- `(x, f) ↦ e^x f(·+v, ·+v)` is jointly continuous. -/
theorem tl_continuous_epiShift {d : ℕ} (v : Space d) :
    Continuous (fun xf : ℝ × Appendix.EpigraphFun (Space d × Space d) =>
      tlEpiShift v xf.1 xf.2) := by
  rw [continuous_iff_seqContinuous]
  intro u w hu
  have h1 : Tendsto (fun n => (u n).1) atTop (𝓝 w.1) := (continuous_fst.tendsto w).comp hu
  have h2 : Tendsto (fun n => (u n).2) atTop (𝓝 w.2) := (continuous_snd.tendsto w).comp hu
  rw [Appendix.EpigraphFun.tendsto_iff_epiConverges] at h2 ⊢
  have hs : Tendsto (fun n => ENNReal.ofReal (Real.exp (u n).1)) atTop
      (𝓝 (ENNReal.ofReal (Real.exp w.1))) :=
    ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp h1)
  exact tl_epiConverges_smul_comp (F := fun n => ((u n).2 : Space d × Space d → ℝ≥0∞)) h2
    (tlPairShift v) hs (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top

theorem tl_measurable_epiShift {d : ℕ} (v : Space d) {Ω : Type*} [MeasurableSpace Ω]
    {x : Ω → ℝ} {f : Ω → Appendix.EpigraphFun (Space d × Space d)} (hx : Measurable x)
    (hf : Measurable f) : Measurable (fun ω => tlEpiShift v (x ω) (f ω)) :=
  (tl_continuous_epiShift v).measurable.comp (hx.prodMk hf)

end Epigraph

/-! ## The pinned translation of the field -/

section Field

/-- The pinned translation `T_v h = h(·+v) − h_1(v)`. -/
def tlShift {d : ℕ} (v : Space d) (h : Distribution d) : Distribution d :=
  HigherDimLQGMetric.addConst (HigherDimLQGMetric.affineComp 1 v h)
    (-HigherDimLQGMetric.sphereAvg h 1 v)

theorem tl_measurable_shift {d : ℕ} (v : Space d) : Measurable (tlShift (d := d) v) :=
  HigherDimLQGMetric.Measurable.addConst
    (HigherDimLQGMetric.Measurable.affineComp measurable_id 1 v)
    ((HigherDimLQGMetric.measurable_sphereAvg_left 1 v).neg)

/-- `T_v` preserves the pinned law (Lemma 2.1 at `r = 1`, F-0's `wholeSpace_scaling`). -/
theorem tl_map_shift (p : Parameters) (v : Space p.d) :
    (HigherDimLQGMetric.normLGFLaw p.d).map (tlShift v) = HigherDimLQGMetric.normLGFLaw p.d :=
  wholeSpace_scaling ⟨p.d, p.dimension⟩ ⟨1, one_pos⟩ v

/-- The exact LFPP translation identity (2.7) at `r = 1`, normalizer unchanged:
`a_ε⁻¹ D^ε_h(x+v, y+v) = e^{ξ h_1(v)} a_ε⁻¹ D^ε_{T_v h}(x,y)`. -/
theorem tl_normalizedLFPP_shift' (p : Parameters) (ε : Scale) (v : Space p.d)
    (h : Distribution p.d) (q : Space p.d × Space p.d) :
    normalizedLFPP p ε h (tlPairShift v q) =
      ENNReal.ofReal (Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h 1 v)) *
        normalizedLFPP p ε (tlShift v h) q := by
  have h1 := S11.lfppDistance_affine p.ξ.1 p.ρ ε ⟨1, one_pos⟩ h v
    (HigherDimLQGMetric.sphereAvg h 1 v) q.1 q.2
  have hdiv : S11.divScale ε ⟨1, one_pos⟩ = ε := Subtype.ext (div_one _)
  simp only [one_smul, one_mul, hdiv] at h1
  rw [tlPairShift_apply]
  unfold normalizedLFPP
  rw [h1]
  unfold tlShift
  ring

/-- The same identity, solved for the translated field. -/
theorem tl_normalizedLFPP_shift (p : Parameters) (ε : Scale) (v : Space p.d)
    (h : Distribution p.d) (q : Space p.d × Space p.d) :
    normalizedLFPP p ε (tlShift v h) q =
      ENNReal.ofReal (Real.exp (-(p.ξ.1 * HigherDimLQGMetric.sphereAvg h 1 v))) *
        normalizedLFPP p ε h (tlPairShift v q) := by
  rw [tl_normalizedLFPP_shift', ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]

/-- The unit identity: for `R > 0`, almost surely `h_R(w) = (T_v h)_R(w − v) + h_1(v)`. -/
theorem tl_ae_sphereAvg_shift (p : Parameters) (v w : Space p.d) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
      HigherDimLQGMetric.sphereAvg h R w =
        HigherDimLQGMetric.sphereAvg (tlShift v h) R (w - v) +
          HigherDimLQGMetric.sphereAvg h 1 v := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨-, hnorm, -⟩ := HigherDimLQGMetric.normLGFLaw_spec_holds p.d hd2
  filter_upwards [hnorm.1.ae_exists_tendsto_sphereAvgSeq hd2 hR w] with h hg
  obtain ⟨a, ha⟩ := hg
  have hseq : HigherDimLQGMetric.sphereAvgSeq (HigherDimLQGMetric.affineComp 1 v h) R (w - v) =
      HigherDimLQGMetric.sphereAvgSeq h R w := by
    funext n
    rw [HigherDimLQGMetric.sphereAvgSeq_affineComp_one, sub_add_cancel]
  have ha' : Tendsto (HigherDimLQGMetric.sphereAvgSeq
      (HigherDimLQGMetric.affineComp 1 v h) R (w - v)) atTop (𝓝 a) := by
    rw [hseq]
    exact ha
  rw [tlShift, HigherDimLQGMetric.sphereAvg_addConst_of_tendsto (by omega) ha',
    HigherDimLQGMetric.sphereAvg_affineComp_one, sub_add_cancel]
  ring

/-- **Spherical averages pass to coupled limits along a subsequence.** If fields with the pinned
law converge almost surely on every test function to a field with the pinned law, then for fixed
`r > 0, z` a subsequence of their spherical averages `h_r(z)` converges almost surely. Mollified
sphere averages are test pairings (`sphereAvgSeq_eq_apply_sphBump`); under the pinned law they
converge to `h_r(z)` (`sphereAvg_spec`), uniformly in the index because every field has the same
law; this gives convergence in probability, then a.s. along a subsequence. -/
theorem tl_sphereAvg_subseq {d : ℕ} (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : ℕ → Ω → Distribution d)
    (G : Ω → Distribution d)
    (hF : ∀ n, Measurable (F n) ∧ P.map (F n) = HigherDimLQGMetric.normLGFLaw d)
    (hG : Measurable G ∧ P.map G = HigherDimLQGMetric.normLGFLaw d)
    (hconv : ∀ᵐ ω ∂P, ∀ ψ : Test d, Tendsto (fun n => F n ω ψ) atTop (𝓝 (G ω ψ)))
    (r : ℝ) (hr : 0 < r) (z : Space d) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P,
      Tendsto (fun n => HigherDimLQGMetric.sphereAvg (F (φ n) ω) r z) atTop
        (𝓝 (HigherDimLQGMetric.sphereAvg (G ω) r z)) := by
  have hspec := HigherDimLQGMetric.normLGFLaw_spec_holds d hd
  have : IsProbabilityMeasure (HigherDimLQGMetric.normLGFLaw d) := hspec.1
  set μ := HigherDimLQGMetric.normLGFLaw d
  set Y : Distribution d → ℝ := fun h => HigherDimLQGMetric.sphereAvg h r z
  set Ym : ℕ → Distribution d → ℝ := fun m h => HigherDimLQGMetric.sphereAvgSeq h r z m
  have hYm : ∀ m, Measurable (Ym m) := fun m =>
    HigherDimLQGMetric.measurable_sphereAvgSeq_left r z m
  have hY : Measurable Y := HigherDimLQGMetric.measurable_sphereAvg_left r z
  have hae : ∀ᵐ h ∂μ, Tendsto (fun m => Ym m h) atTop (𝓝 (Y h)) :=
    HigherDimLQGMetric.sphereAvg_spec d hd μ id hspec.2.1.1.isLGFPlusCont r hr z
  have hmeasμ : TendstoInMeasure μ Ym atTop Y :=
    tendstoInMeasure_of_tendsto_ae (fun m => (hYm m).aestronglyMeasurable) hae
  have hpair : ∀ m h, Ym m h = h (HigherDimLQGMetric.sphBump m z r) := fun m h =>
    HigherDimLQGMetric.sphereAvgSeq_eq_apply_sphBump h r z m
  have hlawF : ∀ n (S : Set (Distribution d)), MeasurableSet S → P (F n ⁻¹' S) = μ S := by
    intro n S hS
    rw [← (hF n).2, Measure.map_apply (hF n).1 hS]
  have hlawG : ∀ (S : Set (Distribution d)), MeasurableSet S → P (G ⁻¹' S) = μ S := by
    intro S hS
    rw [← hG.2, Measure.map_apply hG.1 hS]
  have hTIM : TendstoInMeasure P (fun n ω => Y (F n ω)) atTop (fun ω => Y (G ω)) := by
    intro δ hδ
    rw [ENNReal.tendsto_nhds_zero]
    intro η hη
    have h3 : (0 : ℝ≥0∞) < δ / 3 := ENNReal.div_pos hδ.ne' (by norm_num)
    have hη3 : (0 : ℝ≥0∞) < η / 3 := ENNReal.div_pos hη.ne' (by norm_num)
    obtain ⟨m, hm⟩ := ((hmeasμ (δ / 3) h3).eventually (gt_mem_nhds hη3)).exists
    have hpm : TendstoInMeasure P (fun n ω => Ym m (F n ω)) atTop (fun ω => Ym m (G ω)) := by
      refine tendstoInMeasure_of_tendsto_ae
        (fun n => ((hYm m).comp (hF n).1).aestronglyMeasurable) ?_
      filter_upwards [hconv] with ω hω
      simp only [hpair]
      exact hω _
    have hS : MeasurableSet {h : Distribution d | δ / 3 ≤ edist (Ym m h) (Y h)} :=
      measurableSet_le measurable_const ((hYm m).edist hY)
    filter_upwards [(hpm (δ / 3) h3).eventually (ge_mem_nhds hη3)] with n hn
    have hincl : {ω | δ ≤ edist (Y (F n ω)) (Y (G ω))} ⊆
        (F n ⁻¹' {h | δ / 3 ≤ edist (Ym m h) (Y h)} ∪
          {ω | δ / 3 ≤ edist (Ym m (F n ω)) (Ym m (G ω))}) ∪
          G ⁻¹' {h | δ / 3 ≤ edist (Ym m h) (Y h)} := by
      intro ω hω
      by_contra hcon
      simp only [mem_union, mem_preimage, Set.mem_ofPred_eq, not_or, not_le] at hcon
      obtain ⟨⟨h1, h2⟩, h3'⟩ := hcon
      have htri : edist (Y (F n ω)) (Y (G ω)) ≤
          edist (Ym m (F n ω)) (Y (F n ω)) + edist (Ym m (F n ω)) (Ym m (G ω)) +
            edist (Ym m (G ω)) (Y (G ω)) := by
        calc edist (Y (F n ω)) (Y (G ω))
            ≤ edist (Y (F n ω)) (Ym m (F n ω)) + edist (Ym m (F n ω)) (Y (G ω)) :=
              edist_triangle _ _ _
          _ ≤ edist (Y (F n ω)) (Ym m (F n ω)) +
              (edist (Ym m (F n ω)) (Ym m (G ω)) + edist (Ym m (G ω)) (Y (G ω))) := by
              gcongr; exact edist_triangle _ _ _
          _ = _ := by rw [edist_comm (Y (F n ω)), add_assoc]
      have hlt : edist (Y (F n ω)) (Y (G ω)) < δ := by
        calc edist (Y (F n ω)) (Y (G ω)) ≤ _ := htri
          _ < δ / 3 + δ / 3 + δ / 3 := by
              gcongr
          _ = δ := ENNReal.add_thirds δ
      exact absurd hω (not_le.mpr hlt)
    calc P {ω | δ ≤ edist (Y (F n ω)) (Y (G ω))}
        ≤ P (F n ⁻¹' {h | δ / 3 ≤ edist (Ym m h) (Y h)}) +
            P {ω | δ / 3 ≤ edist (Ym m (F n ω)) (Ym m (G ω))} +
            P (G ⁻¹' {h | δ / 3 ≤ edist (Ym m h) (Y h)}) :=
          (measure_mono hincl).trans ((measure_union_le _ _).trans
            (add_le_add (measure_union_le _ _) le_rfl))
      _ ≤ η / 3 + η / 3 + η / 3 := by
          rw [hlawF n _ hS, hlawG _ hS]
          exact add_le_add (add_le_add hm.le hn) hm.le
      _ = η := ENNReal.add_thirds η
  exact hTIM.exists_seq_tendsto_ae

end Field

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.tl_bufferedWitness_translate
#print axioms PositiveQMetric.Interfaces.tl_not_bufferedWitness_nonpos
#print axioms PositiveQMetric.Interfaces.tl_continuous_epiShift
#print axioms PositiveQMetric.Interfaces.tl_normalizedLFPP_shift
#print axioms PositiveQMetric.Interfaces.tl_ae_sphereAvg_shift
#print axioms PositiveQMetric.Interfaces.tl_sphereAvg_subseq
