import AlmostSureLFPP.LczArm
import AlmostSureLFPP.LocCore

/-!
# Step CUb, part 3: contact and measurability

* `contact_change`: if two fields differ by a constant up to `η` on the buffer, contact is kept with the constant `C e^{2ψη}`.
* `not_contact_open`: absence of contact is stable under small uniform changes on the buffer. (So no coding of curves is needed.)
* `meas_of_open`: a set `O` of continuous functions with this stability on a compact set `K` gives an event which is measurable for every σ-algebra for which the values at the points of `K` are measurable.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open AlmostSureLFPP.Skel
open scoped ENNReal

namespace AlmostSureLFPP.Cub
variable {d : ℕ} {ψ : ℝ}

theorem intSetDist_change (hψ : 0 < ψ) (φ f : C(Space d, ℝ)) {z : Space d} {r b : ℝ} (hb : ∀ x ∈ buf z r, f x ≤ b) (A A' : Set (Space d)) :
    intSetDist (pathMet ψ (φ + f)) (buf z r) A A' ≤ ENNReal.ofReal (Real.exp (ψ * b)) * intSetDist (pathMet ψ φ) (buf z r) A A' := by
  rw [Lcz.pathMet_W]
  exact intSetDist_weylMet_le_mul (pathMet_isLocallyRegular ψ φ) (continuous_expW ψ f) (expW_pos ψ f) (Real.exp_pos (ψ * b)) fun x hx => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hb x hx) hψ.le)

theorem arm_change (hψ : 0 < ψ) {φ φ' : C(Space d, ℝ)} {z : Space d} {r η c : ℝ} (hr : 0 < r) (h : ∀ x ∈ buf z r, |φ' x - φ x - c| ≤ η) {P : ℝ → Space d} {a b : ℝ} (hP : IsArm (pathMet ψ φ') z r P a b) :
    IsArm (pathMet ψ φ) z r P a b ∧ (pathMet ψ φ).len P a b ≤ ENNReal.ofReal (Real.exp (ψ * (η - c))) * (pathMet ψ φ').len P a b := by
  have h1 := Loc.len_le_add hψ.le φ (φ' - φ) (P := P) (a := a) (b := b) (c := η - c) (by rw [add_sub_cancel]; exact hP.curve) fun t ht => by
    have := (abs_le.1 (h _ (shl_subset_buf z hr (hP.mapsTo ht)))).1
    rw [ContinuousMap.sub_apply]; linarith
  rw [add_sub_cancel] at h1
  exact ⟨⟨⟨Loc.isCurve_congr hP.curve, (h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hP.finite.lt_top)).ne, hP.mapsTo⟩, hP.left, hP.right⟩, h1⟩

/-- a change of the field which is constant on the buffer up to `η` keeps contact -/
theorem contact_change (hψ : 0 < ψ) {φ φ' : C(Space d, ℝ)} {z : Space d} {r η c C : ℝ} (hr : 0 < r) (h : ∀ x ∈ buf z r, |φ' x - φ x - c| ≤ η) (hC : Contact (pathMet ψ φ) z r C) : Contact (pathMet ψ φ') z r (C * Real.exp (2 * ψ * η)) := by
  intro P₁ a₁ b₁ P₂ a₂ b₂ h₁ h₂
  obtain ⟨k1, l1⟩ := arm_change hψ hr h h₁
  obtain ⟨k2, l2⟩ := arm_change hψ hr h h₂
  have h3 := intSetDist_change hψ φ (φ' - φ) (z := z) (r := r) (b := c + η) (fun x hx => by have := (abs_le.1 (h x hx)).2; rw [ContinuousMap.sub_apply]; linarith) (tr P₁ a₁ b₁) (tr P₂ a₂ b₂)
  rw [add_sub_cancel] at h3
  refine h3.trans ((mul_le_mul' le_rfl ((hC _ _ _ _ _ _ k1 k2).trans (mul_le_mul' le_rfl (add_le_add l1 l2)))).trans_eq ?_)
  have e : C * Real.exp (2 * ψ * η) = Real.exp (ψ * (c + η)) * (C * Real.exp (ψ * (η - c))) := by
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  rw [e, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul' (Real.exp_pos _).le]
  ring

theorem not_contact_open (hψ : 0 < ψ) {f : C(Space d, ℝ)} {z : Space d} {r C : ℝ} (hr : 0 < r) (h : ¬ Contact (pathMet ψ f) z r C) :
    ∃ η : ℝ, 0 < η ∧ ∀ g : C(Space d, ℝ), (∀ x ∈ buf z r, |g x - f x| ≤ η) → ¬ Contact (pathMet ψ g) z r C := by
  unfold Contact at h
  push Not at h
  obtain ⟨P₁, a₁, b₁, P₂, a₂, b₂, h₁, h₂, hlt⟩ := h
  set L := (pathMet ψ f).len P₁ a₁ b₁ + (pathMet ψ f).len P₂ a₂ b₂
  have hL : L ≠ ∞ := ENNReal.add_ne_top.2 ⟨h₁.finite, h₂.finite⟩
  have hlim : Tendsto (fun η : ℝ => ENNReal.ofReal (C * Real.exp (2 * ψ * η)) * L) (𝓝 0) (𝓝 (ENNReal.ofReal C * L)) := by
    have h1 : Tendsto (fun η : ℝ => ENNReal.ofReal (C * Real.exp (2 * ψ * η))) (𝓝 0) (𝓝 (ENNReal.ofReal C)) := by
      have h2 : Continuous fun η : ℝ => ENNReal.ofReal (C * Real.exp (2 * ψ * η)) := ENNReal.continuous_ofReal.comp (by fun_prop)
      simpa using h2.tendsto 0
    exact ENNReal.Tendsto.mul_const h1 (Or.inr hL)
  obtain ⟨η, h3, h4⟩ := (((hlim.eventually (gt_mem_nhds hlt)).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine ⟨η, h4, fun g hg hc => ?_⟩
  have h5 := contact_change hψ (φ := g) (φ' := f) (c := 0) hr (fun x hx => by rw [sub_zero, abs_sub_comm]; exact hg x hx) hc
  exact absurd (h5 _ _ _ _ _ _ h₁ h₂) (not_le.2 h3)

/-! ### Measurability -/

theorem meas_near {Ω : Type*} {m : MeasurableSpace Ω} {K : Set (Space d)} (hK : IsCompact K) {f : Ω → C(Space d, ℝ)} (hf : ∀ x ∈ K, Measurable[m] fun ω => f ω x) (g : C(Space d, ℝ)) (η : ℝ) : MeasurableSet[m] {ω | ∀ x ∈ K, |f ω x - g x| < η} := by
  obtain ⟨D, hDK, hDc, hD⟩ := (TopologicalSpace.IsSeparable.of_separableSpace K).exists_countable_dense_subset
  have h : {ω | ∀ x ∈ K, |f ω x - g x| < η} = ⋃ n : ℕ, ⋂ x ∈ D, {ω | |f ω x - g x| ≤ η - 1 / ((n : ℝ) + 1)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    have hc : Continuous fun x => |f ω x - g x| := by fun_prop
    constructor
    · intro h
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨0, fun x hx => absurd (hDK hx) (notMem_empty x)⟩
      obtain ⟨x₀, hx₀, hm⟩ := hK.exists_isMaxOn hne hc.continuousOn
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (h x₀ hx₀))
      exact ⟨n, fun x hx => by have : |f ω x - g x| ≤ |f ω x₀ - g x₀| := hm (hDK hx); linarith⟩
    · rintro ⟨n, hn⟩ x hx
      have h1 : closure D ⊆ {x | |f ω x - g x| ≤ η - 1 / ((n : ℝ) + 1)} := closure_minimal hn (isClosed_le hc continuous_const)
      have h2 : |f ω x - g x| ≤ _ := h1 (hD hx)
      have h3 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [h]
  refine MeasurableSet.iUnion fun n => MeasurableSet.biInter hDc fun x hx => ?_
  have h1 : Measurable[m] fun ω => |f ω x - g x| := by
    have := (hf x (hDK hx)).sub_const (g x)
    exact continuous_abs.measurable.comp this
  exact h1 measurableSet_Iic

theorem meas_of_open {Ω : Type*} {m : MeasurableSpace Ω} {K : Set (Space d)} (hK : IsCompact K) {O : Set C(Space d, ℝ)} (hO : ∀ f ∈ O, ∃ η : ℝ, 0 < η ∧ ∀ g : C(Space d, ℝ), (∀ x ∈ K, |g x - f x| ≤ η) → g ∈ O)
    {f : Ω → C(Space d, ℝ)} (hf : ∀ x ∈ K, Measurable[m] fun ω => f ω x) : MeasurableSet[m] {ω | f ω ∈ O} := by
  choose! η hη hηO using hO
  have hop : ∀ g ∈ O, IsOpen {g' : C(Space d, ℝ) | ∀ x ∈ K, |g' x - g x| < η g} := fun g _ => by
    have h1 : IsOpen {g' : C(Space d, ℝ) | MapsTo g' K (Ioo (-η g) (η g))} := ContinuousMap.isOpen_setOfPred_mapsTo hK isOpen_Ioo
    have h2 := h1.preimage (continuous_id.sub (continuous_const (y := g)))
    refine (congrArg IsOpen (Set.ext fun g' => ?_)).mp h2
    change (∀ ⦃x : Space d⦄, x ∈ K → -η g < g' x - g x ∧ g' x - g x < η g) ↔ ∀ x ∈ K, |g' x - g x| < η g
    simp only [abs_lt]
  obtain ⟨T, hTO, hTc, hT⟩ := TopologicalSpace.isOpen_biUnion_countable O _ hop
  have h : {ω | f ω ∈ O} = ⋃ g ∈ T, {ω | ∀ x ∈ K, |f ω x - g x| < η g} := by
    ext ω
    have h1 : f ω ∈ O ↔ f ω ∈ ⋃ g ∈ O, {g' : C(Space d, ℝ) | ∀ x ∈ K, |g' x - g x| < η g} := by
      simp only [mem_iUnion, mem_ofPred_eq]
      refine ⟨fun h => ⟨_, h, fun x _ => by simpa using hη _ h⟩, fun ⟨g, hg, h⟩ => hηO g hg _ fun x hx => (h x hx).le⟩
    rw [mem_ofPred_eq, h1, ← hT]
    simp only [mem_iUnion, mem_ofPred_eq]
  rw [h]
  exact MeasurableSet.biUnion hTc fun g _ => meas_near hK hf g _

/-- a compact set which contains the buffer -/
def kbuf (z : Space d) (r : ℝ) : Set (Space d) := cbox z (9 / 4 * r) \ obox z (3 / 4 * r)

theorem isCompact_kbuf (z : Space d) (r : ℝ) : IsCompact (kbuf z r) := (isCompact_cbox _ _).diff (HigherDimLFPP.DGZ.isOpen_obox _ _)

theorem buf_sub_kbuf (z : Space d) (r : ℝ) : buf z r ⊆ kbuf z r := fun _ hx => ⟨fun i => (hx.1 i).le, fun h => hx.2 fun i => (h i).le⟩

/-- the contact event is measurable as soon as the increments of the field on the buffer are -/
theorem meas_contact (hψ : 0 < ψ) {Ω : Type*} {m : MeasurableSpace Ω} {φ : Ω → C(Space d, ℝ)} {z : Space d} {r : ℝ} (C : ℝ) (hr : 0 < r) (x₀ : Space d) (hφ : ∀ x ∈ kbuf z r, Measurable[m] fun ω => φ ω x - φ ω x₀) :
    MeasurableSet[m] {ω | Contact (pathMet ψ (φ ω)) z r C} := by
  have h1 := meas_of_open (m := m) (isCompact_kbuf z r) (O := {f | ¬ Contact (pathMet ψ f) z r C}) (fun f hf => by
    obtain ⟨η, h, h'⟩ := not_contact_open hψ hr hf
    exact ⟨η, h, fun g hg => h' g fun x hx => hg x (buf_sub_kbuf z r hx)⟩) (f := fun ω => φ ω - ContinuousMap.const _ (φ ω x₀)) hφ
  refine (congrArg (MeasurableSet[m]) (Set.ext fun ω => ?_)).mp h1.compl
  simp only [mem_compl_iff, mem_ofPred_eq, not_not]
  constructor
  · intro h; have := contact_change hψ (φ' := φ ω) (c := φ ω x₀) (η := 0) hr (fun x _ => by simp) h; simpa using this
  · intro h; have := contact_change hψ (φ' := φ ω - ContinuousMap.const _ (φ ω x₀)) (c := -φ ω x₀) (η := 0) hr (fun x _ => by simp) h; simpa using this

theorem meas_exceed {Ω : Type*} {m : MeasurableSpace Ω} {U : Ω → C(Space d, ℝ)} {z : Space d} {ρ : ℝ} (u : ℝ) (hU : ∀ x ∈ cbox z ρ, Measurable[m] fun ω => U ω x) : MeasurableSet[m] {ω | ∃ x ∈ cbox z ρ, u < |U ω x|} := by
  refine meas_of_open (m := m) (isCompact_cbox z ρ) (O := {f | ∃ x ∈ cbox z ρ, u < |f x|}) (fun f ⟨x, hx, h⟩ => ⟨(|f x| - u) / 2, by linarith, fun g hg => ⟨x, hx, ?_⟩⟩) hU
  have h1 := hg x hx
  have h2 := abs_sub_abs_le_abs_sub (f x) (g x)
  rw [abs_sub_comm] at h2
  linarith

end AlmostSureLFPP.Cub
