import AlmostSureLFPP.BdiArm
import AlmostSureLFPP.BdiContact

/-!
# B3b, part 5: the good event of the metric, and contact of arms of a path metric with arms of the metric

* `tight_solid`: distances of the solid boxes in the buffer.
* `Good D N δ Λ`: the half package of `D`, and for every `y ∈ N` an arm of length `≤ Λ + 1` in the tube of `y`; `tight_good`.
* `toD_of_good`: on this event every arm of the path metric of a bounded field is reached from every arm of `D` (deterministic).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open HigherDimLQGMetric (IsNormalizedLGF)
open NonposCharge.Proofs (supD)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Bdi
open AlmostSureLFPP.Skel
variable {d : ℕ}

/-! ### Solid boxes -/

/-- a compact shell and its open interior shell between `K0` and the buffer -/
theorem exists_shell (hd : 0 < d) : ∃ α β : ℝ, 3 / 4 < α ∧ α < β ∧ β < 9 / 4 ∧ K0 d ⊆ StrongConfluence.Nrm.shl 0 1 α β := by
  have hne : (K0 d).Nonempty := ⟨(1 : ℝ) • one1 d, Or.inl (mem_shl_iff.2 (by rw [supD_one1 hd]; norm_num))⟩
  have hc : ContinuousOn (supD (0 : Space d)) (K0 d) := (StrongConfluence.Tkt.cont_supD 0).continuousOn
  obtain ⟨x, hx, h1⟩ := isCompact_K0.exists_isMinOn hne hc
  obtain ⟨y, hy, h2⟩ := isCompact_K0.exists_isMaxOn hne hc
  have h3 := (mem_buf_iff.1 (K0_sub hx)).1
  have h4 := (mem_buf_iff.1 (K0_sub hy)).2
  have h5 : supD 0 x ≤ supD 0 y := h1 hy
  refine ⟨(3 / 4 + supD 0 x) / 2, (9 / 4 + supD 0 y) / 2, by linarith, by linarith, by linarith, fun z hz => (StrongConfluence.Nrm.mem_shl one_pos (by linarith) (by linarith)).2 ?_⟩
  have h6 : supD 0 x ≤ supD 0 z := h1 hz
  have h7 : supD 0 z ≤ supD 0 y := h2 hz
  rw [one_mul, one_mul]; constructor <;> linarith

theorem solid_dist {w w' : Space d} (hw : w ∈ solidCtr d) (hw' : w' ∈ solidCtr d) (hne : w ≠ w') : 1 / 16 ≤ dist w w' := by
  obtain ⟨⟨k, hk⟩, -⟩ := hw
  obtain ⟨⟨k', hk'⟩, -⟩ := hw'
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ k' i := by
    by_contra! h
    exact hne (by ext i; rw [hk, hk', h])
  have h1 := mem_cbox_dist w w' i
  rw [hk, hk', ← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < 16 by norm_num)] at h1
  have h2 : (1 : ℝ) ≤ |(k i : ℝ) - k' i| := by
    have : 1 ≤ |k i - k' i| := Int.one_le_abs (sub_ne_zero.2 hi)
    exact_mod_cast this
  exact le_trans (by gcongr) h1

section
variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)}

theorem tight_solid (hd : 2 ≤ d) (hD : IsLQGMetric ψ q D) {h : Ω → Distribution d} (hh : IsNormalizedLGF h P) :
    Tight P fun Λ => {ω | ∀ w ∈ solidCtr d, ∀ w' ∈ solidCtr d, intSetDist (D (h ω)).toExtMetric (buf 0 1) (cbox w (1 / 16)) (cbox w' (1 / 16)) ≤ ENNReal.ofReal Λ} := by
  obtain ⟨α, β, hα, hαβ, hβ, hK⟩ := exists_shell (d := d) (by omega)
  let U : TopologicalSpace.Opens (Space d) := ⟨StrongConfluence.Nrm.shl 0 1 α β, StrongConfluence.Nrm.isOpen_shl _ _ _ _⟩
  have hU : IsConnected (U : Set (Space d)) := StrongConfluence.Nrm.isConnected_shl hd 0 one_pos (by linarith) hαβ
  set F : Set (Space d) := StrongConfluence.Nrm.cshl 0 1 α β
  have hF : IsCompact F := StrongConfluence.Nrm.isCompact_cshl _ _ _ _
  have hUF : (U : Set (Space d)) ⊆ F := fun x hx => by
    have := (StrongConfluence.Nrm.mem_shl one_pos (by linarith) (by linarith)).1 hx
    exact (StrongConfluence.Nrm.mem_cshl one_pos (by linarith) (by linarith)).2 ⟨this.1.le, this.2.le⟩
  have hFb : F ⊆ buf 0 1 := fun x hx => by
    have := (StrongConfluence.Nrm.mem_cshl one_pos (by linarith) (by linarith)).1 hx
    rw [one_mul, one_mul] at this
    exact mem_buf_iff.2 ⟨by linarith, by linarith⟩
  have hbox : ∀ w ∈ solidCtr d, cbox w (1 / 16) ⊆ U := fun w hw x hx => hK (Or.inr (mem_biUnion hw hx))
  have hw0 : ∀ w : Space d, w ∈ cbox w (1 / 16) := fun w i => by simp
  refine Tight.mono_ae (E := fun Λ => {ω | ∀ w ∈ solidCtr d, ω ∈ {ω | ∀ w' ∈ solidCtr d, ω ∈ {ω | intSetDist (D (h ω)).toExtMetric F (cbox w (1 / 16)) (cbox w' (1 / 16)) ≤ ENNReal.ofReal Λ}}}) ?_
    ⟨0, fun Λ _ => ae_of_all _ fun ω hω w hw w' hw' => (Jon.intSetDist_anti _ hFb _ _).trans (hω w hw w' hw')⟩
  refine Tight.ball (finite_solidCtr d) fun w hw => Tight.ball (finite_solidCtr d) fun w' hw' => ?_
  refine tight_le (measurable_setD P hD hh hF (isCompact_cbox w _).isClosed (isCompact_cbox w' _).isClosed ((hbox w hw).trans hUF) ((hbox w' hw').trans hUF)).aemeasurable ?_
  rcases eq_or_ne w w' with rfl | hne
  · refine ae_of_all _ fun ω => ((intSetDist_le_of (hw0 w) (hw0 w)).trans_lt ?_).ne
    rw [StrongConfluence.Tkt.intDist_self (hUF (hbox w hw (hw0 w)))]; exact ENNReal.zero_lt_top
  · have hsub : ∀ w : Space d, Metric.closedBall w (1 / 64) ⊆ cbox w (1 / 16) := fun w x hx i => (mem_cbox_dist x w i).trans ((Metric.mem_closedBall.1 hx).trans (by norm_num))
    have hdis : Disjoint (Metric.closedBall w (1 / 64)) (Metric.closedBall w' (1 / 64)) := Metric.closedBall_disjoint_closedBall (lt_of_lt_of_le (by norm_num) (solid_dist hw hw' hne))
    filter_upwards [Nzr.ae_exists_balls P h hD hh hU (by norm_num) (by norm_num) ((hsub w).trans (hbox w hw)) ((hsub w').trans (hbox w' hw')) hdis] with ω ⟨u, hu, v, hv, huv⟩
    exact ((intSetDist_le_of (hsub w hu) (hsub w' hv)).trans_lt ((intDist_anti' hUF u v).trans_lt huv)).ne

/-! ### The good event -/

/-- the half package, and an arm in every tube -/
structure Good (F : ExtMetric (Space d)) (N : Set (Space d)) (δ Λ : ℝ) : Prop where
  euc : EucCont F
  half : Half F Λ
  arms : ∀ y ∈ N, ∃ (Γ : ℝ → Space d) (s t : ℝ), IsArm F 0 1 Γ s t ∧ F.len Γ s t ≤ ENNReal.ofReal (Λ + 1) ∧ ∀ u ∈ Icc s t, Γ u ∈ tube y δ

/-- **The good event is tight.** -/
theorem tight_good (hd : 2 ≤ d) (hD : IsLQGMetric ψ q D) (hq : d = 2 ∨ IsCh d ψ q) {h : Ω → Distribution d} (hh : IsNormalizedLGF h P) {N : Set (Space d)} (hN : N.Finite) (hN' : ∀ y ∈ N, supD 0 y = 3 / 2) {δ : ℝ} (hδ : 0 < δ) :
    Tight P fun Λ => {ω | Good (D (h ω)).toExtMetric N δ Λ} := by
  have hd0 : 0 < d := by omega
  have h1 := ((((tight_cross_lower P hD hh).inter (tight_cross_upper P hd0 hD hh)).inter (tight_solid P hd hD hh)).inter (tight_contact P hd hD hq h hh)).inter (Tight.ball hN fun y hy => tight_tube P hd0 hD hh (hN' y hy) hδ)
  refine h1.mono_ae ⟨0, fun Λ hΛ => ?_⟩
  filter_upwards [Nzr.ae_continuous_val P h hD hh] with ω hc hω
  obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩ := hω
  exact ⟨eucCont_of hc, ⟨g1, g2, g3, g4⟩, fun y hy => exists_arm hΛ (g5 y hy)⟩

end

/-! ### From arms of the metric to arms of the path metric -/

/-- a finite net of the level `3/2` -/
theorem exists_net {δ : ℝ} (hδ : 0 < δ) : ∃ N : Set (Space d), N.Finite ∧ (∀ y ∈ N, supD 0 y = 3 / 2) ∧ ∀ x : Space d, supD 0 x = 3 / 2 → ∃ y ∈ N, x ∈ cbox y δ := by
  obtain ⟨t, h1, h2, h3⟩ := (NonposCharge.isCompact_lsph (0 : Space d) (3 / 2)).finite_cover_balls hδ
  refine ⟨t, h2, fun y hy => (mem_lsph_iff (by norm_num)).1 (h1 hy), fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (h3 ((mem_lsph_iff (by norm_num)).2 hx))
  exact ⟨y, hy, fun i => (mem_cbox_dist x y i).trans (Metric.mem_ball.1 hxy).le⟩

/-- an arm with continuous trace meets the level `3/2` -/
theorem exists_mid {P : ℝ → Space d} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn P (Icc a b)) (h1 : P a ∈ lsph (0 : Space d) 1) (h2 : P b ∈ lsph (0 : Space d) (2 * 1)) : ∃ u ∈ Icc a b, supD 0 (P u) = 3 / 2 := by
  have h3 := (StrongConfluence.Tkt.cont_supD (0 : Space d)).comp_continuousOn hc
  rw [mul_one] at h2
  exact intermediate_value_Icc hab h3 ⟨by rw [Function.comp, (mem_lsph_iff one_pos).1 h1]; norm_num, by rw [Function.comp, (mem_lsph_iff two_pos).1 h2]; norm_num⟩

/-- **Contact of arms of the path metric with arms of `F`** on the good event. -/
theorem toD_of_good (hd : 0 < d) {F : ExtMetric (Space d)} {N : Set (Space d)} {δ Λ₀ ρ ψ B : ℝ} (hδ : 0 ≤ δ) (hρ : 3 * δ ≤ ρ) (hN : ∀ y ∈ N, supD 0 y = 3 / 2) (hN' : ∀ x : Space d, supD 0 x = 3 / 2 → ∃ y ∈ N, x ∈ cbox y δ)
    (h0 : 0 ≤ Λ₀) (hF : Good F N δ Λ₀) {φ : C(Space d, ℝ)} (hφ : ∀ x ∈ cbox (0 : Space d) 3, |ψ * φ x| ≤ B) {Λ : ℝ} (h1 : Λ₀ ≤ Λ) (h2 : (Λ₀ + 1) * (Λ₀ + 1) / Real.exp (-B) ≤ Λ) :
    MixedContact (pathMet ψ φ) F 1 0 1 Λ ρ := by
  intro P a b A a' b' hP hA
  obtain ⟨hab, hPc⟩ := (NonposCharge.Proofs.pathMet_isCurve_iff ψ φ P a b).1 hP.curve
  obtain ⟨u, hu, hul⟩ := exists_mid hab hPc hP.left hP.right
  obtain ⟨y, hy, huy⟩ := hN' _ hul
  obtain ⟨Γ, s, t, hΓ, hΓl, hΓt⟩ := hF.arms y hy
  obtain ⟨v, hv, hvl⟩ := exists_mid hΓ.curve.1 (hF.euc Γ s t hΓ.curve hΓ.finite) hΓ.left hΓ.right
  have hvy := tube_near hd hδ (hN y hy) (hΓt v hv) hvl
  have hg : Γ v ∈ nb ρ (tr P a b) := ⟨P u, mem_image_of_mem P hu, fun i => by
    have e1 := hvy i
    have e2 := huy i
    calc |Γ v i - P u i| = |(Γ v i - y i) - (P u i - y i)| := by congr 1; ring
      _ ≤ _ := (abs_sub _ _).trans (by linarith)⟩
  have hc := hF.half.contact A a' b' Γ s t hA hΓ
  have hΓb : MapsTo Γ (Icc s t) (buf 0 1) := fun x hx => shl_sub_buf (hΓ.mapsTo hx)
  have key : intSetDist F (buf 0 1) (tr A a' b') (nb ρ (tr P a b)) ≤ intSetDist F (buf 0 1) (tr A a' b') (tr Γ s t) + F.len Γ s t := by
    refine tsub_le_iff_right.1 (le_iInf₂ fun p hp => le_iInf₂ fun g hg' => tsub_le_iff_right.2 ?_)
    obtain ⟨w, hw, rfl⟩ := hg'
    exact (intSetDist_le_of hp hg).trans ((StrongConfluence.Tkt.intDist_triangle p (Γ w) (Γ v)).trans (add_le_add le_rfl (NonposCharge.Proofs.Bind.intDist_le_len_sub hΓ.curve hΓb hw hv)))
  refine (key.trans (add_le_add hc le_rfl)).trans ?_
  have h3 : ENNReal.ofReal ((Λ₀ + 1) * (Λ₀ + 1)) ≤ ENNReal.ofReal Λ * (pathMet ψ φ).len P a b := le_mul_of_len (Real.exp_pos _) (by positivity) h2 (arm_lower hd hφ hP)
  rw [ENNReal.ofReal_one, one_mul, mul_add, mul_add, add_assoc]
  refine add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal h1) le_rfl) (le_trans ?_ h3)
  calc ENNReal.ofReal Λ₀ * F.len Γ s t + F.len Γ s t = ENNReal.ofReal (Λ₀ + 1) * F.len Γ s t := by rw [ENNReal.ofReal_add h0 zero_le_one, ENNReal.ofReal_one, add_mul, one_mul]
    _ ≤ ENNReal.ofReal (Λ₀ + 1) * ENNReal.ofReal (Λ₀ + 1) := mul_le_mul' le_rfl hΓl
    _ = _ := (ENNReal.ofReal_mul (by linarith)).symm

end AlmostSureLFPP.Bdi
