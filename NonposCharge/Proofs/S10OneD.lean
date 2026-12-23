import NonposCharge.Proofs.S10OneC

/-!
# Proposition 10.6 (`prop:onesided`), fourth part: along a path

`exists_exact`: paths parametrized by length. `good_start`: the bound along a `D`-path from a point which has a finite `E`-distance to another point. `le_of_goodPair`: `E ≤ C₀ R̄ D` for one outcome.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.One
open NonposCharge.Proofs.Bind (intDist_anti intDist_comm intDist_triangle)

variable {d : ℕ}

/-- A path on `[0,l]` parametrized by length: speed at most `1`, and not constant on any interval. -/
structure IsExact (X : ExtMetric (Space d)) (P : ℝ → Space d) (l : ℝ) : Prop where
  unit : IsUnit X P l
  moves : ∀ s s' : ℝ, 0 ≤ s → s < s' → s' ≤ l → ∃ t ∈ Icc s s', P t ≠ P s

theorem exists_exact {X : ExtMetric (Space d)} {P : ℝ → Space d} {a b : ℝ} (hP : X.IsCurve P a b) (hL : X.len P a b ≠ ∞)
    {F : Set (Space d)} (hF : MapsTo P (Icc a b) F) : ∃ (Q : ℝ → Space d) (l : ℝ), 0 ≤ l ∧ ENNReal.ofReal l = X.len P a b ∧
      IsExact X Q l ∧ Q 0 = P a ∧ Q l = P b ∧ MapsTo Q (Icc 0 l) F := by
  obtain ⟨Q, σ, hQ, hσ, him, hPQ, hlen⟩ := exists_length_param X hP hL
  set l := (X.len P a b).toReal with hl
  have hl0 : 0 ≤ l := ENNReal.toReal_nonneg
  have ha : a ∈ Icc a b := left_mem_Icc.2 hP.1
  have hb : b ∈ Icc a b := right_mem_Icc.2 hP.1
  have hmem : ∀ t ∈ Icc a b, σ t ∈ Icc 0 l := fun t ht => him ▸ mem_image_of_mem σ ht
  have hσa : σ a = 0 := by
    obtain ⟨t, ht, ht0⟩ : (0 : ℝ) ∈ σ '' Icc a b := by rw [him]; exact left_mem_Icc.2 hl0
    exact le_antisymm (ht0 ▸ hσ ha ht ht.1) (hmem a ha).1
  have hσb : σ b = l := by
    obtain ⟨t, ht, ht0⟩ : l ∈ σ '' Icc a b := by rw [him]; exact right_mem_Icc.2 hl0
    exact le_antisymm (hmem b hb).2 (ht0 ▸ hσ ht hb ht.2)
  refine ⟨Q, l, hl0, ENNReal.ofReal_toReal hL, ⟨?_, fun s s' h0 h1 h2 => ?_⟩, ?_, ?_, fun t ht => ?_⟩
  · have key : ∀ s ∈ Icc 0 l, ∀ s' ∈ Icc 0 l, s ≤ s' → X (Q s, Q s') ≤ ENNReal.ofReal |s - s'| := fun s hs s' hs' h => by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h), ← hlen s s' hs.1 h hs'.2]
      exact X.le_len Q h
    intro s hs s' hs'
    rcases le_total s s' with h | h
    · exact key s hs s' hs' h
    · rw [X.comm, abs_sub_comm]; exact key s' hs' s hs h
  · by_contra! hcon
    have h3 : X.len Q s s' = 0 := by
      refine eVariationOn.constant_on ?_
      rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩
      simp only [Function.comp_apply, hcon t ht, hcon t' ht']
    rw [hlen s s' h0 h1.le h2, ENNReal.ofReal_eq_zero] at h3
    linarith
  · rw [hPQ ha, Function.comp_apply, hσa]
  · rw [hPQ hb, Function.comp_apply, hσb]
  · rw [← him] at ht
    obtain ⟨t', ht', rfl⟩ := ht
    have h1 := hF ht'
    rwa [hPQ ht'] at h1

/-- A geodesic in a compact set, parametrized by length. -/
theorem exists_exact_geodesic {X : ExtMetric (Space d)} (hX : IsLocallyRegular X) {F : Set (Space d)} (hF : IsCompact F) {x y : Space d}
    (h : intDist X F x y < ∞) : ∃ (Q : ℝ → Space d) (l : ℝ), 0 ≤ l ∧ ENNReal.ofReal l = intDist X F x y ∧
      IsExact X Q l ∧ Q 0 = x ∧ Q l = y ∧ MapsTo Q (Icc 0 l) F := by
  obtain ⟨P, a, b, hP, hPF, rfl, rfl, hlen⟩ := exists_geodesic_compact hX hF h
  obtain ⟨Q, l, h0, h1, h2, h3, h4, h5⟩ := exists_exact hP (hlen ▸ h.ne) hPF
  exact ⟨Q, l, h0, h1.trans hlen, h2, h3, h4, h5⟩

theorem intDist_le_unit {X : ExtMetric (Space d)} {Q : ℝ → Space d} {l : ℝ} (h : IsUnit X Q l) {F : Set (Space d)} (hF : MapsTo Q (Icc 0 l) F)
    {s t : ℝ} (h1 : 0 ≤ s) (h2 : s ≤ t) (h3 : t ≤ l) : intDist X F (Q s) (Q t) ≤ ENNReal.ofReal (t - s) :=
  (intDist_le_len (h.isCurve h1 h2 h3) (hF.mono_left (Icc_subset_Icc h1 h3))).trans (h.len_le h1 h3)

theorem intDist_le_of_tendsto {X : ExtMetric (Space d)} (hX : IsLocallyRegular X) {F : Set (Space d)} (hF : IsCompact F) {x y : ℕ → Space d}
    {x₀ y₀ : Space d} (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀)) {c : ℕ → ℝ≥0∞} {c₀ : ℝ≥0∞} (hc : Tendsto c atTop (𝓝 c₀))
    (h : ∀ n, intDist X F (x n) (y n) ≤ c n) : intDist X F x₀ y₀ ≤ c₀ :=
  (intDist_le_liminf hX (G := fun _ => F) (fun _ => hF) antitone_const (iInter_const F) hx hy).trans
    ((liminf_le_liminf (Eventually.of_forall h)).trans_eq hc.liminf_eq)

theorem ofReal_add_le {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u + v ≤ w) : ENNReal.ofReal u + ENNReal.ofReal v ≤ ENNReal.ofReal w := by
  rw [← ENNReal.ofReal_add hu hv]; exact ENNReal.ofReal_le_ofReal h

/-- The conclusion of `step_forward` for one pair `(D,E)`, with `k = C₀ R̄`. -/
def Steps (D E : ExtMetric (Space d)) (N k : ℝ) : Prop :=
  ∀ {Γ Q : ℝ → Space d} {a₀ e₀ : ℝ}, a₀ ≤ 1 → e₀ ≤ 1 → IsUnit D Γ a₀ → IsUnit E Q e₀ → Γ 0 = Q 0 → Γ 0 ∈ cbox 0 N →
    (∃ s ∈ Icc 0 a₀, Γ s ≠ Γ 0) → (∃ s ∈ Icc 0 e₀, Q s ≠ Q 0) →
    ∃ a ∈ Ioc 0 a₀, ∃ e ∈ Ioc 0 e₀, intDist E (cbox 0 (N + 1)) (Γ a) (Q e) ≤ ENNReal.ofReal (k * a + e)

/-- The claim in Step 2 of the text. -/
theorem good_start {D E : ExtMetric (Space d)} (hD : IsLocallyRegular D) (hE : IsLocallyRegular E) {N k : ℝ} (hk : 0 < k) (hstep : Steps D E N k)
    {Γ : ℝ → Space d} {l : ℝ} (hΓ : IsExact D Γ l) (hN : MapsTo Γ (Icc 0 l) (cbox 0 N)) {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Icc 0 l) {y₀ : Space d}
    (hy : y₀ ≠ Γ τ₀) (hy' : intDist E (cbox 0 (N + 1)) (Γ τ₀) y₀ < ∞) {η : ℝ} (hη : 0 < η) :
    intDist E (cbox 0 (N + 1)) (Γ τ₀) (Γ l) ≤ ENNReal.ofReal (k * (l - τ₀) + η) := by
  set F : Set (Space d) := cbox 0 (N + 1) with hF
  have hFc : IsCompact F := HigherDimLFPP.Osc.isCompact_box _ _
  have hNF : ∀ τ ∈ Icc 0 l, Γ τ ∈ F := fun τ hτ i => (hN hτ i).trans (by linarith)
  have hcont : ContinuousOn Γ (Icc 0 l) := isCurve_continuousOn hD (hΓ.unit.isCurve le_rfl (hτ₀.1.trans hτ₀.2) le_rfl)
  set S : Set ℝ := {τ | intDist E F (Γ τ₀) (Γ τ) ≤ ENNReal.ofReal (k * (τ - τ₀) + η)} with hS
  have hclosed : IsClosed (S ∩ Icc τ₀ l) := by
    refine IsSeqClosed.isClosed fun u τ hu hlim => ?_
    have hτ : τ ∈ Icc τ₀ l := isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall fun n => (hu n).2)
    refine ⟨intDist_le_of_tendsto hE hFc tendsto_const_nhds ?_ ?_ fun n => (hu n).1, hτ⟩
    · exact ((hcont τ ⟨hτ₀.1.trans hτ.1, hτ.2⟩).tendsto).comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n =>
        ⟨hτ₀.1.trans (hu n).2.1, (hu n).2.2⟩⟩)
    · exact ENNReal.tendsto_ofReal (((hlim.sub_const τ₀).const_mul k).add_const η)
  have hstart : τ₀ ∈ S := by
    change intDist E F (Γ τ₀) (Γ τ₀) ≤ _
    rw [Bind.intDist_self E (hNF τ₀ hτ₀)]; exact zero_le
  refine (hclosed.Icc_subset_of_forall_exists_gt hstart fun τ hτ y hyτ => ?_) (right_mem_Icc.2 hτ₀.2)
  obtain ⟨hτS, hτ1, hτ2⟩ := hτ
  have hτ0 : 0 ≤ τ := hτ₀.1.trans hτ1
  have hτS' : intDist E F (Γ τ₀) (Γ τ) ≤ ENNReal.ofReal (k * (τ - τ₀) + η) := hτS
  -- the piece of `Γ` after `τ`
  set a₀ : ℝ := min (min y l - τ) 1 with ha₀
  have ha0 : 0 < a₀ := lt_min (sub_pos.2 (lt_min hyτ hτ2)) one_pos
  have hay : τ + a₀ ≤ y := by linarith [min_le_left (min y l - τ) 1, min_le_left y l]
  have hal : τ + a₀ ≤ l := by linarith [min_le_left (min y l - τ) 1, min_le_right y l]
  have hΓ' : IsUnit D (fun s => Γ (τ + s)) a₀ := fun s hs s' hs' => by
    have h1 := hΓ.unit (τ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (τ + s') ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
    rwa [add_sub_add_left_eq_sub] at h1
  have hmove : ∃ s ∈ Icc 0 a₀, (fun s => Γ (τ + s)) s ≠ (fun s => Γ (τ + s)) 0 := by
    obtain ⟨t, ht, ht'⟩ := hΓ.moves τ (τ + a₀) hτ0 (by linarith) hal
    exact ⟨t - τ, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by simpa using ht'⟩
  -- the conclusion from a connection
  have fin : ∀ a ∈ Ioc 0 a₀, intDist E F (Γ τ₀) (Γ (τ + a)) ≤ ENNReal.ofReal (k * (τ + a - τ₀) + η) → (S ∩ Ioc τ y).Nonempty :=
    fun a ha h => ⟨τ + a, h, by linarith [ha.1], by linarith [ha.2]⟩
  have main : ∀ (Q : ℝ → Space d) (e₁ e₀ : ℝ), IsExact E Q e₁ → 0 < e₀ → e₀ ≤ 1 → e₀ ≤ e₁ → Q 0 = Γ τ →
      ∃ a ∈ Ioc 0 a₀, ∃ e ∈ Ioc 0 e₀, intDist E F (Γ (τ + a)) (Q e) ≤ ENNReal.ofReal (k * a + e) := fun Q e₁ e₀ hQ h1 h2 h3 h4 =>
    hstep (min_le_right _ _) h2 hΓ' (hQ.unit.mono h3) (by simpa using h4.symm) (by simpa using hN ⟨hτ0, hτ2.le⟩) hmove
      (hQ.moves 0 e₀ le_rfl h1 h3)
  by_cases hx : Γ τ = Γ τ₀
  · obtain ⟨Q, e₁, he₁, -, hQ, hQ0, hQ1, hQF⟩ := exists_exact_geodesic hE hFc hy'
    have he₁' : 0 < e₁ := lt_of_le_of_ne he₁ fun h => hy (by rw [← hQ1, ← h, hQ0])
    obtain ⟨a, ha, e, he, hle⟩ := main Q e₁ (min e₁ (min (η / 2) 1)) hQ (lt_min he₁' (lt_min (half_pos hη) one_pos))
      ((min_le_right _ _).trans (min_le_right _ _)) (min_le_left _ _) (hQ0.trans hx.symm)
    have he1 : e ≤ e₁ := he.2.trans (min_le_left _ _)
    have he2 : e ≤ η / 2 := he.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h5 := intDist_le_unit hQ.unit hQF le_rfl he.1.le he1
    rw [hQ0] at h5
    refine fin a ha ((intDist_triangle E F _ (Q e) _).trans ((add_le_add h5 ((intDist_comm E F _ _).trans_le hle)).trans ?_))
    refine ofReal_add_le (by linarith [he.1]) (add_nonneg (mul_nonneg hk.le ha.1.le) he.1.le) ?_
    nlinarith [mul_nonneg hk.le (sub_nonneg.2 hτ1)]
  · obtain ⟨Q, e₁, he₁, hlen, hQ, hQ0, hQ1, hQF⟩ := exists_exact_geodesic hE hFc (x := Γ τ) (y := Γ τ₀)
      ((intDist_comm E F _ _).trans_lt (hτS'.trans_lt ENNReal.ofReal_lt_top))
    have he₁' : 0 < e₁ := lt_of_le_of_ne he₁ fun h => hx (by rw [← hQ1, ← h, hQ0])
    have hb : 0 ≤ k * (τ - τ₀) + η := by nlinarith [mul_nonneg hk.le (sub_nonneg.2 hτ1)]
    have he₂ : e₁ ≤ k * (τ - τ₀) + η := by
      rw [intDist_comm] at hlen
      rwa [← ENNReal.ofReal_le_ofReal_iff hb, hlen]
    obtain ⟨a, ha, e, he, hle⟩ := main Q e₁ (min e₁ 1) hQ (lt_min he₁' one_pos) (min_le_right _ _) (min_le_left _ _) hQ0
    have he1 : e ≤ e₁ := he.2.trans (min_le_left _ _)
    have h5 := intDist_le_unit hQ.unit hQF he.1.le he1 le_rfl
    rw [hQ1, intDist_comm] at h5
    refine fin a ha ((intDist_triangle E F _ (Q e) _).trans ((add_le_add h5 ((intDist_comm E F _ _).trans_le hle)).trans ?_))
    refine ofReal_add_le (by linarith) (add_nonneg (mul_nonneg hk.le ha.1.le) he.1.le) ?_
    linarith [mul_add k (τ - τ₀) a, show k * (τ + a - τ₀) = k * (τ - τ₀) + k * a by ring]

/-- **Proposition 10.6** for one outcome. -/
theorem le_of_goodPair (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) (L : ℕ) {C₂ : ℝ} (hC₂ : 0 < C₂) : ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ {Rb : ℝ}, 0 < Rb → ∀ {κ κ' : ℕ → PosReal} {f : ℕ → Space d → ℝ} {D E : ExtMetric (Space d)}, GoodPair ξ q L C₂ Rb κ κ' f D E →
    ∀ x y : Space d, E (x, y) ≤ ENNReal.ofReal (C₀ * Rb) * D (x, y) := by
  obtain ⟨C₀, hC₀, hstep⟩ := step_forward hd hξ q L hC₂
  refine ⟨C₀, hC₀, fun {Rb} hRb {κ κ' f D E} hG x y => ?_⟩
  set k := C₀ * Rb with hkdef
  have hk : 0 < k := mul_pos hC₀ hRb
  have hk0 : ENNReal.ofReal k ≠ 0 := (ENNReal.ofReal_pos.2 hk).ne'
  -- one path
  have key : ∀ (P : ℝ → Space d) (a b : ℝ), D.IsCurve P a b → D.len P a b ≠ ∞ → E (P a, P b) ≤ ENNReal.ofReal k * D.len P a b := by
    intro P a b hP hL
    obtain ⟨Γ, l, hl, hlen, hΓ, h0, h1, -⟩ := exists_exact hP hL (mapsTo_univ P (Icc a b))
    rw [← h0, ← h1, ← hlen, ← ENNReal.ofReal_mul hk.le]
    rcases hl.eq_or_lt with rfl | hl
    · rw [E.self]; exact zero_le
    have hcont : ContinuousOn Γ (Icc 0 l) := isCurve_continuousOn hG.regD (hΓ.unit.isCurve le_rfl hl.le le_rfl)
    obtain ⟨N, hN⟩ := (isCompact_Icc.image_of_continuousOn hcont).isBounded.exists_norm_le
    have hN' : MapsTo Γ (Icc 0 l) (cbox 0 N) := fun t ht i => by
      have h2 := (PiLp.norm_apply_le (Γ t) i).trans (hN _ (mem_image_of_mem _ ht))
      simpa using h2
    have hsteps : Steps D E N k := fun ha he h1 h2 h3 h4 h5 h6 => hstep hRb hG ha he h1 h2 h3 h4 h5 h6
    -- good starting points
    have hgood : ∀ n : ℕ, ∃ τ ∈ Icc 0 l, τ ≤ 1 / ((n : ℝ) + 1) ∧
        intDist E (cbox 0 (N + 1)) (Γ τ) (Γ l) ≤ ENNReal.ofReal (k * l + 1 / ((n : ℝ) + 1)) := fun n => by
      have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      set a₀ := min l (1 / ((n : ℝ) + 1)) with ha₀
      obtain ⟨t, ht, t', ht', hne, hlt⟩ := exists_finite_pair hd hξ hG (hΓ.unit.mono (min_le_left l _ : a₀ ≤ l)) (hN' ⟨le_rfl, hl.le⟩)
        (hΓ.moves 0 a₀ le_rfl (lt_min hl hn) (min_le_left _ _))
      have htl : t ∈ Icc 0 l := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
      refine ⟨t, htl, ht.2.trans (min_le_right _ _), (good_start hG.regD hG.regE hk hsteps hΓ hN' htl hne.symm hlt hn).trans ?_⟩
      exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hk.le ht.1])
    choose τ hτ hτn hτle using hgood
    have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hτ0 : Tendsto τ atTop (𝓝 0) := squeeze_zero (fun n => (hτ n).1) hτn hlim
    refine (NonposCharge.le_intDist E (cbox 0 (N + 1)) _ _).trans (intDist_le_of_tendsto hG.regE (HigherDimLFPP.Osc.isCompact_box _ _) (x := fun n => Γ (τ n)) (y := fun _ => Γ l) ?_ tendsto_const_nhds
      (c := fun n => ENNReal.ofReal (k * l + 1 / ((n : ℝ) + 1))) ?_ hτle)
    · exact ((hcont 0 ⟨le_rfl, hl.le⟩).tendsto).comp (tendsto_nhdsWithin_iff.2 ⟨hτ0, Eventually.of_forall hτ⟩)
    · simpa using ENNReal.tendsto_ofReal (hlim.const_add (k * l))
  rw [← hG.regD.isLength x y, internalEDist, ENNReal.mul_iInf_of_ne hk0 ENNReal.ofReal_ne_top]
  refine le_iInf fun γ => ?_
  have hP : D.IsCurve (D.val ∘ γ.1.extend) 0 1 := ⟨zero_le_one, γ.1.continuous_extend.continuousOn⟩
  have e0 : (D.val ∘ γ.1.extend) 0 = x := by simp
  have e1 : (D.val ∘ γ.1.extend) 1 = y := by simp
  by_cases hL : D.len (D.val ∘ γ.1.extend) 0 1 = ∞
  · have : pathLength γ.1 = ∞ := hL
    rw [this, ENNReal.mul_top hk0]; exact le_top
  · have h := key _ 0 1 hP hL
    rw [e0, e1] at h
    exact h

end NonposCharge.Proofs.One
