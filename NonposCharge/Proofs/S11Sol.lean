import NonposCharge.Proofs.S11SolB

/-!
# Lemma 11.8 (`lem:solid`), contact in a solid slab: assembly

`contact_solid_slab` is the statement of the text.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

private theorem tpos (x : ℝ) : (0 : ℝ) < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) _

/-- The sum of the integrals over the levels. -/
theorem level_integrals {I : Set ℝ} {A : ℕ → Set ℝ} (hA : ∀ i, MeasurableSet (A i)) (hAI : ∀ i, A i ⊆ I) {g : ℕ → ℝ → ℝ≥0∞}
    (hg : ∀ i, Measurable (g i)) {l j L : ℕ} (hlj : l < j) {K lam c : ℝ} (hK : 0 ≤ K) (hlam : 0 < lam) (hc : 0 ≤ c)
    (b1 : ∫⁻ τ in I, g l τ ≤ ENNReal.ofReal (K * (2 : ℝ) ^ (-(9 / 10 : ℝ) * l)) * ENNReal.ofReal (lam⁻¹ * c))
    (b2 : ∫⁻ τ in I, g j τ ≤ ENNReal.ofReal (K * (2 : ℝ) ^ (-(9 / 10 : ℝ) * j)) * ENNReal.ofReal (lam⁻¹ * c))
    (b3 : ∀ i ∈ Finset.Ico l j, ∫⁻ τ in A i, g i τ ≤ ENNReal.ofReal (K * (2 : ℝ) ^ (-(9 / 10 : ℝ) * i)) * ENNReal.ofReal c) :
    ∫⁻ τ in I, (L * (g j τ + ∑ i ∈ Finset.Ico l j, (A i).indicator (g i) τ) + ENNReal.ofReal lam * (L * g l τ)) ≤
      ENNReal.ofReal (4 * L * K * ((2 : ℝ) ^ (-(9 / 10 : ℝ) * l) + lam⁻¹ * (2 : ℝ) ^ (-(9 / 10 : ℝ) * j)) * c) := by
  have hS : Measurable fun τ => ∑ i ∈ Finset.Ico l j, (A i).indicator (g i) τ :=
    Finset.measurable_fun_sum _ fun i _ => (hg i).indicator (hA i)
  have b4 : ∫⁻ τ in I, ∑ i ∈ Finset.Ico l j, (A i).indicator (g i) τ ≤
      ENNReal.ofReal (3 * K * (2 : ℝ) ^ (-(9 / 10 : ℝ) * l) * c) := by
    rw [lintegral_finsetSum _ fun i _ => (hg i).indicator (hA i)]
    calc _ ≤ ∑ i ∈ Finset.Ico l j, ENNReal.ofReal (K * (2 : ℝ) ^ (-(9 / 10 : ℝ) * i) * c) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [setLIntegral_indicator (hA i), inter_eq_left.2 (hAI i), ENNReal.ofReal_mul (mul_nonneg hK (tpos _).le)]
          exact b3 i hi
      _ = ENNReal.ofReal (K * (∑ i ∈ Finset.Ico l j, (2 : ℝ) ^ (-(9 / 10 : ℝ) * i)) * c) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (mul_nonneg hK (tpos _).le) hc, Finset.mul_sum,
            Finset.sum_mul]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hc)
          calc _ ≤ K * (3 * (2 : ℝ) ^ (-(9 / 10 : ℝ) * l)) := mul_le_mul_of_nonneg_left (sum_geo_le l j hlj.le) hK
            _ = _ := by ring
  have hl := tpos (-(9 / 10 : ℝ) * l)
  have hj := tpos (-(9 / 10 : ℝ) * j)
  have hli := inv_pos.2 hlam
  rw [← ENNReal.ofReal_mul (by positivity)] at b1 b2
  have hS' : Measurable fun τ => g j τ + ∑ i ∈ Finset.Ico l j, (A i).indicator (g i) τ := (hg j).add hS
  rw [lintegral_add_left (hS'.const_mul _), lintegral_const_mul _ hS', lintegral_add_left (hg j),
    lintegral_const_mul _ ((hg l).const_mul _), lintegral_const_mul _ (hg l)]
  calc _ ≤ ENNReal.ofReal L * (ENNReal.ofReal (K * (2 : ℝ) ^ (-(9 / 10 : ℝ) * j) * (lam⁻¹ * c)) +
        ENNReal.ofReal (3 * K * (2 : ℝ) ^ (-(9 / 10 : ℝ) * l) * c)) + ENNReal.ofReal lam *
        (ENNReal.ofReal L * ENNReal.ofReal (K * (2 : ℝ) ^ (-(9 / 10 : ℝ) * l) * (lam⁻¹ * c))) := by
        rw [ENNReal.ofReal_natCast]; gcongr
    _ = ENNReal.ofReal (L * (K * (2 : ℝ) ^ (-(9 / 10 : ℝ) * j) * (lam⁻¹ * c) + 3 * K * (2 : ℝ) ^ (-(9 / 10 : ℝ) * l) * c) +
        lam * (L * (K * (2 : ℝ) ^ (-(9 / 10 : ℝ) * l) * (lam⁻¹ * c)))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e : lam * (L * (K * (2 : ℝ) ^ (-(9 / 10 : ℝ) * l) * (lam⁻¹ * c))) = L * K * (2 : ℝ) ^ (-(9 / 10 : ℝ) * l) * c := by
          field_simp
        have h0 : 0 ≤ L * K * (lam⁻¹ * (2 : ℝ) ^ (-(9 / 10 : ℝ) * j)) * c := by positivity
        rw [e]; linarith

/-- The case in which `u = ε (x_{i₀} - v_{i₀})`, `ε = ±1`, goes from `-h/2` to `h/2`. -/
theorem contact_oriented {ξ : ℝ} (hξ : 0 < ξ) {q C₀ : ℝ} (hC₀ : 0 < C₀) {L : ℕ} {η : ℕ → Space d → ℝ} {D E : ExtMetric (Space d)}
    (hη : ∀ l, Continuous (η l)) (hD : IsLocallyRegular D) (hE : IsLocallyRegular E) (hc : Certified ξ q L ⊤ η D E)
    {l j : ℕ} (hl : L ≤ l) (hlj : l < j)
    (hC : ∀ (φ : Space d → ℝ) (P : ℝ → Space d) (a b α β : ℝ) (x : ℝ → Space d) (h : IsLevelPath D φ P a b α β x l), ∀ i : ℕ, l ≤ i →
      ∀ I₀ : Set ℝ, MeasurableSet I₀ → I₀ ⊆ Icc α β → ∀ V : Set (Space d), MeasurableSet V →
        (∀ τ ∈ I₀, cbox (x τ) ((2 : ℝ) ^ (2 - (i : ℝ))) ⊆ V) → ∫⁻ τ in I₀, gFun ξ q η ⊤ i (x τ) ≤
          ENNReal.ofReal (C₀ * L * (2 : ℝ) ^ (-(9 / 10 : ℝ) * i)) * lenIn D P h.curve h.finite V)
    {v : Space d} {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) (1 / 8)) (hv : cbox v (4 * h) ⊆ ringR) {i₀ : Fin d}
    (hlh : (2 : ℝ) ^ (-(l : ℝ) / 2) ≤ h / 32) {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {f : Space d → ℝ} (hf : IsBump f)
    (hlf : ∀ x, lam ≤ Real.exp (-ξ * f x)) (hfl : ∀ x ∈ cbox v h, Real.exp (-ξ * f x) = lam)
    {P : ℝ → Space d} {s s' : ℝ} (hP : D.IsCurve P s s') (hP₀ : ∀ t ∈ Icc s s', |P t i₀ - v i₀| ≤ h / 2)
    (hPl : ∀ t ∈ Icc s s', P t ∈ slabB v h i₀ l) (hPf : ∀ t ∈ Icc s s', P t ∈ farV v h i₀ j → f (P t) = 0)
    (hlen : (discMet ξ f D).len P s s' = ENNReal.ofReal (s' - s)) {ε : ℝ} (hε : |ε| = 1)
    (hs : ε * (P s i₀ - v i₀) = -(h / 2)) (hs' : ε * (P s' i₀ - v i₀) = h / 2) {y : Space d} (hy : y ∈ cbox v (h / 2)) :
    ∃ σ ∈ Icc s s', intDist (discMet ξ f E) (cbox v (2 * h)) (P σ) y ≤
      ENNReal.ofReal lam * (ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l)) + 2 * L * gFun ξ q η ⊤ l y) +
        ENNReal.ofReal (8 * C₀ * L ^ 2 / h * ((2 : ℝ) ^ (-(9 / 10 : ℝ) * l) + lam⁻¹ * (2 : ℝ) ^ (-(9 / 10 : ℝ) * j)) * (s' - s)) := by
  have hh0 := hh.1
  have hL : (0 : ℝ) < L := by exact_mod_cast hc.one_le
  have hli := inv_pos.2 hlam.1
  have hss : s < s' := lt_of_le_of_ne hP.1 fun he => by rw [he, hs'] at hs; linarith
  set w : Space d → ℝ := fun x => Real.exp (-ξ * f x) with hwdef
  have hw : Continuous w := Real.continuous_exp.comp (continuous_const.mul hf.continuous)
  have hpos : ∀ x, 0 < w x := fun x => Real.exp_pos _
  have hw1 : ∀ x, w x ≤ 1 := fun x => Real.exp_le_one_iff.2 (by nlinarith [hf.nonneg x])
  obtain ⟨hDl, hDV⟩ := weylMet_len_facts hD hw hpos hlam.1 hlf hP hlen
  have hfin : D.len P s s' ≠ ∞ := (hDl.trans_lt ENNReal.ofReal_lt_top).ne
  have hPc := continuousOn_of_isCurve hD hP
  set φ : Space d → ℝ := fun x => ε * (x i₀ - v i₀) with hφ
  have hφc : Continuous φ := continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i₀).continuous.sub continuous_const)
  obtain ⟨T, hTm, hTI, hT⟩ := exists_first_level (u := φ ∘ P) hss.le (hφc.comp_continuousOn hPc) hs hs' (by linarith)
  set x : ℝ → Space d := fun τ => P (T τ) with hx
  have hxm : Measurable x := by
    have h1 : Continuous (IccExtend hss.le ((Icc s s').domRestrict P)) := hPc.domRestrict.Icc_extend'
    have h2 : x = IccExtend hss.le ((Icc s s').domRestrict P) ∘ T := funext fun τ => by
      rw [Function.comp_apply, IccExtend_of_mem _ _ (hTI τ)]; rfl
    rw [h2]; exact h1.measurable.comp hTm
  have hwid := width_le hh hlh
  have hlev : IsLevelPath D φ P s s' (-(h / 2)) (h / 2) x l :=
    { lip := fun y z r hz => by
        have e : φ y - φ z = ε * (y i₀ - z i₀) := by simp only [hφ]; ring
        rw [e, abs_mul, hε, one_mul, abs_sub_comm]; exact hz i₀
      curve := hP
      mem := fun t ht => ringR_sub_annA (hv fun k => by
        by_cases hk : k = i₀
        · subst hk; linarith [hP₀ t ht]
        · linarith [hPl t ht k hk])
      finite := hfin
      sub := fun τ hτ => ⟨x τ, ⟨T τ, hTI τ, rfl⟩, (hT τ hτ).1⟩
      long := by linarith
      first := fun τ hτ => ⟨T τ, hTI τ, (hT τ hτ).1, rfl, (hT τ hτ).2⟩ }
  set I : Set ℝ := Icc (-(h / 2)) (h / 2) with hI
  set A : ℕ → Set ℝ := fun i => I ∩ x ⁻¹' (slabB v h i₀ (i + 1))ᶜ with hAdef
  have hA : ∀ i, MeasurableSet (A i) := fun i =>
    measurableSet_Icc.inter (hxm (isClosed_slabB v h i₀ (i + 1)).measurableSet.compl)
  have hall : ∀ i : ℕ, l ≤ i → ∫⁻ τ in I, gFun ξ q η ⊤ i (x τ) ≤
      ENNReal.ofReal (C₀ * L * (2 : ℝ) ^ (-(9 / 10 : ℝ) * i)) * ENNReal.ofReal (lam⁻¹ * (s' - s)) := fun i hi => by
    have h1 := hC φ P s s' _ _ x hlev i hi I measurableSet_Icc subset_rfl univ MeasurableSet.univ fun _ _ => subset_univ _
    rw [lenIn_univ hD] at h1
    exact h1.trans (mul_le_mul' le_rfl hDl)
  have hint := level_integrals (I := I) hA (fun i => inter_subset_left) (g := fun i τ => gFun ξ q η ⊤ i (x τ))
    (fun i => (measurable_gFun ξ q hη i).comp hxm) (L := L) hlj (K := C₀ * L) (by positivity) hlam.1 (sub_nonneg.2 hss.le)
    (hall l le_rfl) (hall j hlj.le) fun i hi => by
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
      refine (hC φ P s s' _ _ x hlev i hi1 (A i) (hA i) inter_subset_left (farV v h i₀ j) (isClosed_farV v h i₀ j).measurableSet
        fun τ hτ => cbox_sub_farV hi2 hτ.2).trans (mul_le_mul' le_rfl (hDV _ _ fun t ht htV => ?_))
      simp only [hwdef, hPf t ht htV, mul_zero, Real.exp_zero, le_refl]
  by_contra! hcon
  set M := 4 * L * (C₀ * L) * ((2 : ℝ) ^ (-(9 / 10 : ℝ) * l) + lam⁻¹ * (2 : ℝ) ^ (-(9 / 10 : ℝ) * j)) * (s' - s) with hM
  have hM0 : 0 < M := by
    have h1 := tpos (-(9 / 10 : ℝ) * l); have h2 := tpos (-(9 / 10 : ℝ) * j); have h3 := sub_pos.2 hss
    positivity
  have eM : 8 * C₀ * L ^ 2 / h * ((2 : ℝ) ^ (-(9 / 10 : ℝ) * l) + lam⁻¹ * (2 : ℝ) ^ (-(9 / 10 : ℝ) * j)) * (s' - s) = 2 * M / h := by
    rw [hM]; ring
  rw [eM] at hcon
  have hpt : ∀ τ ∈ I, ENNReal.ofReal (2 * M / h) ≤ L * (gFun ξ q η ⊤ j (x τ) + ∑ i ∈ Finset.Ico l j,
      (A i).indicator (fun τ => gFun ξ q η ⊤ i (x τ)) τ) + ENNReal.ofReal lam * (L * gFun ξ q η ⊤ l (x τ)) := fun τ hτ => by
    obtain ⟨i, hi1, hi2, hi3, hi4⟩ := exists_slab_level (hPl _ (hTI τ)) hlj.le
    have h1 := (hcon (T τ) (hTI τ)).trans_le (contact_bound hE hc hh hv hl hlh hlam.1 hw hpos hw1 (fun z hz => (hfl z hz).le) hi1
      (hP₀ _ (hTI τ)) hi3 hy)
    rw [add_comm] at h1
    refine (lt_of_add_lt_add_right h1).le.trans (add_le_add (mul_le_mul' le_rfl ?_) le_rfl)
    rcases hi4 with rfl | ⟨hi4, hi5⟩
    · exact le_self_add
    · refine le_trans (le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i => (A i).indicator
        (fun τ => gFun ξ q η ⊤ i (x τ)) τ) (fun _ _ => zero_le) (Finset.mem_Ico.2 ⟨hi1, hi4⟩))) le_add_self
      exact (indicator_of_mem (show τ ∈ A i from ⟨hτ, hi5⟩) fun τ => gFun ξ q η ⊤ i (x τ)).symm
  have h1 := (setLIntegral_mono' measurableSet_Icc hpt).trans hint
  rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff hM0.le,
    show 2 * M / h * (h / 2 - -(h / 2)) = 2 * M by field_simp; ring] at h1
  linarith

/-- **Lemma 11.8** (`lem:solid`), contact in a solid slab, with `C = 8 C₀`, where `C₀` is the constant of Lemma 9.7. -/
theorem contact_solid_slab (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (η : ℕ → Space d → ℝ) (D E : ExtMetric (Space d)), (∀ l, Continuous (η l)) → IsLocallyRegular D →
      IsLocallyRegular E → Certified ξ q L ⊤ η D E → (∀ p, E p ≤ D p) →
      ∀ (v : Space d) (h : ℝ), h ∈ Ioo (0 : ℝ) (1 / 8) → cbox v (4 * h) ⊆ ringR → ∀ (i₀ : Fin d) (l j : ℕ), L ≤ l → l < j →
      (2 : ℝ) ^ (-(l : ℝ) / 2) ≤ h / 32 →
      let slab : Set (Space d) := {x | |x i₀ - v i₀| ≤ h / 2 ∧ ∀ i, i ≠ i₀ → |x i - v i| ≤ h + (2 : ℝ) ^ (5 - (l : ℝ))}
      ∀ (lam : ℝ) (f : Space d → ℝ), lam ∈ Ioo (0 : ℝ) 1 → IsBump f → (∀ x, lam ≤ Real.exp (-ξ * f x)) →
      (∀ x ∈ cbox v h, Real.exp (-ξ * f x) = lam) → (∀ x ∈ slab, (∃ i, i ≠ i₀ ∧ h + (2 : ℝ) ^ (-(j : ℝ)) ≤ |x i - v i|) → f x = 0) →
      ∀ (P : ℝ → Space d) (s s' : ℝ), D.IsCurve P s s' → MapsTo P (Icc s s') slab →
      (∀ r r' : ℝ, s ≤ r → r ≤ r' → r' ≤ s' → (discMet ξ f D).len P r r' = ENNReal.ofReal (r' - r)) →
      (P s i₀ = v i₀ - h / 2 ∧ P s' i₀ = v i₀ + h / 2 ∨ P s i₀ = v i₀ + h / 2 ∧ P s' i₀ = v i₀ - h / 2) →
      ∀ y ∈ cbox v (h / 2), ∃ σ ∈ Icc s s', intDist (discMet ξ f E) (cbox v (2 * h)) (P σ) y ≤
        ENNReal.ofReal lam * (ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l)) + 2 * L * gFun ξ q η ⊤ l y) +
          ENNReal.ofReal (C * L ^ 2 / h * ((2 : ℝ) ^ (-(9 / 10 : ℝ) * l) + lam⁻¹ * (2 : ℝ) ^ (-(9 / 10 : ℝ) * j)) * (s' - s)) := by
  obtain ⟨C₀, hC₀, H⟩ := certificate_consequences hd hξ q
  refine ⟨8 * C₀, by positivity, ?_⟩
  intro L η D E hη hD hE hc _ v h hh hv i₀ l j hl hlj hlh slab lam f hlam hf hlf hfl hf0 P s s' hP hPs hlen hends y hy
  have hC := fun φ P a b α β x (h : IsLevelPath D φ P a b α β x l) i (hi : l ≤ i) I₀ hI₀ hI V hV hIV =>
    (((H L ⊤ η D E hη hD hE hc D (Or.inl rfl) l hl le_top φ P a b α β x h).1 i hi le_top).2 I₀ hI₀ hI V hV hIV).2
  have key := fun (ε : ℝ) (hε : |ε| = 1) hs hs' => contact_oriented hξ hC₀ hη hD hE hc hl hlj hC hh hv (i₀ := i₀) hlh hlam hf hlf hfl hP
    (fun t ht => (hPs ht).1) (fun t ht => (hPs ht).2) (fun t ht h => hf0 _ (hPs ht) h) (hlen s s' le_rfl hP.1 le_rfl) hε hs hs' hy
  rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key 1 (by simp) (by rw [h1]; ring) (by rw [h2]; ring)
  · exact key (-1) (by simp) (by rw [h1]; ring) (by rw [h2]; ring)

end NonposCharge.Proofs
