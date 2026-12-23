import NonposCharge.Proofs.S11BindContact

/-!
# `prop:binding`: Case 1, the path leaves the wall (`Step11`), and Case 3, the bypass (`Step15`)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox isOpen_obox isClosed_cbox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Bind

variable {d : ℕ}

theorem admissible_reverse {ξ : ℝ} {f : Space d → ℝ} {D : ExtMetric (Space d)} {P : ℝ → Space d} {T : ℝ} (h : IsAdmissible ξ f D P T) :
    IsAdmissible ξ f D (fun s => P (T - s)) T where
  continuousOn := h.continuousOn.comp (f := fun s : ℝ => T - s) (by fun_prop) fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  start := by simpa using h.stop
  stop := by simpa using h.start
  meets := by
    obtain ⟨s, hs, h'⟩ := h.meets
    exact ⟨T - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by simpa using h'⟩
  param := fun s s' h0 h1 h2 hm => by
    obtain ⟨g1, g2⟩ := h.param (T - s') (T - s) (by linarith) (by linarith) (by linarith) fun u hu => by
      have := hm (x := T - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
      simpa using this
    refine ⟨⟨h1, g1.2.comp (f := fun u : ℝ => T - u) (by fun_prop) fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩⟩, ?_⟩
    rw [len_reverse' _ _ _ h1, g2]; congr 1; ring

theorem zero_of_notMem_tsupport {f : Space d → ℝ} {x : Space d} (h : x ∉ tsupport f) : f x = 0 := by
  by_contra h'; exact h (subset_tsupport f h')

/-- `f = 0` on the path also at the first time, by continuity. -/
theorem zero_closed {f : Space d → ℝ} (hf : IsBump f) {P : ℝ → Space d} {a b : ℝ} (hab : a < b) (hP : ContinuousOn P (Icc a b)) (h : ∀ s ∈ Ioc a b, f (P s) = 0) :
    ∀ s ∈ Icc a b, f (P s) = 0 :=
  mapsTo_Icc_of_Ioo hab hP (C := {x | f x = 0}) (isClosed_eq hf.continuous continuous_const) fun s hs => h s (Ioo_subset_Ioc_self hs)

/-- One side of Case 1. -/
theorem wall_side {ξ : ℝ} {f : Space d → ℝ} {D E : ExtMetric (Space d)} (hD : IsLocallyRegular D) (hf : IsBump f)
    {Z₀ Net : Set (Space d)} {hw ϱ₂ ρ₂ ρ w A₂ : ℝ} (hZc : IsCompact Z₀) (hZs : Z₀ ⊆ cbox 0 6.5 \ obox 0 4.5) (hϱ : 0 < ϱ₂) (hϱw : 4 * ϱ₂ ≤ hw) (hw8 : hw ≤ 1 / 8)
    (hρ₂ : ρ ≤ ρ₂) (hρϱ : ρ₂ < ϱ₂) (hsupp : tsupport f ⊆ supNhd Z₀ ρ)
    (hlow : ∀ x ∈ cbox (0 : Space d) 12, ∀ y, y ∉ obox x (hw / 2) → ENNReal.ofReal w ≤ D (x, y))
    (hcon : ∀ x₀ ∈ Z₀, ∀ (Q : ℝ → Space d) (a b : ℝ), D.IsCurve Q a b → D.len Q a b ≤ ENNReal.ofReal A₂ → MapsTo Q (Icc a b) (cbox x₀ ϱ₂) →
      (∃ s ∈ Icc a b, Q s ∈ cbox x₀ ρ₂) → (∃ s ∈ Icc a b, Q s ∈ lsph x₀ ϱ₂) →
      ∃ s ∈ Icc a b, ∃ ν ∈ Net, intDist E ringR (Q s) ν ≤ ENNReal.ofReal (w / 16))
    {P : ℝ → Space d} {T a t : ℝ} (hP : IsAdmissible ξ f D P T) (ha : 0 ≤ a) (hat : a ≤ t) (htT : t ≤ T) (htA : t - a ≤ A₂) (hPa : P a ∈ tsupport f)
    (hPt : P t ∉ supNhd Z₀ hw) :
    ∃ s c : ℝ, a ≤ s ∧ s ≤ c ∧ c ≤ t ∧ w ≤ c - s ∧ MapsTo P (Icc s c) ringR ∧ ∃ ν ∈ Net, intDist E ringR (P s) ν ≤ ENNReal.ofReal (w / 16) := by
  have hc := hP.continuousOn
  obtain ⟨a₀, ha₀, ⟨x₀, hx₀, hax⟩, hlast⟩ := exists_last (hc.mono (Icc_subset_Icc ha htT)) (isCompact_supNhd hZc ρ₂).isClosed
    ⟨a, left_mem_Icc.2 hat, supNhd_mono subset_rfl hρ₂ (hsupp hPa)⟩
  have hcI : ∀ {u v : ℝ}, a₀ ≤ u → v ≤ t → ContinuousOn P (Icc u v) := fun h1 h2 => hc.mono (Icc_subset_Icc (by linarith [ha₀.1]) (h2.trans htT))
  have hout : P t ∉ obox x₀ hw := fun h => hPt ⟨x₀, hx₀, HigherDimLFPP.DGZ.obox_subset_cbox _ _ h⟩
  obtain ⟨c, hcI', hcm, hcs⟩ := exists_exit ha₀.2 (hcI le_rfl le_rfl) (cbox_le hax (by linarith)) hout
  have hcout : P c ∉ obox x₀ ϱ₂ := fun h => hcs.2 (obox_mono (by linarith) h)
  obtain ⟨c', hc'I, hc'm, hc's⟩ := exists_exit hcI'.1 (hcI le_rfl hcI'.2) (cbox_le hax hρϱ.le) hcout
  have hac' : a₀ < c' := lt_of_le_of_ne hc'I.1 fun h => hc's.2 (by rw [← h]; exact cbox_subset_obox hρϱ hax)
  have hac : a₀ < c := hac'.trans_le hc'I.2
  have hR : MapsTo P (Icc a₀ c) ringR := fun s hs => IsSkel.shell_near (hcm hs) (hZs hx₀) (by linarith) (by linarith)
  have hU : UnitPath ξ f D P a₀ c := unitPath_of_admissible hP (ha.trans ha₀.1) hac.le (hcI'.2.trans htT) (hR.mono_right ringR_sub)
  have h0 : ∀ s ∈ Icc a₀ c, f (P s) = 0 := zero_closed hf hac (hcI le_rfl hcI'.2) fun s hs => zero_of_notMem_tsupport fun h' =>
    hlast s ⟨hs.1, hs.2.trans hcI'.2⟩ (supNhd_mono subset_rfl hρ₂ (hsupp h'))
  have hU' := hU.sub le_rfl hac'.le hc'I.2
  have hl' := hU'.len_eq hf hD fun s hs => h0 s ⟨hs.1, hs.2.trans hc'I.2⟩
  obtain ⟨s, hs, ν, hν, hle⟩ := hcon x₀ hx₀ P a₀ c' hU'.curve (by rw [hl']; exact ENNReal.ofReal_le_ofReal (by linarith [ha₀.1, hc'I.2, hcI'.2])) hc'm
    ⟨a₀, left_mem_Icc.2 hac'.le, hax⟩ ⟨c', right_mem_Icc.2 hac'.le, hc's⟩
  have hsc : s ≤ c := hs.2.trans hc'I.2
  refine ⟨s, c, ha₀.1.trans hs.1, hsc, hcI'.2, ?_, hR.mono_left (Icc_subset_Icc hs.1 le_rfl), ν, hν, hle⟩
  have hU2 := hU.sub hs.1 hsc le_rfl
  have hfar : P c ∉ obox (P s) (hw / 2) := fun h => hcs.2 fun i => by
    have h3 := h i; have h4 := hc'm hs i
    calc |P c i - x₀ i| = |(P c i - P s i) + (P s i - x₀ i)| := by ring_nf
      _ < hw := (abs_add_le _ _).trans_lt (by linarith)
  have h1 : ENNReal.ofReal w ≤ D (P s, P c) := hlow _ (cbox_le (hR ⟨hs.1, hsc⟩).1 (by norm_num)) _ hfar
  have h2 := (h1.trans (D.le_len P hU2.curve.1)).trans_eq (hU2.len_eq hf hD fun u hu => h0 u ⟨hs.1.trans hu.1, hu.2⟩)
  exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 h2

theorem step11 : Step11 := by
  intro d hd ξ f D E hξ hD hE hf Z₀ Net hw ϱ₂ ρ₂ ρ w A₂ hZc hZs hϱ hϱw hw8 hρ hρ₂ hρϱ hw0 hsupp hlow hcon hnet P T tm tp t hP htm htp hA hPm hPp ht hPt
  obtain ⟨s, c, h1, h2, h3, h4, h5, ν, hν, h6⟩ := wall_side hD hf hZc hZs hϱ hϱw hw8 hρ₂ hρϱ hsupp hlow hcon hP htm ht.1 (ht.2.trans htp) (by linarith [ht.2]) hPm hPt
  obtain ⟨s', c', h1', h2', h3', h4', h5', ν', hν', h6'⟩ := wall_side hD hf hZc hZs hϱ hϱw hw8 hρ₂ hρϱ hsupp hlow hcon (admissible_reverse hP) (a := T - tp) (t := T - t)
    (by linarith) (by linarith [ht.2]) (by linarith [ht.1]) (by linarith [ht.1]) (by simpa using hPp) (by simpa using hPt)
  have h7 : P (T - s') ∈ (ringR : Set (Space d)) := h5' (left_mem_Icc.2 h2')
  refine ⟨s, T - s', h1, by linarith, by linarith, h5 (left_mem_Icc.2 h2), h7, ?_, ?_⟩
  · have hself := fun x y : Space d => intDist_disc_le_self (ξ := ξ) hξ hf hE (Subset.refl (ringR : Set (Space d))) x y
    calc intDist (discMet ξ f E) ringR (P s) (P (T - s'))
        ≤ intDist (discMet ξ f E) ringR (P s) ν + (intDist (discMet ξ f E) ringR ν ν' + intDist (discMet ξ f E) ringR ν' (P (T - s'))) :=
          (intDist_triangle _ _ _ _ _).trans (add_le_add le_rfl (intDist_triangle _ _ _ _ _))
      _ ≤ ENNReal.ofReal (w / 16) + (ENNReal.ofReal (w / 8) + ENNReal.ofReal (w / 16)) :=
          add_le_add ((hself _ _).trans h6) (add_le_add (hnet ν hν ν' hν') (by rw [intDist_comm]; exact (hself _ _).trans h6'))
      _ = ENNReal.ofReal (w / 16 + (w / 8 + w / 16)) := by rw [← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_add (by linarith) (by linarith)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  · have h8 : ENNReal.ofReal w ≤ volume (Icc s c) := by rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal h4
    exact h8.trans (measure_mono fun u hu => ⟨⟨hu.1, by linarith [hu.2]⟩, h5 hu⟩)

/-! ### The bypass -/

/-- One side of the bypass: the path leaves the arc `N` near `N r` and goes to the outside. -/
theorem bypass_side {ξ : ℝ} {f : Space d → ℝ} {D E : ExtMetric (Space d)} (hD : IsLocallyRegular D) (hf : IsBump f)
    {N : ℝ → Space d} {lN AP A₂ η C₅ : ℝ} {J : ℕ} (hN : InLevelClass D AP lN N) (hC₅ : 0 < C₅) (hJ : 1 ≤ J) (hA₂ : 0 ≤ A₂) (hϱ8 : (2 : ℝ) ^ (4 - (J : ℝ)) ≤ 1 / 8)
    (hcD : ContactD C₅ J D E) (hη : C₅ / J * (A₂ + AP) ≤ η) (hmod : ∀ r ∈ Icc 0 lN, ∀ r' ∈ Icc 0 lN, N r' ∈ cbox (N r) ((2 : ℝ) ^ (4 - (J : ℝ))) → |r - r'| ≤ η)
    {P : ℝ → Space d} {T a b r : ℝ} (hP : IsAdmissible ξ f D P T) (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) (hbA : b - a ≤ A₂) (hPb : P b ∉ obox 0 7)
    (h0 : ∀ s ∈ Ioc a b, f (P s) = 0) (hr : r ∈ Icc 0 lN) (hPa : P a ∈ cbox (N r) ((2 : ℝ) ^ (-(2 * (J : ℝ))))) :
    ∃ s ∈ Icc a b, P s ∈ (ringR : Set (Space d)) ∧ ∃ r' ∈ Icc 0 lN, |r - r'| ≤ η ∧ intDist E ringR (P s) (N r') ≤ ENNReal.ofReal η := by
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hAP : 0 ≤ AP := hN.pos.le.trans hN.le
  have hCJ : 0 ≤ C₅ / J := (div_pos hC₅ hJ0).le
  set ϱ : ℝ := (2 : ℝ) ^ (4 - (J : ℝ)) with hϱd
  set ρ : ℝ := (2 : ℝ) ^ (-(2 * (J : ℝ))) with hρd
  have hϱ : 0 < ϱ := by positivity
  have hρ : 0 < ρ := by positivity
  have hρϱ : ρ < ϱ := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  have hx := hN.mapsTo hr
  have hsub : cbox (N r) ϱ ⊆ (ringR : Set (Space d)) := fun x h' => IsSkel.shell_near h' hx (by linarith) (by linarith)
  have hPb' : P b ∉ obox (N r) ϱ := fun h => hPb fun i => by
    have h1 := h i; have h2 := hx.1 i
    calc |P b i - (0 : Space d) i| = |(P b i - N r i) + (N r i - (0 : Space d) i)| := by ring_nf
      _ < 7 := (abs_add_le _ _).trans_lt (by linarith)
  obtain ⟨c, hc, hcm, hcs⟩ := exists_exit hab (hP.continuousOn.mono (Icc_subset_Icc ha hbT)) (cbox_le hPa hρϱ.le) hPb'
  have hac : a < c := lt_of_le_of_ne hc.1 fun h => hcs.2 (by rw [← h]; exact cbox_subset_obox hρϱ hPa)
  have hU : UnitPath ξ f D P a c := unitPath_of_admissible hP ha hac.le (hc.2.trans hbT) ((hcm.mono_right hsub).mono_right ringR_sub)
  have hl := hU.len_eq hf hD (zero_closed hf hac (hP.continuousOn.mono (Icc_subset_Icc ha (hc.2.trans hbT))) fun s hs => h0 s ⟨hs.1, hs.2.trans hc.2⟩)
  have hl2 : D.len P a c ≤ ENNReal.ofReal A₂ := by rw [hl]; exact ENNReal.ofReal_le_ofReal (by linarith [hc.2])
  -- the arc
  have hends : N 0 ∉ obox (N r) ϱ ∨ N lN ∉ obox (N r) ϱ := by
    by_contra h'
    push Not at h'
    obtain ⟨i, hi⟩ : ∃ i, 6 ≤ |N lN i - (0 : Space d) i| := by
      by_contra h2; push Not at h2; exact hN.stop.2 h2
    have h1 := h'.1 i; have h2 := h'.2 i; have h3 := hN.start.1 i
    have : |N lN i - (0 : Space d) i| < 6 := by
      calc |N lN i - (0 : Space d) i| = |(N lN i - N r i) + ((N r i - N 0 i) + (N 0 i - (0 : Space d) i))| := by ring_nf
        _ ≤ |N lN i - N r i| + (|N r i - N 0 i| + |N 0 i - (0 : Space d) i|) := (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
        _ < 6 := by rw [abs_sub_comm (N r i)]; linarith
    linarith
  obtain ⟨u, v, k1, k2, k3, k4, hm, hsph⟩ := exists_piece (isCurve_continuousOn hD hN.curve) hr (self_mem_cbox _ hϱ.le) hends
  have hNl : D.len N u v ≤ ENNReal.ofReal AP := (hN.len_le u v k1 (k2.trans k3) k4).trans (ENNReal.ofReal_le_ofReal (by linarith [hN.le]))
  obtain ⟨s, hs, r', hr', hle⟩ := hcD (N r) (cbox_le hx.1 (by norm_num)) D (Or.inl rfl) P N a c u v hU.curve (isCurve_sub hN.curve k1 (k2.trans k3) k4)
    (hl2.trans_lt ENNReal.ofReal_lt_top) (hNl.trans_lt ENNReal.ofReal_lt_top) hcm hm ⟨a, left_mem_Icc.2 hac.le, hPa⟩ ⟨c, right_mem_Icc.2 hac.le, hcs⟩
    ⟨r, ⟨k2, k3⟩, self_mem_cbox _ hρ.le⟩ hsph
  have hr'' : r' ∈ Icc 0 lN := ⟨k1.trans hr'.1, hr'.2.trans k4⟩
  refine ⟨s, ⟨hs.1, hs.2.trans hc.2⟩, hsub (hcm hs), r', hr'', hmod r hr r' hr'' (hm hr'), (intDist_anti _ hsub _ _).trans (hle.trans ?_)⟩
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hη)
  rw [ENNReal.ofReal_mul hCJ, ENNReal.ofReal_add hA₂ hAP]
  exact mul_le_mul' le_rfl (add_le_add hl2 hNl)

theorem step15 : Step15 := by
  intro d hd ξ f D E hξ hD hE hED hf N lN AP A₂ η C₅ J hN hNl hC₅ hJ hA₂ hη hϱ8 hcD hCη hmod P T σm σp tm tp r r' hP h0 h1 h2 h3 h4 h5 hPm hPp hfm hfp hr hr' hrr hPtm hPtp
  obtain ⟨s₂, hs₂, hR₂, q', hq', hrq', hle₂⟩ := bypass_side hD hf hN hC₅ hJ hA₂ hϱ8 hcD hCη hmod hP (by linarith) h3 h4 (by linarith) hPp hfp hr' hPtp
  obtain ⟨s₁, hs₁, hR₁, q, hq, hrq, hle₁⟩ := bypass_side hD hf hN hC₅ hJ hA₂ hϱ8 hcD hCη hmod (admissible_reverse hP) (a := T - tm) (b := T - σm) (r := r)
    (by linarith) (by linarith) (by linarith) (by linarith) (by simpa using hPm) (fun s hs => hfm (T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩) hr (by simpa using hPtm)
  refine ⟨T - s₁, s₂, by linarith [hs₁.2], by linarith [hs₁.1], hs₂.1, hs₂.2, hR₁, hR₂, ?_⟩
  have hlipD : ∀ s ∈ Icc 0 lN, ∀ s' ∈ Icc 0 lN, D (N s, N s') ≤ ENNReal.ofReal |s - s'| := by
    have hle : ∀ s ∈ Icc 0 lN, ∀ s' ∈ Icc 0 lN, s ≤ s' → D (N s, N s') ≤ ENNReal.ofReal |s - s'| := fun s hs s' hs' h => by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
      exact (D.le_len N h).trans (hN.len_le s s' hs.1 h hs'.2)
    intro s hs s' hs'
    rcases le_total s s' with h | h
    · exact hle s hs s' hs' h
    · rw [D.comm, abs_sub_comm]; exact hle s' hs' s hs h
  have hNE : ∀ s ∈ Icc 0 lN, ∀ s' ∈ Icc 0 lN, s ≤ s' → intDist E ringR (N s) (N s') ≤ ENNReal.ofReal |s - s'| := fun s hs s' hs' h => by
    have hsub : Icc s s' ⊆ Icc 0 lN := Icc_subset_Icc hs.1 hs'.2
    have hlip : LipschitzOnWith 1 (E.pt ∘ N) (Icc s s') := lip_iff.2 fun u hu u' hu' => (hED _).trans (hlipD u (hsub hu) u' (hsub hu'))
    have h1 := intDist_le_len (D := E) (U := ringR) ⟨h, hlip.continuousOn⟩ fun u hu => by
      have := hN.mapsTo (hsub hu)
      exact ⟨cbox_le this.1 (by norm_num), fun h' => this.2 (obox_mono (by norm_num) h')⟩
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    exact h1.trans (len_le_of_lip hlip)
  have hNE' : intDist E ringR (N q) (N q') ≤ ENNReal.ofReal |q - q'| := by
    rcases le_total q q' with h | h
    · exact hNE q hq q' hq' h
    · rw [intDist_comm, abs_sub_comm]; exact hNE q' hq' q hq h
  have hqq : |q - q'| ≤ 4 * η := by
    rw [abs_le] at hrq hrq' hrr ⊢
    constructor <;> linarith [hrq.1, hrq.2, hrq'.1, hrq'.2, hrr.1, hrr.2]
  calc intDist E ringR (P (T - s₁)) (P s₂) ≤ intDist E ringR (P (T - s₁)) (N q) + (intDist E ringR (N q) (N q') + intDist E ringR (N q') (P s₂)) :=
        (intDist_triangle _ _ _ _ _).trans (add_le_add le_rfl (intDist_triangle _ _ _ _ _))
    _ ≤ ENNReal.ofReal η + (ENNReal.ofReal (4 * η) + ENNReal.ofReal η) :=
        add_le_add hle₁ (add_le_add (hNE'.trans (ENNReal.ofReal_le_ofReal hqq)) (by rw [intDist_comm]; exact hle₂))
    _ = ENNReal.ofReal (6 * η) := by
        rw [← ENNReal.ofReal_add (by linarith) hη.le, ← ENNReal.ofReal_add hη.le (by linarith)]; congr 1; ring

end NonposCharge.Proofs.Bind
