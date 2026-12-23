import NonposCharge.Proofs.S11BindDefs
import NonposCharge.Proofs.S09Loc

/-!
# `prop:binding`, tools: neighborhoods, internal distances, weights and unit paths
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Bind

variable {d : ℕ}

/-! ### Cubes and neighborhoods -/

theorem cbox_symm {x y : Space d} {r : ℝ} (h : x ∈ cbox y r) : y ∈ cbox x r := fun i => by rw [abs_sub_comm]; exact h i

theorem obox_symm {x y : Space d} {r : ℝ} (h : x ∈ obox y r) : y ∈ obox x r := fun i => by rw [abs_sub_comm]; exact h i

theorem cbox_trans {x y z : Space d} {r s : ℝ} (h : x ∈ cbox y r) (h' : y ∈ cbox z s) : x ∈ cbox z (r + s) := fun i => by
  have h1 := h i; have h2 := h' i
  calc |x i - z i| = |(x i - y i) + (y i - z i)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2)

theorem cbox_le {x z : Space d} {r s : ℝ} (h : x ∈ cbox z r) (hrs : r ≤ s) : x ∈ cbox z s := cbox_mono hrs h

theorem self_mem_cbox (x : Space d) {r : ℝ} (hr : 0 ≤ r) : x ∈ cbox x r := fun i => by simpa using hr

theorem cbox_sub_cbox {x z : Space d} {r s t : ℝ} (h : x ∈ cbox z r) (hrs : r + s ≤ t) : cbox x s ⊆ cbox z t :=
  fun _ hy => cbox_le (cbox_trans hy h) (by linarith)

/-- A point at distance at most `r` from a point outside `obox z s` is outside `obox z (s-r)`. -/
theorem notMem_obox_of_near {x y z : Space d} {r s t : ℝ} (h : x ∈ cbox y r) (hy : y ∉ obox z s) (hst : t + r ≤ s) : x ∉ obox z t :=
  fun hx => hy fun i => by
    have h1 := cbox_symm h i; have h2 := hx i
    calc |y i - z i| = |(y i - x i) + (x i - z i)| := by ring_nf
      _ < s := (abs_add_le _ _).trans_lt (by linarith)

theorem mem_supNhd_self {T : Set (Space d)} {r : ℝ} (hr : 0 ≤ r) : T ⊆ supNhd T r := fun x hx => ⟨x, hx, self_mem_cbox x hr⟩

theorem supNhd_mono {T T' : Set (Space d)} {r r' : ℝ} (hT : T ⊆ T') (hr : r ≤ r') : supNhd T r ⊆ supNhd T' r' :=
  fun _ ⟨y, hy, h⟩ => ⟨y, hT hy, cbox_le h hr⟩

theorem supNhd_near {T : Set (Space d)} {x y : Space d} {r s t : ℝ} (h : x ∈ cbox y s) (hy : y ∈ supNhd T r) (ht : s + r ≤ t) :
    x ∈ supNhd T t := by
  obtain ⟨z, hz, h'⟩ := hy
  exact ⟨z, hz, cbox_le (cbox_trans h h') ht⟩

theorem supNhd_union (T T' : Set (Space d)) (r : ℝ) : supNhd (T ∪ T') r = supNhd T r ∪ supNhd T' r := by
  ext x
  constructor
  · rintro ⟨y, hy | hy, h⟩
    exacts [Or.inl ⟨y, hy, h⟩, Or.inr ⟨y, hy, h⟩]
  · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
    exacts [⟨y, Or.inl hy, h⟩, ⟨y, Or.inr hy, h⟩]

theorem isCompact_supNhd {T : Set (Space d)} (hT : IsCompact T) (r : ℝ) : IsCompact (supNhd T r) := by
  have h : supNhd T r = (fun p : Space d × Space d => p.1 + p.2) '' (T ×ˢ cbox 0 r) := by
    ext x
    constructor
    · rintro ⟨y, hy, h⟩
      exact ⟨(y, x - y), ⟨hy, fun i => by simpa using h i⟩, by simp⟩
    · rintro ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩
      exact ⟨y, hy, fun i => by simpa using hz i⟩
  rw [h]
  exact (hT.prod (isCompact_cbox 0 r)).image continuous_add

/-! ### Internal distances -/

theorem intDist_comm (X : ExtMetric (Space d)) (U : Set (Space d)) (x y : Space d) : intDist X U x y = intDist X U y x :=
  internalEDist_comm _ _ _

theorem intDist_triangle (X : ExtMetric (Space d)) (U : Set (Space d)) (x y z : Space d) :
    intDist X U x z ≤ intDist X U x y + intDist X U y z := internalEDist_triangle _ _ _ _

theorem intDist_anti (X : ExtMetric (Space d)) {U V : Set (Space d)} (h : U ⊆ V) (x y : Space d) : intDist X V x y ≤ intDist X U x y :=
  internalEDist_anti (image_mono h) _ _

theorem intDist_self (X : ExtMetric (Space d)) {U : Set (Space d)} {x : Space d} (h : x ∈ U) : intDist X U x x = 0 :=
  internalEDist_self ⟨x, h, rfl⟩

theorem isCurve_sub {X : ExtMetric (Space d)} {P : ℝ → Space d} {a b s t : ℝ} (h : X.IsCurve P a b) (h1 : a ≤ s) (h2 : s ≤ t) (h3 : t ≤ b) :
    X.IsCurve P s t := ⟨h2, h.2.mono (Icc_subset_Icc h1 h3)⟩

theorem len_mono (X : ExtMetric (Space d)) (P : ℝ → Space d) {a b s t : ℝ} (h1 : a ≤ s) (h3 : t ≤ b) : X.len P s t ≤ X.len P a b :=
  curveLength_mono _ h1 h3

/-- The internal distance of two points of a path, in any order. -/
theorem intDist_le_len_sub {X : ExtMetric (Space d)} {U : Set (Space d)} {P : ℝ → Space d} {a b s t : ℝ} (h : X.IsCurve P a b)
    (hU : MapsTo P (Icc a b) U) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : intDist X U (P s) (P t) ≤ X.len P a b := by
  rcases le_total s t with hst | hst
  · exact (intDist_le_len (isCurve_sub h hs.1 hst ht.2) (hU.mono_left (Icc_subset_Icc hs.1 ht.2))).trans (len_mono X P hs.1 ht.2)
  · rw [intDist_comm]
    exact (intDist_le_len (isCurve_sub h ht.1 hst hs.2) (hU.mono_left (Icc_subset_Icc ht.1 hs.2))).trans (len_mono X P ht.1 hs.2)

theorem isCurve_reverse {X : ExtMetric (Space d)} {P : ℝ → Space d} {a b : ℝ} (h : X.IsCurve P a b) : X.IsCurve (fun s => P (a + b - s)) a b :=
  ⟨h.1, h.2.comp (f := fun s : ℝ => a + b - s) (by fun_prop) fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩

theorem len_reverse' (X : ExtMetric (Space d)) (P : ℝ → Space d) (c : ℝ) {s t : ℝ} (hst : s ≤ t) :
    X.len (fun u => P (c - u)) s t = X.len P (c - t) (c - s) := by
  have h := curveLength_comp_of_continuousOn_antitoneOn (X.pt ∘ P) (φ := fun u => c - u) hst (by fun_prop) (fun x _ y _ hxy => by simp only; linarith)
  exact h

/-! ### Integrals along paths -/

theorem arcIntegral_le {X : ExtMetric (Space d)} {w : Space d → ℝ} {P : ℝ → Space d} {a b : ℝ} (hP : X.IsCurve P a b) (hL : X.len P a b ≠ ∞) {c : ℝ}
    (h : ∀ t ∈ Icc a b, w (P t) ≤ c) : arcIntegral X w P hP hL ≤ ENNReal.ofReal c * X.len P a b := by
  have h2 := curveArclengthMeasure_univ (X.pt ∘ P) hP.1 hP.2 hL
  change _ = X.len P a b at h2
  rw [← h2, ← lintegral_const]
  refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_))
  exact ENNReal.ofReal_le_ofReal (h t (Ioc_subset_Icc_self ht))

theorem le_arcIntegral {X : ExtMetric (Space d)} {w : Space d → ℝ} {P : ℝ → Space d} {a b : ℝ} (hP : X.IsCurve P a b) (hL : X.len P a b ≠ ∞) {c : ℝ}
    (h : ∀ t ∈ Icc a b, c ≤ w (P t)) : ENNReal.ofReal c * X.len P a b ≤ arcIntegral X w P hP hL := by
  have h2 := curveArclengthMeasure_univ (X.pt ∘ P) hP.1 hP.2 hL
  change _ = X.len P a b at h2
  rw [← h2, ← lintegral_const]
  refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_))
  exact ENNReal.ofReal_le_ofReal (h t (Ioc_subset_Icc_self ht))

/-! ### The weight of a bump -/

theorem continuous_wt {ξ : ℝ} {f : Space d → ℝ} (hf : IsBump f) : Continuous fun x => Real.exp (-ξ * f x) := by
  have := hf.continuous; fun_prop

theorem disc_len {ξ : ℝ} {f : Space d → ℝ} (hf : IsBump f) {X : ExtMetric (Space d)} (hX : IsLocallyRegular X) {P : ℝ → Space d} {a b : ℝ}
    (hP : X.IsCurve P a b) (hL : X.len P a b ≠ ∞) : (discMet ξ f X).len P a b = arcIntegral X (fun x => Real.exp (-ξ * f x)) P hP hL :=
  weylMet_len hX (continuous_wt hf) (fun _ => Real.exp_pos _) P a b hP hL

/-- A weight `≤ c` on `S` : `X_f(x,y;S') ≤ c X(x,y;S)`. -/
theorem intDist_disc_le {ξ : ℝ} {f : Space d → ℝ} (hf : IsBump f) {X : ExtMetric (Space d)} (hX : IsLocallyRegular X) {S S' : Set (Space d)}
    (hS : S ⊆ S') {c : ℝ} (hc : 0 < c) (h : ∀ x ∈ S, Real.exp (-ξ * f x) ≤ c) (x y : Space d) :
    intDist (discMet ξ f X) S' x y ≤ ENNReal.ofReal c * intDist X S x y := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  by_cases htop : intDist X S x y = ∞
  · rw [htop, ENNReal.mul_top hc0]; exact le_top
  rw [mul_comm, ← ENNReal.div_le_iff hc0 ENNReal.ofReal_ne_top]
  refine le_of_forall_gt fun e he => ?_
  obtain ⟨l, P, hl, hPS, h0, h1, hle, hlip⟩ := exists_unit_path he
  have hlip' := lip_iff.2 hlip
  have hP : X.IsCurve P 0 l := ⟨hl, hlip'.continuousOn⟩
  have hlen : X.len P 0 l ≤ ENNReal.ofReal l := by simpa using len_le_of_lip hlip'
  have hL : X.len P 0 l ≠ ∞ := (hlen.trans_lt ENNReal.ofReal_lt_top).ne
  have h2 := ((weylMet_curve_iff hX (continuous_wt (ξ := ξ) hf) (fun _ => Real.exp_pos _) P 0 l).2 ⟨hP, hL⟩).1
  have h3 := intDist_le_len h2 (hPS.mono_right hS)
  rw [h0, h1] at h3
  refine lt_of_le_of_lt ?_ hle
  rw [ENNReal.div_le_iff hc0 ENNReal.ofReal_ne_top, mul_comm]
  refine h3.trans ?_
  have h4 := disc_len (ξ := ξ) hf hX hP hL
  rw [discMet] at h4
  rw [h4]
  exact (arcIntegral_le hP hL fun t ht => h _ (hPS ht)).trans (mul_le_mul' le_rfl hlen)

theorem wt_le_one {ξ : ℝ} (hξ : 0 < ξ) {f : Space d → ℝ} (hf : IsBump f) (x : Space d) : Real.exp (-ξ * f x) ≤ 1 :=
  Real.exp_le_one_iff.2 (by nlinarith [hf.nonneg x])

theorem intDist_disc_le_self {ξ : ℝ} (hξ : 0 < ξ) {f : Space d → ℝ} (hf : IsBump f) {X : ExtMetric (Space d)} (hX : IsLocallyRegular X)
    {S S' : Set (Space d)} (hS : S ⊆ S') (x y : Space d) : intDist (discMet ξ f X) S' x y ≤ intDist X S x y := by
  simpa using intDist_disc_le (ξ := ξ) hf hX hS one_pos (fun x _ => wt_le_one hξ hf x) x y

/-- The weight of a bump is bounded below. -/
theorem exists_wt_lower (ξ : ℝ) {f : Space d → ℝ} (hf : IsBump f) : ∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ Real.exp (-ξ * f x) := by
  obtain ⟨m, hm, h⟩ := exists_min_pos (isCompact_cbox (0 : Space d) 6.5) (continuous_wt (ξ := ξ) hf) fun _ => Real.exp_pos _
  refine ⟨min m 1, lt_min hm one_pos, fun x => ?_⟩
  by_cases hx : x ∈ cbox (0 : Space d) 6.5
  · exact (min_le_left _ _).trans (h x hx)
  · rw [hf.zero_off x fun h' => hx fun i => (h'.2 i).le, mul_zero, Real.exp_zero]; exact min_le_right _ _

theorem le_disc {ξ : ℝ} {f : Space d → ℝ} (hf : IsBump f) {X : ExtMetric (Space d)} (hX : IsLocallyRegular X) {c : ℝ}
    (h : ∀ x, c ≤ Real.exp (-ξ * f x)) (p : Space d × Space d) : ENNReal.ofReal c * X p ≤ discMet ξ f X p := by
  rw [discMet, hX.weylMet_apply (continuous_wt hf) fun _ => Real.exp_pos _]
  refine le_weyl fun P a b hP hL ha hb => ?_
  refine le_trans (mul_le_mul' le_rfl ?_) (le_arcIntegral hP hL fun t _ => h (P t))
  have h1 := X.le_len P hP.1
  rwa [ha, hb] at h1

theorem len_ne_top_of_disc {ξ : ℝ} {f : Space d → ℝ} (hf : IsBump f) {X : ExtMetric (Space d)} (hX : IsLocallyRegular X) {P : ℝ → Space d}
    {a b : ℝ} (h : (discMet ξ f X).len P a b ≠ ∞) : X.len P a b ≠ ∞ := by
  obtain ⟨c, hc, hw⟩ := exists_wt_lower ξ hf
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  have h1 : LipschitzOnWith c.toNNReal⁻¹ (fun z : (discMet ξ f X).Space => X.pt ((discMet ξ f X).val z)) univ := fun z _ z' _ => by
    change X (z, z') ≤ _ * discMet ξ f X (z, z')
    have h2 := le_disc (ξ := ξ) hf hX hw (z, z')
    have h3 : ((c.toNNReal⁻¹ : ℝ≥0) : ℝ≥0∞) = (ENNReal.ofReal c)⁻¹ := ENNReal.coe_inv (Real.toNNReal_pos.2 hc).ne'
    rw [h3, mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h2
  have h2 := h1.comp_eVariationOn_le (g := (discMet ξ f X).pt ∘ P) (s := Icc a b) (fun _ _ => mem_univ _)
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top h) h2

/-! ### Unit paths -/

namespace UnitPath

variable {ξ : ℝ} {f : Space d → ℝ} {D : ExtMetric (Space d)} {P : ℝ → Space d} {α β : ℝ}

theorem sub (h : UnitPath ξ f D P α β) {s t : ℝ} (h1 : α ≤ s) (h2 : s ≤ t) (h3 : t ≤ β) : UnitPath ξ f D P s t :=
  ⟨isCurve_sub h.curve h1 h2 h3, fun _ _ h4 h5 h6 => h.unit _ _ (h1.trans h4) h5 (h6.trans h3)⟩

theorem reverse (h : UnitPath ξ f D P α β) : UnitPath ξ f D (fun s => P (α + β - s)) α β :=
  ⟨isCurve_reverse h.curve, fun r r' h1 h2 h3 => by
    rw [len_reverse' _ _ _ h2, h.unit _ _ (by linarith) (by linarith) (by linarith)]; congr 1; ring⟩

theorem len_ne_top (h : UnitPath ξ f D P α β) (hf : IsBump f) (hD : IsLocallyRegular D) : D.len P α β ≠ ∞ :=
  len_ne_top_of_disc (ξ := ξ) hf hD (by rw [h.unit α β le_rfl h.curve.1 le_rfl]; exact ENNReal.ofReal_ne_top)

/-- A weight `≥ c`: the duration is at least `c` times the length. -/
theorem le_duration (h : UnitPath ξ f D P α β) (hf : IsBump f) (hD : IsLocallyRegular D) {c : ℝ}
    (hc : ∀ t ∈ Icc α β, c ≤ Real.exp (-ξ * f (P t))) : ENNReal.ofReal c * D.len P α β ≤ ENNReal.ofReal (β - α) := by
  rw [← h.unit α β le_rfl h.curve.1 le_rfl, disc_len (ξ := ξ) hf hD h.curve (h.len_ne_top hf hD)]
  exact le_arcIntegral _ _ hc

/-- Where `f = 0` the duration is the length. -/
theorem len_eq (h : UnitPath ξ f D P α β) (hf : IsBump f) (hD : IsLocallyRegular D) (h0 : ∀ t ∈ Icc α β, f (P t) = 0) :
    D.len P α β = ENNReal.ofReal (β - α) := by
  have h1 : ∀ t ∈ Icc α β, Real.exp (-ξ * f (P t)) = 1 := fun t ht => by rw [h0 t ht]; simp
  refine le_antisymm (by simpa using h.le_duration hf hD (c := 1) fun t ht => (h1 t ht).ge) ?_
  rw [← h.unit α β le_rfl h.curve.1 le_rfl, disc_len (ξ := ξ) hf hD h.curve (h.len_ne_top hf hD)]
  simpa using arcIntegral_le (w := fun x => Real.exp (-ξ * f x)) h.curve (h.len_ne_top hf hD) (c := 1) fun t ht => (h1 t ht).le

theorem continuousOn (h : UnitPath ξ f D P α β) (hD : IsLocallyRegular D) : ContinuousOn P (Icc α β) := isCurve_continuousOn hD h.curve

end UnitPath

/-- An admissible path is a unit path as long as it is in `C_16 \ C°_1`. -/
theorem unitPath_of_admissible {ξ : ℝ} {f : Space d → ℝ} {D : ExtMetric (Space d)} {P : ℝ → Space d} {T s s' : ℝ} (h : IsAdmissible ξ f D P T)
    (h0 : 0 ≤ s) (h1 : s ≤ s') (h2 : s' ≤ T) (hm : MapsTo P (Icc s s') (cbox 0 16 \ obox 0 1)) : UnitPath ξ f D P s s' :=
  ⟨(h.param s s' h0 h1 h2 hm).1, fun r r' h3 h4 h5 =>
    (h.param r r' (h0.trans h3) h4 (h5.trans h2) (hm.mono_left (Icc_subset_Icc h3 h5))).2⟩

theorem ringR_sub : (ringR : Set (Space d)) ⊆ cbox 0 16 \ obox 0 1 :=
  fun _ hx => ⟨cbox_le hx.1 (by norm_num), fun h => hx.2 (obox_mono (by norm_num) h)⟩

/-! ### First and last times -/

theorem exists_first {P : ℝ → Space d} {a b : ℝ} (hP : ContinuousOn P (Icc a b)) {C : Set (Space d)} (hC : IsClosed C)
    (h : ∃ s ∈ Icc a b, P s ∈ C) : ∃ s ∈ Icc a b, P s ∈ C ∧ ∀ t ∈ Ico a s, P t ∉ C := by
  have hK : IsCompact (Icc a b ∩ P ⁻¹' C) := isCompact_Icc.of_isClosed_subset (hP.preimage_isClosed_of_isClosed isClosed_Icc hC) inter_subset_left
  obtain ⟨s, hs⟩ := hK.exists_isLeast (let ⟨s, h1, h2⟩ := h; ⟨s, h1, h2⟩)
  exact ⟨s, hs.1.1, hs.1.2, fun t ht h' => absurd (hs.2 ⟨⟨ht.1, ht.2.le.trans hs.1.1.2⟩, h'⟩) (not_le.2 ht.2)⟩

theorem exists_last {P : ℝ → Space d} {a b : ℝ} (hP : ContinuousOn P (Icc a b)) {C : Set (Space d)} (hC : IsClosed C)
    (h : ∃ s ∈ Icc a b, P s ∈ C) : ∃ s ∈ Icc a b, P s ∈ C ∧ ∀ t ∈ Ioc s b, P t ∉ C := by
  have hK : IsCompact (Icc a b ∩ P ⁻¹' C) := isCompact_Icc.of_isClosed_subset (hP.preimage_isClosed_of_isClosed isClosed_Icc hC) inter_subset_left
  obtain ⟨s, hs⟩ := hK.exists_isGreatest (let ⟨s, h1, h2⟩ := h; ⟨s, h1, h2⟩)
  exact ⟨s, hs.1.1, hs.1.2, fun t ht h' => absurd (hs.2 ⟨⟨hs.1.1.1.trans ht.1.le, ht.2⟩, h'⟩) (not_le.2 ht.1)⟩

/-- If `P` is in the closed set `C` on `(a,b)` and `a < b`, then on `[a,b]`. -/
theorem mapsTo_Icc_of_Ioo {P : ℝ → Space d} {a b : ℝ} (hab : a < b) (hP : ContinuousOn P (Icc a b)) {C : Set (Space d)} (hC : IsClosed C)
    (h : ∀ t ∈ Ioo a b, P t ∈ C) : MapsTo P (Icc a b) C := by
  have h1 : IsClosed (Icc a b ∩ P ⁻¹' C) := hP.preimage_isClosed_of_isClosed isClosed_Icc hC
  have h2 : closure (Ioo a b) ⊆ Icc a b ∩ P ⁻¹' C := h1.closure_subset_iff.2 fun t ht => ⟨Ioo_subset_Icc_self ht, h t ht⟩
  rw [closure_Ioo hab.ne] at h2
  exact fun t ht => (h2 ht).2

end NonposCharge.Proofs.Bind
