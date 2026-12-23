import NonposCharge.Proofs.S11CntB
import NonposCharge.Proofs.S11ConReg

/-!
# Proposition 11.17 (`prop:count`), part A3: paths described by internal distances in `𝐀` at rational times

`adm_iff`, `ilc_iff`: a continuous path is admissible (belongs to `𝒦(X,A_P)`) if and only if countably many conditions on internal distances in `𝐀` hold.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Cnt
open NonposCharge.Proofs.Sys NonposCharge.Proofs.Den NonposCharge.Proofs.Con

variable {d : ℕ}

/-! ### Density of rational times -/

theorem dense_pair {s s' : ℝ} (h : s < s') {Z : Set (ℝ × ℝ)} (hZ : IsClosed Z) (hr : ∀ r r' : ℚ, s < r → (r : ℝ) < r' → (r' : ℝ) < s' → ((r : ℝ), (r' : ℝ)) ∈ Z)
    {u v : ℝ} (hu : s ≤ u) (huv : u ≤ v) (hv : v ≤ s') : (u, v) ∈ Z := by
  let O : Set (ℝ × ℝ) := {q | s < q.1 ∧ q.1 < q.2 ∧ q.2 < s'}
  have hO : IsOpen O := (isOpen_lt continuous_const continuous_fst).and ((isOpen_lt continuous_fst continuous_snd).and (isOpen_lt continuous_snd continuous_const))
  have hd : Dense (range (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ))) := (Rat.denseRange_cast.prodMap Rat.denseRange_cast)
  have h1 : O ⊆ Z := by
    refine (hd.open_subset_closure_inter hO).trans (closure_minimal ?_ hZ)
    rintro _ ⟨h2, ⟨r, r'⟩, rfl⟩
    exact hr r r' h2.1 h2.2.1 h2.2.2
  have h0 : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩
  have h3 := map_mem_closure (f := fun t : ℝ => (u + t * ((2 * s + s') / 3 - u), v + t * ((s + 2 * s') / 3 - v))) (by fun_prop) h0 (t := O) fun t ht => by
    obtain ⟨h4, h5⟩ := ht
    refine ⟨?_, ?_, ?_⟩ <;> simp only <;> nlinarith
  have h4 := (closure_minimal h1 hZ) h3
  simpa using h4

theorem dense_one {s s' : ℝ} (h : s < s') {Z : Set ℝ} (hZ : IsClosed Z) (hr : ∀ r : ℚ, s < r → (r : ℝ) < s' → (r : ℝ) ∈ Z) {u : ℝ} (hu : u ∈ Icc s s') : u ∈ Z := by
  have h1 : Ioo s s' ⊆ Z := by
    refine (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo).trans (closure_minimal ?_ hZ)
    rintro _ ⟨h2, r, rfl⟩
    exact hr r h2.1 h2.2
  have h2 := closure_minimal h1 hZ
  rw [closure_Ioo h.ne] at h2
  exact h2 hu

/-! ### One metric and one path -/

/-- `X(P(u),P(v);𝐀)`. -/
def iA (X : ExtMetric (Space d)) (P : ℝ → Space d) (u v : ℝ) : ℝ≥0∞ := intDist X annA (P u) (P v)

theorem isClosed_iA (hd : 2 ≤ d) {X : ExtMetric (Space d)} (hX : IsLocallyRegular X) (P : C(ℝ, Space d)) : IsClosed {q : ℝ × ℝ | iA X P q.1 q.2 ≤ ENNReal.ofReal (q.2 - q.1)} := by
  have h := lscA (T := Unit) (D := fun _ => X) hd (fun _ => hX) continuous_const (ξ := 0) le_rfl (g := fun _ => 0) continuous_const (Cor.isCompact_annA (d := d)).isClosed subset_rfl
  have e : tiltMet 0 ((0 : C(Space d, ℝ)) : Space d → ℝ) X = X := tilt_zero 0 hX
  simp only [e] at h
  exact isClosed_lsc_le (h.comp (g := fun q : ℝ × ℝ => ((), P q.1, P q.2)) (by fun_prop)) (ENNReal.continuous_ofReal.comp (by fun_prop))

theorem iA_le_len {X : ExtMetric (Space d)} {P : ℝ → Space d} {a b u v : ℝ} (hP : X.IsCurve P a b) (hm : MapsTo P (Icc a b) annA) (h1 : a ≤ u) (h2 : u ≤ v) (h3 : v ≤ b) :
    iA X P u v ≤ X.len P u v := intDist_le_len (Bind.isCurve_sub hP h1 h2 h3) (hm.mono_left (Icc_subset_Icc h1 h3))

theorem le_iA (X : ExtMetric (Space d)) (P : ℝ → Space d) (u v : ℝ) : X (P u, P v) ≤ iA X P u v :=
  edist_le_internalEDist (X.pt '' annA) (X.pt (P u)) (X.pt (P v))

/-- A path with `X(P(u),P(v);𝐀) ≤ v - u` is an `X`-path run with speed at most `1`. -/
theorem curve_of_iA {X : ExtMetric (Space d)} {P : ℝ → Space d} {a b : ℝ} (hab : a ≤ b) (h : ∀ u v, a ≤ u → u ≤ v → v ≤ b → iA X P u v ≤ ENNReal.ofReal (v - u)) :
    X.IsCurve P a b ∧ ∀ u v, a ≤ u → u ≤ v → v ≤ b → X.len P u v ≤ ENNReal.ofReal (v - u) := by
  have h1 : LipschitzOnWith 1 (X.pt ∘ P) (Icc a b) := lip_iff.2 fun s hs s' hs' => by
    rcases le_total s s' with h2 | h2
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h2)]; exact (le_iA X P s s').trans (h _ _ hs.1 h2 hs'.2)
    · rw [X.comm, abs_of_nonneg (sub_nonneg.2 h2)]; exact (le_iA X P s' s).trans (h _ _ hs'.1 h2 hs.2)
  exact ⟨⟨hab, h1.continuousOn⟩, fun u v h2 h3 h4 => len_le_of_lip (h1.mono (Icc_subset_Icc h2 h4))⟩

theorem len_le_sup (X : ExtMetric (Space d)) (P : ℝ → Space d) (a b : ℝ) : X.len P a b ≤ partitionSup (iA X P) a b := by
  have h : X.len P a b = partitionSup (fun u v => X (P u, P v)) a b := (curveLengthWith_edist (X.pt ∘ P) a b).symm
  rw [h]
  exact partitionSup_mono fun u v _ _ _ => le_iA X P u v

theorem sup_le_len {X : ExtMetric (Space d)} {P : ℝ → Space d} {a b : ℝ} (hP : X.IsCurve P a b) (hm : MapsTo P (Icc a b) annA) : partitionSup (iA X P) a b ≤ X.len P a b := by
  have h : X.len P a b = partitionSup (fun u v => X.len P u v) a b := by
    refine le_antisymm (le_partitionSup_single (g := fun u v => X.len P u v) hP.1) (partitionSup_le fun p => ?_)
    have h1 := sum_curveLengthWith_le (δ := fun x y => edist x y) (P := X.pt ∘ P) (u := fun i => p.t (min i p.n))
      (fun i j hij => p.mono (mem_Iic.2 (min_le_right _ _)) (mem_Iic.2 (min_le_right _ _)) (min_le_min_right _ hij)) p.n
    simp only [Nat.zero_min, min_self, p.zero, p.last, curveLengthWith_edist] at h1
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)) h1
    have hi' := Finset.mem_range.1 hi
    rw [min_eq_left hi'.le, min_eq_left (Nat.succ_le_of_lt hi')]; rfl
  rw [h]
  exact partitionSup_mono fun u v h1 h2 h3 => iA_le_len hP hm h1 h2 h3

/-! ### Admissible paths -/

theorem shell_sub_annA : (cbox 0 16 \ obox 0 1 : Set (Space d)) ⊆ annA := fun _ hx => ⟨hx.1, fun h => hx.2 (obox_mono (by norm_num) h)⟩

/-- The condition on the parametrization, for rational times. `Y = X_f`. -/
def ParB (Y : ExtMetric (Space d)) (P : ℝ → Space d) (T : ℝ) : Prop :=
  ∀ r r' : ℚ, (0 : ℝ) ≤ r → (r : ℝ) ≤ r' → (r' : ℝ) ≤ T → (∀ s ∈ Icc (r : ℝ) r', P s ∈ (cbox 0 16 \ obox 0 1 : Set (Space d))) →
    iA Y P r r' ≤ ENNReal.ofReal (r' - r) ∧ ENNReal.ofReal (r' - r) ≤ partitionSup (iA Y P) r r'

theorem disc_regular {ξ : ℝ} {f : Space d → ℝ} (hf : NonposCharge.IsBump f) {X : ExtMetric (Space d)} (hX : IsLocallyRegular X) : IsLocallyRegular (discMet ξ f X) :=
  weylMet_isLocallyRegular hX (Bind.continuous_wt hf) fun _ => Real.exp_pos _

theorem adm_iff (hd : 2 ≤ d) {ξ : ℝ} {f : Space d → ℝ} (hf : NonposCharge.IsBump f) {X : ExtMetric (Space d)} (hX : IsLocallyRegular X) (P : C(ℝ, Space d)) (T : ℝ) :
    IsAdmissible ξ f X P T ↔ (P 0 ∉ cbox (0 : Space d) 8 ∧ P T ∉ cbox (0 : Space d) 8 ∧ (∃ s, 0 ≤ s ∧ s ≤ T ∧ P s ∈ cbox (0 : Space d) 6.5)) ∧ ParB (discMet ξ f X) P T := by
  have hw := Bind.continuous_wt (ξ := ξ) hf
  have hY := disc_regular (ξ := ξ) hf hX
  constructor
  · intro h
    obtain ⟨s, hs, hs'⟩ := h.meets
    refine ⟨⟨h.start, h.stop, s, hs.1, hs.2, hs'⟩, fun r r' h0 h1 h2 hm => ?_⟩
    obtain ⟨hc, hl⟩ := h.param r r' h0 h1 h2 hm
    have hLX : X.len P r r' ≠ ∞ := Bind.len_ne_top_of_disc (ξ := ξ) hf hX (by rw [hl]; exact ENNReal.ofReal_ne_top)
    have hc' : (discMet ξ f X).IsCurve P r r' := ((weylMet_curve_iff hX hw (fun _ => Real.exp_pos _) P r r').2 ⟨hc, hLX⟩).1
    have hm' : MapsTo P (Icc (r : ℝ) r') annA := fun s hs => shell_sub_annA (hm s hs)
    exact ⟨hl ▸ iA_le_len hc' hm' le_rfl h1 le_rfl, hl ▸ len_le_sup _ _ _ _⟩
  · rintro ⟨⟨h1, h2, s, h3, h4, h5⟩, hp⟩
    refine ⟨P.continuous.continuousOn, h1, h2, ⟨s, ⟨h3, h4⟩, h5⟩, fun s s' h0 hss hT hm => ?_⟩
    rcases eq_or_lt_of_le hss with rfl | hlt
    · refine ⟨⟨le_rfl, by simp⟩, ?_⟩
      rw [ExtMetric.len_self, sub_self, ENNReal.ofReal_zero]
    have hm' : MapsTo P (Icc s s') annA := fun u hu => shell_sub_annA (hm hu)
    have key : ∀ r r' : ℚ, s < r → (r : ℝ) < r' → (r' : ℝ) < s' → iA (discMet ξ f X) P r r' ≤ ENNReal.ofReal (r' - r) ∧
        ENNReal.ofReal (r' - r) ≤ partitionSup (iA (discMet ξ f X) P) r r' := fun r r' e1 e2 e3 =>
      hp r r' (h0.trans e1.le) e2.le (e3.le.trans hT) fun u hu => hm ⟨e1.le.trans hu.1, hu.2.trans e3.le⟩
    obtain ⟨hc, hl⟩ := curve_of_iA (X := discMet ξ f X) (P := P) hss fun u v hu huv hv =>
      dense_pair hlt (isClosed_iA hd hY P) (fun r r' e1 e2 e3 => (key r r' e1 e2 e3).1) hu huv hv
    have hle := hl s s' le_rfl hss le_rfl
    refine ⟨((weylMet_curve_iff hX hw (fun _ => Real.exp_pos _) P s s').1 ⟨hc, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle⟩).1, hle.antisymm ?_⟩
    refine dense_pair hlt (Z := {q | ENNReal.ofReal (q.2 - q.1) ≤ (discMet ξ f X).len P s s'}) (isClosed_le (ENNReal.continuous_ofReal.comp (by fun_prop)) continuous_const)
      (fun r r' e1 e2 e3 => ?_) le_rfl hss le_rfl
    refine (key r r' e1 e2 e3).2.trans ((sup_le_len (Bind.isCurve_sub hc e1.le e2.le e3.le) (hm'.mono_left (Icc_subset_Icc e1.le e3.le))).trans ?_)
    exact Bind.len_mono _ _ e1.le e3.le

/-- The class `𝒦(X,A_P)`, for rational times. -/
def IlcB (X : ExtMetric (Space d)) (AP T : ℝ) (P : ℝ → Space d) : Prop :=
  (0 < T ∧ T ≤ AP ∧ P 0 ∈ lsph 0 5 ∧ P T ∈ lsph 0 6) ∧ (∀ r : ℚ, (0 : ℝ) ≤ r → (r : ℝ) ≤ T → P r ∈ (cbox 0 6 \ obox 0 5 : Set (Space d))) ∧
    ∀ r r' : ℚ, (0 : ℝ) ≤ r → (r : ℝ) ≤ r' → (r' : ℝ) ≤ T → iA X P r r' ≤ ENNReal.ofReal (r' - r)

theorem isClosed_shell' (a b : ℝ) : IsClosed (cbox 0 a \ obox 0 b : Set (Space d)) :=
  (HigherDimLFPP.DGZ.isClosed_cbox _ _).sdiff (HigherDimLFPP.DGZ.isOpen_obox _ _)

theorem ilc_iff (hd : 2 ≤ d) {X : ExtMetric (Space d)} (hX : IsLocallyRegular X) (AP T : ℝ) (P : C(ℝ, Space d)) : InLevelClass X AP T P ↔ IlcB X AP T P := by
  have hsub : (cbox 0 6 \ obox 0 5 : Set (Space d)) ⊆ annA := fun _ hx => ⟨fun i => (hx.1 i).trans (by norm_num), fun h => hx.2 (obox_mono (by norm_num) h)⟩
  constructor
  · intro h
    refine ⟨⟨h.pos, h.le, h.start, h.stop⟩, fun r h1 h2 => h.mapsTo ⟨h1, h2⟩, fun r r' h1 h2 h3 => ?_⟩
    exact (iA_le_len h.curve (h.mapsTo.mono_right hsub) h1 h2 h3).trans (h.len_le _ _ h1 h2 h3)
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩
    have hm : MapsTo P (Icc 0 T) (cbox 0 6 \ obox 0 5) := fun u hu =>
      dense_one h1 ((isClosed_shell' 6 5).preimage P.continuous) (fun r e1 e2 => h5 r e1.le e2.le) hu
    obtain ⟨hc, hl⟩ := curve_of_iA (X := X) (P := P) h1.le fun u v hu huv hv =>
      dense_pair h1 (isClosed_iA hd hX P) (fun r r' e1 e2 e3 => h6 r r' e1.le e2.le e3.le) hu huv hv
    exact ⟨h1, h2, hc, hm, h3, h4, hl⟩

end NonposCharge.Proofs.Cnt
