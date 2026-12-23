import NonposCharge.Proofs.S11BindContact
import NonposCharge.Proofs.S11BindConst

/-!
# `prop:binding`: Step 4 (iv), the number `M` (`Step06`)

`Link` says that two points are connected in `𝐑` with `E_f`-cost at most `λ a + μ B`, for all weights of the given form. Arcs and tubes cost only `λ`, the mark `i` costs `μ e_i`.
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

/-- A `D`-path is an `E`-path which is not longer, if `E ≤ D`. -/
theorem isCurve_of_le {D E : ExtMetric (Space d)} (h : ∀ p, E p ≤ D p) {P : ℝ → Space d} {a b : ℝ} (hP : D.IsCurve P a b) :
    E.IsCurve P a b ∧ E.len P a b ≤ D.len P a b := by
  have h1 : LipschitzOnWith 1 (fun z : D.Space => E.pt (D.val z)) univ := fun z _ z' _ => by
    change E (z, z') ≤ _ * D (z, z')
    rw [ENNReal.coe_one, one_mul]; exact h _
  refine ⟨⟨hP.1, (h1.continuousOn).comp hP.2 fun _ _ => mem_univ _⟩, ?_⟩
  have h2 := h1.comp_eVariationOn_le (g := D.pt ∘ P) (s := Icc a b) fun _ _ => mem_univ _
  rw [ENNReal.coe_one, one_mul] at h2
  exact h2

/-- connection with cost `λ a + μ B` for all weights -/
def Link (E : ExtMetric (Space d)) (K₀ J₀ : Set (Space d)) (a B : ℝ) (x y : Space d) : Prop :=
  ∀ (ξ : ℝ) (f : Space d → ℝ) (lam mu ρ : ℝ), 0 < lam → lam ≤ mu → IsWeight ξ f lam mu ρ K₀ J₀ →
    intDist (discMet ξ f E) ringR x y ≤ ENNReal.ofReal (lam * a + mu * B)

namespace Link

variable {E : ExtMetric (Space d)} {K₀ J₀ : Set (Space d)} {a B a' B' : ℝ} {x y z : Space d}

theorem symm (h : Link E K₀ J₀ a B x y) : Link E K₀ J₀ a B y x := fun ξ f lam mu ρ h1 h2 h3 => by
  rw [intDist_comm]; exact h ξ f lam mu ρ h1 h2 h3

theorem mono (h : Link E K₀ J₀ a B x y) (ha : a ≤ a') (hB : B ≤ B') : Link E K₀ J₀ a' B' x y := fun ξ f lam mu ρ h1 h2 h3 =>
  (h ξ f lam mu ρ h1 h2 h3).trans (ENNReal.ofReal_le_ofReal (add_le_add (mul_le_mul_of_nonneg_left ha h1.le) (mul_le_mul_of_nonneg_left hB (h1.le.trans h2))))

theorem trans (h : Link E K₀ J₀ a B x y) (h' : Link E K₀ J₀ a' B' y z) (ha : 0 ≤ a) (hB : 0 ≤ B) (ha' : 0 ≤ a') (hB' : 0 ≤ B') :
    Link E K₀ J₀ (a + a') (B + B') x z := fun ξ f lam mu ρ h1 h2 h3 => by
  have hmu := h1.le.trans h2
  refine (intDist_triangle _ _ _ y _).trans ((add_le_add (h ξ f lam mu ρ h1 h2 h3) (h' ξ f lam mu ρ h1 h2 h3)).trans_eq ?_)
  rw [← ENNReal.ofReal_add (add_nonneg (mul_nonneg h1.le ha) (mul_nonneg hmu hB)) (add_nonneg (mul_nonneg h1.le ha') (mul_nonneg hmu hB'))]
  congr 1; ring

/-- inside of `𝖪`: cost `λ E(x,y;O)` -/
theorem of_core (hE : IsLocallyRegular E) {O : Set (Space d)} (hO : O ⊆ K₀) (hR : O ⊆ ringR) (_ha : 0 ≤ a) (h : intDist E O x y ≤ ENNReal.ofReal a) :
    Link E K₀ J₀ a 0 x y := fun ξ f lam mu ρ h1 h2 h3 => by
  refine (intDist_disc_le h3.bump hE hR h1 (fun x hx => (h3.on_core x (hO hx)).le) x y).trans ?_
  rw [mul_zero, add_zero, ENNReal.ofReal_mul h1.le]
  exact mul_le_mul' le_rfl h

/-- on a mark: cost `μ E(x,y;O)` -/
theorem of_mark (hE : IsLocallyRegular E) {O : Set (Space d)} (hO : O ⊆ J₀) (hR : O ⊆ ringR) (_hB : 0 ≤ B) (h : intDist E O x y ≤ ENNReal.ofReal B) :
    Link E K₀ J₀ 0 B x y := fun ξ f lam mu ρ h1 h2 h3 => by
  refine (intDist_disc_le h3.bump hE hR (h1.trans_le h2) (fun x hx => h3.on_mark x (hO hx)) x y).trans ?_
  rw [mul_zero, zero_add, ENNReal.ofReal_mul (h1.le.trans h2)]
  exact mul_le_mul' le_rfl h

end Link

/-! ### Open tubes -/

/-- the open tube of radius `h` around `K` -/
def tube (K : Set (Space d)) (h : ℝ) : Set (Space d) := {x | ∃ y ∈ K, x ∈ obox y h}

theorem isOpen_tube (K : Set (Space d)) (h : ℝ) : IsOpen (tube K h) := by
  have : tube K h = ⋃ y ∈ K, obox y h := by ext x; simp [tube]
  rw [this]; exact isOpen_biUnion fun y _ => isOpen_obox y h

theorem isConnected_tube {K : Set (Space d)} (hK : IsConnected K) {h : ℝ} (hh : 0 < h) : IsConnected (tube K h) := by
  have h1 : tube K h = (fun p : Space d × Space d => p.1 + p.2) '' (K ×ˢ obox 0 h) := by
    ext x
    constructor
    · rintro ⟨y, hy, h⟩
      exact ⟨(y, x - y), ⟨hy, fun i => by simpa using h i⟩, by simp⟩
    · rintro ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩
      exact ⟨y, hy, fun i => by simpa using hz i⟩
  rw [h1]
  exact (hK.prod ⟨⟨0, HigherDimLFPP.DGZ.mem_obox_self _ hh⟩, (HigherDimLFPP.DGZ.convex_obox _ _).isPreconnected⟩).image _ continuous_add.continuousOn

theorem sub_tube {K : Set (Space d)} {h : ℝ} (hh : 0 < h) : K ⊆ tube K h := fun x hx => ⟨x, hx, HigherDimLFPP.DGZ.mem_obox_self _ hh⟩

theorem tube_sub (K : Set (Space d)) (h : ℝ) : tube K h ⊆ supNhd K h := fun _ ⟨y, hy, hx⟩ => ⟨y, hy, HigherDimLFPP.DGZ.obox_subset_cbox _ _ hx⟩

/-! ### Finite points on a path near its endpoints -/

theorem exists_small_box {O : Set (Space d)} (hO : IsOpen O) {x y : Space d} (hx : x ∈ O) (hxy : y ≠ x) : ∃ δ : ℝ, 0 < δ ∧ cbox x δ ⊆ O ∧ y ∉ obox x δ := by
  obtain ⟨δ₁, h1, h2⟩ := exists_notMem_obox (Ne.symm hxy)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO x hx
  refine ⟨min δ₁ (ε / (2 * (d + 1))), lt_min h1 (by positivity), fun z hz => hb ?_, fun h => h2 (obox_mono (min_le_left _ _) h)⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have h3 := norm_sub_le_of_forall_abs_le (x := z) (y := x) (cbox_le hz (min_le_right _ _))
  have h4 : Real.sqrt d ≤ d + 1 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]⟩
  have h5 : (d + 1 : ℝ) * (ε / (2 * (d + 1))) = ε / 2 := by field_simp
  have h6 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ ε / (2 * (d + 1 : ℝ)) by positivity)
  linarith

variable {D E : ExtMetric (Space d)} {Fin : Space d → Prop}

theorem exists_fin_start (hF : FinPts D E Fin) {X : ExtMetric (Space d)} (hX : X = D ∨ X = E) (hXr : IsLocallyRegular X) {Q : ℝ → Space d} {a b : ℝ}
    (hQ : X.IsCurve Q a b) (hl : X.len Q a b < ∞) (hA : MapsTo Q (Icc a b) annA) (hne : Q b ≠ Q a) {O : Set (Space d)} (hO : IsOpen O) (ha : Q a ∈ O) :
    ∃ s ∈ Icc a b, Q s ∈ O ∧ Fin (Q s) := by
  obtain ⟨δ, hδ, h1, h2⟩ := exists_small_box hO ha hne
  obtain ⟨t, ht, hm, hs⟩ := exists_exit hQ.1 (isCurve_continuousOn hXr hQ) (self_mem_cbox _ hδ.le) h2
  obtain ⟨s, hs', hfin⟩ := hF.path X hX Q a t (isCurve_sub hQ le_rfl ht.1 ht.2) ((len_mono X Q le_rfl ht.2).trans_lt hl) (hA.mono_left (Icc_subset_Icc le_rfl ht.2))
    ⟨t, right_mem_Icc.2 ht.1, fun h => hs.2 (h ▸ HigherDimLFPP.DGZ.mem_obox_self _ hδ)⟩
  exact ⟨s, ⟨hs'.1, hs'.2.trans ht.2⟩, h1 (hm hs'), hfin⟩

theorem exists_fin_end (hF : FinPts D E Fin) {X : ExtMetric (Space d)} (hX : X = D ∨ X = E) (hXr : IsLocallyRegular X) {Q : ℝ → Space d} {a b : ℝ}
    (hQ : X.IsCurve Q a b) (hl : X.len Q a b < ∞) (hA : MapsTo Q (Icc a b) annA) (hne : Q a ≠ Q b) {O : Set (Space d)} (hO : IsOpen O) (hb : Q b ∈ O) :
    ∃ s ∈ Icc a b, Q s ∈ O ∧ Fin (Q s) := by
  obtain ⟨δ, hδ, h1, h2⟩ := exists_small_box hO hb hne
  obtain ⟨t, ht, hm, hs⟩ := exists_exit_rev hQ.1 (isCurve_continuousOn hXr hQ) (self_mem_cbox _ hδ.le) h2
  obtain ⟨s, hs', hfin⟩ := hF.path X hX Q t b (isCurve_sub hQ ht.1 ht.2 le_rfl) ((len_mono X Q ht.1 le_rfl).trans_lt hl) (hA.mono_left (Icc_subset_Icc ht.1 le_rfl))
    ⟨b, right_mem_Icc.2 ht.2, fun h => hs.2 (h ▸ HigherDimLFPP.DGZ.mem_obox_self _ hδ)⟩
  exact ⟨s, ⟨ht.1.trans hs'.1, hs'.2⟩, h1 (hm hs'), hfin⟩

/-- A bound for finitely many numbers. -/
theorem exists_unif {ι : Type*} (s : Finset ι) {Pr : ι → ℝ → Prop} (hm : ∀ i a a', a ≤ a' → Pr i a → Pr i a') (h : ∀ i ∈ s, ∃ a, 0 ≤ a ∧ Pr i a) :
    ∃ a, 0 ≤ a ∧ ∀ i ∈ s, Pr i a := by
  classical
  choose! g hg0 hg using h
  exact ⟨∑ i ∈ s, g i, Finset.sum_nonneg hg0, fun i hi => hm i _ _ (Finset.single_le_sum hg0 hi) (hg i hi)⟩

/-- `e_i^*` as a number -/
def Skel.e (E : ExtMetric (Space d)) (S : Skel d) (i : ℕ) : ℝ := (E.len (S.J i) (S.a i) (S.b i)).toReal

theorem Skel.e_nonneg (E : ExtMetric (Space d)) (S : Skel d) (i : ℕ) : 0 ≤ S.e E i := ENNReal.toReal_nonneg

/-- The finite points at one cell. -/
theorem exists_hubs (hD : IsLocallyRegular D) (hE : IsLocallyRegular E) (hF : FinPts D E Fin) {S : Skel d} (hS : IsSkel D E S) (hNc : D.IsCurve S.N 0 S.lN)
    (hNl : D.len S.N 0 S.lN < ∞) {h : ℝ} (hh : 0 < h) (hann : S.core h ∪ S.marks ⊆ annA) {i : ℕ} (hi : i ∈ Finset.Ioo 0 S.n) :
    ∃ p q w u : Space d, (p ∈ S.mark i ∧ p ∈ tube (S.c₁ i).all h ∧ Fin p) ∧ (q ∈ S.mark i ∧ q ∈ tube (S.c₂ i).all h ∧ Fin q) ∧
      (w ∈ S.arc (i - 1) ∧ w ∈ tube (S.c₁ i).all h ∧ Fin w) ∧ (u ∈ S.arc i ∧ u ∈ tube (S.c₂ i).all h ∧ Fin u) := by
  obtain ⟨h0, hn⟩ := Finset.mem_Ioo.1 hi
  have hC := hS.cells
  have hf := hS.fill i hi
  have hJa : S.J i (S.a i) ∈ (S.c₁ i).all := Or.inr (hf.conn₁.box (self_mem_cbox _ (by linarith [hf.kappa])))
  have hJb : S.J i (S.b i) ∈ (S.c₂ i).all := Or.inr (hf.conn₂.box (self_mem_cbox _ (by linarith [hf.kappa])))
  have hJA : MapsTo (S.J i) (Icc (S.a i) (S.b i)) annA := fun s hs => hann (Or.inr (mem_iUnion₂.2 ⟨i, hi, s, hs, rfl⟩))
  have harc : ∀ k < S.n, S.rp k < S.rm (k + 1) ∧ D.IsCurve S.N (S.rp k) (S.rm (k + 1)) ∧ D.len S.N (S.rp k) (S.rm (k + 1)) < ∞ ∧
      MapsTo S.N (Icc (S.rp k) (S.rm (k + 1))) annA ∧ S.N (S.rp k) ≠ S.N (S.rm (k + 1)) := fun k hk => by
    have h1 := hC.rp_lt_rm (Nat.lt_succ_self k) hk
    have h2 := hC.rp_nonneg hk
    have h3 := hC.rm_le (Nat.succ_pos k) hk
    refine ⟨h1, isCurve_sub hNc h2 h1.le h3, (len_mono D S.N h2 h3).trans_lt hNl, fun s hs => hann (Or.inl (Or.inl (mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk, s, hs, rfl⟩))), fun h' => ?_⟩
    exact h1.ne (hC.inj ⟨h2, h1.le.trans h3⟩ ⟨h2.trans h1.le, h3⟩ h')
  obtain ⟨s₁, hs₁, g1, g2⟩ := exists_fin_start hF (Or.inr rfl) hE hf.curve hf.len_fin hJA hf.ne.symm (isOpen_tube _ h) (sub_tube hh hJa)
  obtain ⟨s₂, hs₂, g3, g4⟩ := exists_fin_end hF (Or.inr rfl) hE hf.curve hf.len_fin hJA hf.ne (isOpen_tube _ h) (sub_tube hh hJb)
  obtain ⟨k1, k2, k3, k4, k5⟩ := harc (i - 1) (by omega)
  obtain ⟨m1, m2, m3, m4, m5⟩ := harc i hn
  rw [show i - 1 + 1 = i by omega] at k1 k2 k3 k4 k5
  obtain ⟨s₃, hs₃, g5, g6⟩ := exists_fin_end hF (Or.inl rfl) hD k2 k3 k4 k5 (isOpen_tube _ h) (sub_tube hh (hf.conn₁.outer_sub hf.conn₁.start_mem))
  obtain ⟨s₄, hs₄, g7, g8⟩ := exists_fin_start hF (Or.inl rfl) hD m2 m3 m4 m5.symm (isOpen_tube _ h) (sub_tube hh (hf.conn₂.outer_sub hf.conn₂.start_mem))
  refine ⟨_, _, _, _, ⟨⟨s₁, hs₁, rfl⟩, g1, g2⟩, ⟨⟨s₂, hs₂, rfl⟩, g3, g4⟩, ⟨⟨s₃, ?_, rfl⟩, g5, g6⟩, ⟨⟨s₄, hs₄, rfl⟩, g7, g8⟩⟩
  rw [show i - 1 + 1 = i by omega]; exact hs₃

end NonposCharge.Proofs.Bind
