import NonposCharge.Proofs.S11BindNet

/-!
# `prop:binding`: Step 4 (iv), the number `M` (`Step06`), the chain through the cells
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

/-- `Σ_{0<i<k} e_i^*` -/
def Skel.esum (E : ExtMetric (Space d)) (S : Skel d) (k : ℕ) : ℝ := ∑ i ∈ Finset.Ioo 0 k, S.e E i

theorem Skel.esum_nonneg (E : ExtMetric (Space d)) (S : Skel d) (k : ℕ) : 0 ≤ S.esum E k := Finset.sum_nonneg fun i _ => S.e_nonneg E i

theorem Skel.esum_succ (E : ExtMetric (Space d)) (S : Skel d) {k : ℕ} (hk : 0 < k) : S.esum E (k + 1) = S.esum E k + S.e E k := by
  have h : Finset.Ioo 0 (k + 1) = insert k (Finset.Ioo 0 k) := by ext j; simp only [Finset.mem_insert, Finset.mem_Ioo]; omega
  rw [Skel.esum, h, Finset.sum_insert (by simp), add_comm]; rfl

theorem Skel.esum_mono (E : ExtMetric (Space d)) (S : Skel d) {k l : ℕ} (hkl : k ≤ l) : S.esum E k ≤ S.esum E l :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioo_subset_Ioo_right hkl) fun i _ _ => S.e_nonneg E i

/-- The basic links of the network. -/
structure Net (E : ExtMetric (Space d)) (S : Skel d) (h : ℝ) (Fin : Space d → Prop) (AL : ℝ) : Prop where
  AL_nonneg : 0 ≤ AL
  arc : ∀ k < S.n, ∀ x ∈ S.arc k, ∀ y ∈ S.arc k, Link E (S.core h) S.marks AL 0 x y
  mark : ∀ i ∈ Finset.Ioo 0 S.n, ∀ x ∈ S.mark i, ∀ y ∈ S.mark i, Link E (S.core h) S.marks 0 (S.e E i) x y
  tube₁ : ∀ i ∈ Finset.Ioo 0 S.n, ∀ x ∈ tube (S.c₁ i).all h, ∀ y ∈ tube (S.c₁ i).all h, Fin x → Fin y → ∃ a, 0 ≤ a ∧ Link E (S.core h) S.marks a 0 x y
  tube₂ : ∀ i ∈ Finset.Ioo 0 S.n, ∀ x ∈ tube (S.c₂ i).all h, ∀ y ∈ tube (S.c₂ i).all h, Fin x → Fin y → ∃ a, 0 ≤ a ∧ Link E (S.core h) S.marks a 0 x y

variable {D E : ExtMetric (Space d)} {Fin : Space d → Prop} {S : Skel d}

theorem exists_net (hE : IsLocallyRegular E) (hED : ∀ p, E p ≤ D p) (hF : FinPts D E Fin) (hS : IsSkel D E S) (hNc : D.IsCurve S.N 0 S.lN)
    (hNl : D.len S.N 0 S.lN < ∞) {h : ℝ} (hh : 0 < h) (hhϱ : h ≤ S.ϱ) : ∃ AL, Net E S h Fin AL := by
  have hsh : S.core h ∪ S.marks ⊆ cbox (0 : Space d) 6.5 \ obox 0 4.5 := fun x hx => by
    have := hS.network_shell hhϱ hx
    exact ⟨cbox_le this.1 (by norm_num), fun h' => this.2 (obox_mono (by norm_num) h')⟩
  have hR : S.core h ∪ S.marks ⊆ ringR := fun x hx => ⟨cbox_le (hsh hx).1 (by norm_num), fun h' => (hsh hx).2 (obox_mono (by norm_num) h')⟩
  have htube : ∀ i ∈ Finset.Ioo 0 S.n, ∀ (c : Conn d), IsConnected c.all → tube c.all h ⊆ S.core h → ∀ x ∈ tube c.all h, ∀ y ∈ tube c.all h, Fin x → Fin y →
      ∃ a, 0 ≤ a ∧ Link E (S.core h) S.marks a 0 x y := fun i hi c hc hsub x hx y hy hfx hfy => by
    have h1 := hF.join _ (isOpen_tube _ h) (isConnected_tube hc hh) (fun z hz => shell_sub_int (hsh (Or.inl (hsub hz)))) x hx y hy hfx hfy
    exact ⟨_, ENNReal.toReal_nonneg, Link.of_core hE hsub (fun z hz => hR (Or.inl (hsub hz))) ENNReal.toReal_nonneg (ENNReal.ofReal_toReal h1.ne).ge⟩
  refine ⟨(D.len S.N 0 S.lN).toReal, ENNReal.toReal_nonneg, ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rintro k hk _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have hsub : S.arc k ⊆ S.core h := fun z hz => Or.inl (mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk, hz⟩)
    refine Link.of_core hE hsub (fun z hz => hR (Or.inl (hsub hz))) ENNReal.toReal_nonneg ?_
    obtain ⟨g1, g2⟩ := isCurve_of_le hED hNc
    rw [ENNReal.ofReal_toReal hNl.ne]
    refine le_trans ?_ g2
    have h1 := hS.cells.rp_nonneg hk
    have h3 := hS.cells.rm_le (Nat.succ_pos k) hk
    exact (intDist_le_len_sub (isCurve_sub g1 h1 (hs.1.trans hs.2) h3) (mapsTo_image _ _) hs ht).trans (len_mono E S.N h1 h3)
  · rintro i hi _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have hsub : S.mark i ⊆ S.marks := fun z hz => mem_iUnion₂.2 ⟨i, hi, hz⟩
    refine Link.of_mark hE hsub (fun z hz => hR (Or.inr (hsub hz))) ENNReal.toReal_nonneg ?_
    rw [Skel.e, ENNReal.ofReal_toReal (hS.fill i hi).len_fin.ne]
    exact intDist_le_len_sub (hS.fill i hi).curve (mapsTo_image _ _) hs ht
  · exact htube i hi _ (hS.fill i hi).conn₁.conn fun z hz => Or.inr (mem_iUnion₂.2 ⟨i, hi, Or.inl (tube_sub _ _ hz)⟩)
  · exact htube i hi _ (hS.fill i hi).conn₂.conn fun z hz => Or.inr (mem_iUnion₂.2 ⟨i, hi, Or.inr (tube_sub _ _ hz)⟩)

/-- What the chain gives at the cell `i`. -/
structure CellLink (E : ExtMetric (Space d)) (S : Skel d) (h : ℝ) (Θ : Set (Space d)) (i : ℕ) (a : ℝ) : Prop where
  arc : ∀ z ∈ S.arc i, Link E (S.core h) S.marks a (S.esum E (i + 1)) (S.N 0) z
  mark : ∀ z ∈ S.mark i, Link E (S.core h) S.marks a (S.esum E (i + 1)) (S.N 0) z
  tube₁ : ∀ z ∈ Θ, z ∈ tube (S.c₁ i).all h → Link E (S.core h) S.marks a (S.esum E (i + 1)) (S.N 0) z
  tube₂ : ∀ z ∈ Θ, z ∈ tube (S.c₂ i).all h → Link E (S.core h) S.marks a (S.esum E (i + 1)) (S.N 0) z
  cross : ∀ x ∈ Θ, x ∈ tube (S.c₁ i).all h → ∀ y ∈ Θ, y ∈ tube (S.c₂ i).all h → Link E (S.core h) S.marks a (S.e E i) x y

theorem CellLink.mono {h : ℝ} {Θ : Set (Space d)} {i : ℕ} {a a' : ℝ} (H : CellLink E S h Θ i a) (ha : a ≤ a') : CellLink E S h Θ i a' :=
  ⟨fun z h1 => (H.arc z h1).mono ha le_rfl, fun z h1 => (H.mark z h1).mono ha le_rfl, fun z h1 h2 => (H.tube₁ z h1 h2).mono ha le_rfl,
    fun z h1 h2 => (H.tube₂ z h1 h2).mono ha le_rfl, fun x h1 h2 y h3 h4 => (H.cross x h1 h2 y h3 h4).mono ha le_rfl⟩

theorem cell_step (hD : IsLocallyRegular D) (hE : IsLocallyRegular E) (hF : FinPts D E Fin) (hS : IsSkel D E S) (hNc : D.IsCurve S.N 0 S.lN)
    (hNl : D.len S.N 0 S.lN < ∞) {h AL : ℝ} (hh : 0 < h) (hann : S.core h ∪ S.marks ⊆ annA) (hN : Net E S h Fin AL) {Θ : Set (Space d)} (hΘ : Θ.Finite)
    (hΘF : ∀ y ∈ Θ, Fin y) {i : ℕ} (hi : i ∈ Finset.Ioo 0 S.n) (hprev : ∃ a, 0 ≤ a ∧ ∀ z ∈ S.arc (i - 1), Link E (S.core h) S.marks a (S.esum E i) (S.N 0) z) :
    ∃ a, 0 ≤ a ∧ CellLink E S h Θ i a := by
  obtain ⟨a₀, ha₀, hprev⟩ := hprev
  obtain ⟨p, q, w, u, ⟨hp, hpt, hpf⟩, ⟨hq, hqt, hqf⟩, ⟨hw, hwt, hwf⟩, ⟨hu, hut, huf⟩⟩ := exists_hubs hD hE hF hS hNc hNl hh hann hi
  obtain ⟨a₁, ha₁, l₁⟩ := hN.tube₁ i hi w hwt p hpt hwf hpf
  obtain ⟨a₂, ha₂, l₂⟩ := hN.tube₂ i hi q hqt u hut hqf huf
  obtain ⟨a₃, ha₃, l₃⟩ := exists_unif hΘ.toFinset (Pr := fun y a => y ∈ tube (S.c₁ i).all h → Link E (S.core h) S.marks a 0 p y)
    (fun y a a' haa H hy => (H hy).mono haa le_rfl) fun y hy => by
      by_cases hyt : y ∈ tube (S.c₁ i).all h
      · obtain ⟨a, ha, hl⟩ := hN.tube₁ i hi p hpt y hyt hpf (hΘF y (hΘ.mem_toFinset.1 hy))
        exact ⟨a, ha, fun _ => hl⟩
      · exact ⟨0, le_rfl, fun h' => absurd h' hyt⟩
  obtain ⟨a₄, ha₄, l₄⟩ := exists_unif hΘ.toFinset (Pr := fun y a => y ∈ tube (S.c₂ i).all h → Link E (S.core h) S.marks a 0 q y)
    (fun y a a' haa H hy => (H hy).mono haa le_rfl) fun y hy => by
      by_cases hyt : y ∈ tube (S.c₂ i).all h
      · obtain ⟨a, ha, hl⟩ := hN.tube₂ i hi q hqt y hyt hqf (hΘF y (hΘ.mem_toFinset.1 hy))
        exact ⟨a, ha, fun _ => hl⟩
      · exact ⟨0, le_rfl, fun h' => absurd h' hyt⟩
  have hs := S.esum_nonneg E i
  have he := S.e_nonneg E i
  have hAL := hN.AL_nonneg
  have hsucc := S.esum_succ E (Finset.mem_Ioo.1 hi).1
  have b1 := (hprev w hw).trans l₁ ha₀ hs ha₁ le_rfl
  have b2 := fun z hz => b1.trans (hN.mark i hi p hp z hz) (by linarith) (by linarith) le_rfl he
  have b3 := (b2 q hq).trans l₂ (by linarith) (by linarith) ha₂ le_rfl
  refine ⟨a₀ + a₁ + a₂ + a₃ + a₄ + AL, by linarith, fun z hz => ?_, fun z hz => ?_, fun z hz hz' => ?_, fun z hz hz' => ?_, fun x hx hx' y hy hy' => ?_⟩
  · exact (b3.trans (hN.arc i (Finset.mem_Ioo.1 hi).2 u hu z hz) (by linarith) (by linarith) hAL le_rfl).mono (by linarith) (by linarith)
  · exact (b2 z hz).mono (by linarith) (by linarith)
  · exact (b1.trans (l₃ z (hΘ.mem_toFinset.2 hz) hz') (by linarith) (by linarith) ha₃ le_rfl).mono (by linarith) (by linarith)
  · exact ((b2 q hq).trans (l₄ z (hΘ.mem_toFinset.2 hz) hz') (by linarith) (by linarith) ha₄ le_rfl).mono (by linarith) (by linarith)
  · exact (((l₃ x (hΘ.mem_toFinset.2 hx) hx').symm.trans (hN.mark i hi p hp q hq) ha₃ le_rfl le_rfl he).trans (l₄ y (hΘ.mem_toFinset.2 hy) hy')
      (by linarith) (by linarith) ha₄ le_rfl).mono (by linarith) (by linarith)

theorem step06 : Step06 := by
  intro d hd D E hD hE hED Fin hF S hS hNc hNl R h hT Θ hΘ hΘF
  have hC := hS.cells
  have hh := hT.pos
  have hann : S.core h ∪ S.marks ⊆ annA := fun x hx => interior_subset (shell_sub_int (by
    have := hS.network_shell hT.le hx
    exact ⟨cbox_le this.1 (by norm_num), fun h' => this.2 (obox_mono (by norm_num) h')⟩))
  obtain ⟨AL, hN⟩ := exists_net hE hED hF hS hNc hNl hh hT.le
  have h0n : 0 < S.n := by have := hC.two_le; omega
  have hN0 : S.N 0 ∈ S.arc 0 := ⟨0, ⟨hC.rp_zero.le, (hC.rm_pos (Nat.succ_pos 0) h0n).le⟩, rfl⟩
  have harc0 : ∀ z ∈ S.arc 0, Link E (S.core h) S.marks AL (S.esum E 1) (S.N 0) z := fun z hz =>
    (hN.arc 0 h0n _ hN0 z hz).mono le_rfl (S.esum_nonneg E 1)
  have harcs : ∀ k < S.n, ∃ a, 0 ≤ a ∧ ∀ z ∈ S.arc k, Link E (S.core h) S.marks a (S.esum E (k + 1)) (S.N 0) z := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨AL, hN.AL_nonneg, harc0⟩
    | succ k ih =>
      intro hk
      obtain ⟨a, ha, hl⟩ := cell_step hD hE hF hS hNc hNl hh hann hN hΘ hΘF (i := k + 1) (Finset.mem_Ioo.2 ⟨by omega, hk⟩) (ih (by omega))
      exact ⟨a, ha, hl.arc⟩
  obtain ⟨a, ha, hcell⟩ := exists_unif (Finset.Ioo 0 S.n) (Pr := fun i a => CellLink E S h Θ i a) (fun i a a' haa H => H.mono haa) fun i hi => by
    obtain ⟨h0, hn⟩ := Finset.mem_Ioo.1 hi
    refine cell_step hD hE hF hS hNc hNl hh hann hN hΘ hΘF hi ?_
    have := harcs (i - 1) (by omega)
    rwa [show i - 1 + 1 = i by omega] at this
  have hAL := hN.AL_nonneg
  have hall : ∀ z ∈ netPts S h Θ, Link E (S.core h) S.marks (a + AL) (S.esum E S.n) (S.N 0) z := by
    have hcase : ∀ i ∈ Finset.Ioo 0 S.n, ∀ z, Link E (S.core h) S.marks a (S.esum E (i + 1)) (S.N 0) z → Link E (S.core h) S.marks (a + AL) (S.esum E S.n) (S.N 0) z :=
      fun i hi z hl => hl.mono (by linarith) (S.esum_mono E (Finset.mem_Ioo.1 hi).2)
    rintro z ((hz | hz) | ⟨hz, i, hi, hz' | hz'⟩)
    · obtain ⟨k, hk, hz⟩ := mem_iUnion₂.1 hz
      have hk' := Finset.mem_range.1 hk
      rcases Nat.eq_zero_or_pos k with rfl | h0
      · exact (harc0 z hz).mono (by linarith) (S.esum_mono E h0n)
      · exact hcase k (Finset.mem_Ioo.2 ⟨h0, hk'⟩) z ((hcell k (Finset.mem_Ioo.2 ⟨h0, hk'⟩)).arc z hz)
    · obtain ⟨i, hi, hz⟩ := mem_iUnion₂.1 hz
      exact hcase i hi z ((hcell i hi).mark z hz)
    · exact hcase i hi z ((hcell i hi).tube₁ z hz hz')
    · exact hcase i hi z ((hcell i hi).tube₂ z hz hz')
  have hs := S.esum_nonneg E S.n
  refine ⟨2 * (a + AL) + 1, by linarith, fun ξ f lam mu ρ h1 h2 h3 => ⟨fun x hx y hy => ?_, fun i hi x hx hx' y hy hy' => ?_⟩⟩
  · exact (((hall x hx).symm.trans (hall y hy) (by linarith) hs (by linarith) hs).mono (a' := 2 * (a + AL) + 1) (B' := 3 * S.esum E S.n) (by linarith) (by linarith)) ξ f lam mu ρ h1 h2 h3
  · exact (((hcell i hi).cross x hx hx' y hy hy').mono (a' := 2 * (a + AL) + 1) (by linarith) le_rfl) ξ f lam mu ρ h1 h2 h3

end NonposCharge.Proofs.Bind
