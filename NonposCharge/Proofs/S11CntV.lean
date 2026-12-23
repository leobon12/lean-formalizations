import NonposCharge.Proofs.S11CntT
import NonposCharge.Proofs.S11CntR
import NonposCharge.Proofs.S11CntI
import NonposCharge.Proofs.S11CntM

/-!
# Proposition 11.17 (`prop:count`), Step 6: the counting argument for one type
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Cnt
open NonposCharge.Proofs.Sys NonposCharge.Proofs.Con

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {O : Type*} {A : ScaleData d O} {ω : O}

/-- The regularity of a window. -/
structure RegW (V : A.Field K ω) (ξ : ℝ) (p : C(Space d, ℝ) × Triple d) : Prop where
  regD : IsLocallyRegular (V.winD ξ p)
  regE : IsLocallyRegular (V.winE ξ p)
  le : ∀ q, V.winE ξ p q ≤ V.winD ξ p q

/-- The event `𝓕_τ` for one type: `n` of the centers in `𝒵` are in `G_τ`. -/
def FT (V : A.Field K ω) (ξ : ℝ) (B₁ B₂ : Set (Space d)) (v : TestNoise d) (j : ℕ) (𝒵 : Finset (Space d)) (u As b₁ ε₀ ℓ₀ δ AQ K₁ : ℝ) (M n : ℕ) : Set (C(Space d, ℝ) × Triple d) :=
  {p | RegW V ξ p ∧ ∃ (P : ℝ → Space d) (l : ℝ), IsGeo (V.winD ξ p) ringU B₁ B₂ P l ∧ l ≤ AQ ∧ ENNReal.ofReal (l - δ) ≤ intSetDist (V.winE ξ p) ringU B₁ B₂ ∧
    ∃ G ⊆ 𝒵, n ≤ G.card ∧ ∀ z ∈ G, ∃ s : PosReal, Cell ξ (v.T K) (V.winD ξ p) (V.winE ξ p) ringU (twoPow (-(j : ℝ))) s u As b₁ M ε₀ z ∧
      1 / 2 * ℓ₀ * s ≤ ∫ t in (0 : ℝ)..l, (1 - Real.exp (-ξ * v.T K ((affE (twoPow (-(j : ℝ))) z).symm (P t)))) ∧ |p.2.1 (vz v z j)| ≤ K₁}

omit [NeZero d] in
theorem isCompact_ringU : IsCompact (ringU : Set (Space d)) := (isCompact_cbox _ _).diff (HigherDimLFPP.DGZ.isOpen_obox _ _)

omit [NeZero d] in
theorem ringU_subset_annA : (ringU : Set (Space d)) ⊆ annA := fun x hx => ⟨fun i => (hx.1 i).trans (by norm_num), fun h => hx.2 fun i => (h i).trans (by norm_num)⟩

theorem null_TP (hd : 2 ≤ d) (hξ : 0 < ξ) (hA : IsScaleFamily K ξ A) (V : A.Field K ω) (b' : ℕ) (hreg : ∀ᵐ p ∂V.windowLaw b', RegW V ξ p) {B₁ B₂ : Set (Space d)} (h1 : IsCompact B₁) (h2 : IsCompact B₂)
    (r : PosReal) (u b₁ AQ e : ℝ) (M n₁ : ℕ) (Z : Finset (Space d)) : NullMeasurableSet {p | TP (V.winD ξ p) (V.winE ξ p) ringU B₁ B₂ r u b₁ AQ e M n₁ Z} (V.windowLaw b') := by
  have := Win.isProbabilityMeasure_window hA V b'
  obtain ⟨S, hS, hSi⟩ := exists_tpSet hd isCompact_ringU.isClosed ringU_subset_annA h1 h2 r u b₁ AQ e M n₁ Z
  have hm := Win.aemeasurable_winC hξ.le hA V b'
  have h3 : NullMeasurableSet ((fun t : Win.TC d => annPair t.2.1 t.2.2) ⁻¹' S) ((V.windowLaw b').map (Win.winC V ξ)) := by
    have := (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance
    exact Win.um_preimage measurable_pairC (fun ν _ => hS ν) _
  rw [Measure.map_congr hm.ae_eq_mk] at h3
  refine (h3.preimage ⟨hm.measurable_mk, Measure.AbsolutelyContinuous.rfl⟩).congr ?_
  filter_upwards [hreg, hm.ae_eq_mk] with p hp hq
  refine Eq.trans (b := Win.winC V ξ p ∈ (fun t : Win.TC d => annPair t.2.1 t.2.2) ⁻¹' S) (by rw [hq]; rfl) ?_
  exact propext (hSi _ _ hp.regD hp.regE)

/-- Step 5 for the event `𝓕_τ`. -/
theorem FT_sub (hd : 2 ≤ d) (hξ : 0 < ξ) {V : A.Field K ω} {B₁ B₂ : Set (Space d)} (h1 : IsCompact B₁) (h2 : IsCompact B₂)
    {v : TestNoise d} (hb : NonposCharge.IsBump (v.T K)) {j : ℕ} {𝒵 : Finset (Space d)} (hs : Sep (twoPow (-(j : ℝ))) 𝒵)
    (hB₁ : ∀ z ∈ 𝒵, Disjoint (cbox z (8 * twoPow (-(j : ℝ)))) B₁) (hB₂ : ∀ z ∈ 𝒵, Disjoint (cbox z (8 * twoPow (-(j : ℝ)))) B₂)
    {u As b₁ ε₀ ℓ₀ δ AQ K₁ : ℝ} {M n k n₁ : ℕ} (hu : 0 < u) (hAs : 1 ≤ As) (hb₁ : 0 < b₁) (hε : ε₀ = ℓ₀ / 16) (hℓ₀ : 0 < ℓ₀)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8 * ℓ₀ * k * u) (hn₁ : (n₁ : ℝ) < ℓ₀ / (8 * As) * k + 1) {p : C(Space d, ℝ) × Triple d} (hp : p ∈ FT V ξ B₁ B₂ v j 𝒵 u As b₁ ε₀ ℓ₀ δ AQ K₁ M n) :
    ∃ G ⊆ 𝒵, n ≤ G.card ∧ ∀ Z ⊆ G, Z.card = k → ∃ Z' ⊆ Z, TP (discMet ξ (fS (v.T K) (twoPow (-(j : ℝ))) Z') (V.winD ξ p)) (discMet ξ (fS (v.T K) (twoPow (-(j : ℝ))) Z') (V.winE ξ p)) ringU B₁ B₂ (twoPow (-(j : ℝ))) u b₁ AQ (δ + 4 * As * k * u) M n₁ Z' ∧
      ∀ z ∈ Z', |p.2.1 (vz v z j)| ≤ K₁ := by
  obtain ⟨hp, P, l, hP, hl, hext, G, hG, hnG, hcell⟩ := hp
  refine ⟨G, hG, hnG, fun Z hZG hZk => ?_⟩
  choose! s hs1 hs2 hs3 using hcell
  have hZ𝒵 := hZG.trans hG
  rw [← hZk] at hδ hn₁
  obtain ⟨Z', hZ', h5⟩ := step_five (n₁ := n₁) hd hξ hb hp.regD hp.regE hp.le isCompact_ringU ringU_subset_annA h1 h2 (r := twoPow (-(j : ℝ))) (Z := Z) (fun z hz z' hz' => hs z (hZ𝒵 hz) z' (hZ𝒵 hz'))
    (s := s) hu hAs hb₁ hε (fun z hz => hs1 z (hZG hz)) (fun z hz => hB₁ z (hZ𝒵 hz)) (fun z hz => hB₂ z (hZ𝒵 hz)) hP hl hext
    (fun z hz => hs2 z (hZG hz)) hℓ₀ hδ0 hδ hn₁
  rw [hZk] at h5
  exact ⟨Z', hZ', h5, fun z hz => hs3 z (hZG (hZ' hz))⟩

theorem type_bound (hd : 2 ≤ d) (hξ : 0 < ξ) (hA : IsScaleFamily K ξ A) (V : A.Field K ω) (b' : ℕ) (hreg : ∀ᵐ p ∂V.windowLaw b', RegW V ξ p) {B₁ B₂ : Set (Space d)} (h1 : IsCompact B₁) (h2 : IsCompact B₂)
    {v : TestNoise d} (hv : ∀ p : ℝ × Space d, 1 ≤ p.1 → v.toFun p = 0) (hb : NonposCharge.IsBump (v.T K)) {j : ℕ} {𝒵 : Finset (Space d)} (hs : Sep (twoPow (-(j : ℝ))) 𝒵)
    (hB₁ : ∀ z ∈ 𝒵, Disjoint (cbox z (8 * twoPow (-(j : ℝ)))) B₁) (hB₂ : ∀ z ∈ 𝒵, Disjoint (cbox z (8 * twoPow (-(j : ℝ)))) B₂)
    {u As b₁ ε₀ ℓ₀ δ AQ K₁ Q : ℝ} {M n k n₁ N₃ : ℕ} (hu : 0 < u) (hAs : 1 ≤ As) (hb₁ : 0 < b₁) (hε : ε₀ = ℓ₀ / 16) (hℓ₀ : 0 < ℓ₀) (hAQ : 0 ≤ AQ) (hK₁ : 0 ≤ K₁) (hM : 2 ≤ M)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8 * ℓ₀ * k * u) (hn₁ : (n₁ : ℝ) < ℓ₀ / (8 * As) * k + 1) (hQ1 : 1 ≤ Q) (hQ : AQ / (u * b₁) ≤ Q) (hnQ : (n : ℝ) ≤ Q)
    (hN₃ : 5 * M ^ 2 * (δ + 4 * As * k * u) / u ≤ N₃) :
    (n.choose k : ℝ≥0∞) * V.windowLaw b' (FT V ξ B₁ B₂ v j 𝒵 u As b₁ ε₀ ℓ₀ δ AQ K₁ M n) ≤
      ENNReal.ofReal (Real.exp (k * K₁ + (k * ‖v.toL2‖) ^ 2) * (2 ^ N₃ * ((k + 1) * Q ^ (k - n₁)))) := by
  classical
  obtain ⟨r, hr⟩ : ∃ r, r = twoPow (-(j : ℝ)) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = v.T K := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = δ + 4 * As * k * u := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; positivity
  have := Win.isProbabilityMeasure_window hA V b'
  have hNM := fun Z => null_TP hd hξ hA V b' hreg h1 h2 r u b₁ AQ e M n₁ Z
  have hR0 : NullMeasurableSet {p | RegW V ξ p} (V.windowLaw b') := NullMeasurableSet.of_compl (NullMeasurableSet.of_null hreg)
  refine count_core 𝒵 (n := n) (k := k) (a := n₁) (N₃ := N₃) hQ1 (Real.exp_pos _).le hnQ (μ := V.windowLaw b')
    (T := fun Z => {p | TP (V.winD ξ p) (V.winE ξ p) ringU B₁ B₂ r u b₁ AQ e M n₁ Z} ∩ {p | RegW V ξ p})
    (A := fun Z => {p | TP (discMet ξ (fS f r Z) (V.winD ξ p)) (discMet ξ (fS f r Z) (V.winE ξ p)) ringU B₁ B₂ r u b₁ AQ e M n₁ Z ∧ ∀ z ∈ Z, |p.2.1 (vz v z j)| ≤ K₁})
    (fun Z _ => (hNM Z).inter hR0) (fun Z _ hZk => ?_) (fun p hp => ?_) fun p => ?_
  · have h3 := shift_window hA V b' hv hb j Z (K₁ := K₁) (R := fun D E => TP D E ringU B₁ B₂ r u b₁ AQ e M n₁ Z) (hNM Z)
    rw [← hr, ← hf] at h3
    refine h3.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) (measure_mono_ae ?_))
    · have h4 : (Z.card : ℝ) ≤ k := by exact_mod_cast hZk
      gcongr
    · filter_upwards [hreg] with p hp h4
      exact ⟨h4, hp⟩
  · have h3 := FT_sub (n₁ := n₁) hd hξ h1 h2 hb hs hB₁ hB₂ hu hAs hb₁ hε hℓ₀ hδ0 hδ hn₁ hp
    rw [← hr, ← hf, ← he] at h3
    exact h3
  · by_cases hp : RegW V ξ p
    · obtain ⟨Vis, Act, h3, h4, h5⟩ := tp_count (n₁ := n₁) hd hp.regD hp.le isCompact_ringU ringU_subset_annA h1 h2 (hr ▸ hs) hu hb₁ hAQ he0 hM
      refine ⟨Vis, Act, h3.trans hQ, ?_, fun Z hZ _ hT => h5 Z hZ hT.1⟩
      rw [he] at h4
      exact_mod_cast h4.trans hN₃
    · exact ⟨∅, ∅, by simp; linarith, by simp, fun Z _ _ hT => absurd hT.2 hp⟩

end NonposCharge.Proofs.Cnt
