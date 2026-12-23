import NonposCharge.Proofs.S10SysA
import NonposCharge.Proofs.S09CorFix
import NonposCharge.Proofs.S04EdgSim

/-!
# Corollary 10.3 (`cor:certsystem`), part 7: independence

(S4) for the sets `z_i + 2^{-j_i}𝐔` and the levels `j_i + b₁`, together with the independence of the noise in the parts of the regions `N_{j_i}` which are not used there, gives the hypothesis of
Lemma 9.10 (`indep_labels`). An additional empty set in (S4) carries the noise off all the regions.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal Pointwise

namespace NonposCharge.Proofs.Sys

theorem iIndep_mono {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {m m' : ι → MeasurableSpace Ω} (h : iIndep m P) (hle : ∀ i, m' i ≤ m i) :
    iIndep m' P := (iIndep_iff _ _).2 fun s _ hf => (iIndep_iff _ _).1 h s fun i hi => hle i _ (hf i hi)

/-- A measurable set which is almost equal to a set in `m` belongs to `m`, if `m` contains the measurable null sets. -/
theorem mem_of_ae_eq {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} (hle : m ≤ mΩ) (hn : ∀ N, MeasurableSet[mΩ] N → P N = 0 → MeasurableSet[m] N)
    {A B : Set Ω} (hA : MeasurableSet[mΩ] A) (hB : MeasurableSet[m] B) (h : A =ᵐ[P] B) : MeasurableSet[m] A := by
  have h1 : MeasurableSet[m] (B \ A) := hn _ ((hle _ hB).diff hA) (ae_le_set.1 h.symm.le)
  have h2 : MeasurableSet[m] (A \ B) := hn _ (hA.diff (hle _ hB)) (ae_le_set.1 h.le)
  have e : A = (B \ (B \ A)) ∪ (A \ B) := by ext x; simp only [mem_union, Set.mem_sdiff]; tauto
  rw [e]
  exact (hB.diff h1).union h2

theorem null_mem_wnsComplete {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} {N : Set Ω} (hN : MeasurableSet[mΩ] N) (h : P N = 0) :
    MeasurableSet[wnsComplete m P] N := ⟨hN, ∅, @MeasurableSet.empty _ m, ae_eq_empty.2 h⟩

variable {d : ℕ}

theorem noise_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {A E : Set (ℝ × Space d)} (h : A ⊆ E) :
    noiseBlockSigma P W A ≤ noiseBlockSigma P W E := by
  refine S04Edg.wnsComplete_mono (Measurable.comap_le (@measurable_pi_iff _ _ _ (_) _ _ |>.2 fun f => ?_))
  have h0 : f.1 ∈ supportedNoiseVectors E := by
    have h2 : ∀ᵐ p ∂(volume : Measure (ℝ × Space d)), p ∉ A → f.1 p = 0 := f.2
    exact h2.mono fun p hp hn => hp fun h' => hn (h h')
  exact (measurable_pi_apply (⟨f.1, h0⟩ : supportedNoiseVectors E)).comp (comap_measurable (fullNoiseRestriction W E))

theorem noise_split {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) {A E F : Set (ℝ × Space d)}
    (hE : MeasurableSet E) (h : F ⊆ A ∪ E) : noiseBlockSigma P W F ≤ noiseBlockSigma P W A ⊔ noiseBlockSigma P W E := by
  rintro S ⟨hS, B, hB, hSB⟩
  refine mem_of_ae_eq (sup_le (wnsComplete_le _ P) (wnsComplete_le _ P)) (fun N hN h0 => ?_) hS ?_ hSB
  · exact (le_sup_left : noiseBlockSigma P W A ≤ noiseBlockSigma P W A ⊔ noiseBlockSigma P W E) _ (null_mem_wnsComplete hN h0)
  · refine (Measurable.comap_le (@measurable_pi_iff _ _ _ (_) _ _ |>.2 fun f => ?_) :
      MeasurableSpace.comap (fullNoiseRestriction W F) MeasurableSpace.pi ≤ _) B hB
    refine measurable_sup_noise hW hE (hW.measurable f.1) (f := f.1) ?_ EventuallyEq.rfl
    have h2 : ∀ᵐ p ∂(volume : Measure (ℝ × Space d)), p ∉ F → f.1 p = 0 := f.2
    exact h2.mono fun p hp hn => hp fun h' => hn (h h')

/-! ### The sets `z + 2^{-j} 𝐔` -/

/-- `z + 2^{-j} 𝐔` -/
def zU (z : Space d) (j : ℕ) : Set (Space d) := affE (twoPow (-(j : ℝ))) z '' annU

theorem isOpen_zU (z : Space d) (j : ℕ) : IsOpen (zU z j) := by
  rw [zU, Equiv.image_eq_preimage_symm]
  exact isOpen_annU.preimage (by unfold affE; exact (continuous_const.smul (continuous_id.sub continuous_const)))

theorem isBounded_zU (z : Space d) (j : ℕ) : Bornology.IsBounded (zU z j) := by
  have h : IsCompact (affE (twoPow (-(j : ℝ))) z '' cbox (0 : Space d) (16 + 1 / 512)) :=
    (HigherDimLFPP.Osc.isCompact_box (0 : Space d) _).image (continuous_affE _ z)
  exact h.isBounded.subset (image_mono fun x hx i => (hx.1 i).le)

theorem noiseBox_zU_sub {R : ℝ} (hR : 0 ≤ R) {b₀ b₁ : ℕ} (hb₀ : R * (2 : ℝ) ^ (-(b₀ : ℝ)) ≤ (2 : ℝ) ^ (-(9 : ℝ))) (hb : b₀ ≤ b₁) (z : Space d) (j : ℕ) :
    noiseBox (zU z j) (R * (2 : ℝ) ^ (-((j + b₁ : ℕ) : ℝ))) 0 ((2 : ℝ) ^ (-((j + b₁ : ℕ) : ℝ))) ⊆ labelRegion b₀ z j := by
  have h2 : ∀ r : ℝ, (0 : ℝ) < (2 : ℝ) ^ r := fun r => Real.rpow_pos_of_pos two_pos _
  have hb' : (b₀ : ℝ) ≤ b₁ := by exact_mod_cast hb
  have e1 : (2 : ℝ) ^ (-((j + b₁ : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-(j : ℝ) - b₀) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)
  have e2 : (2 : ℝ) ^ (-(j : ℝ) - b₀) = (2 : ℝ) ^ (-(j : ℝ)) * (2 : ℝ) ^ (-(b₀ : ℝ)) := by rw [← Real.rpow_add two_pos]; rfl
  have n9 : (2 : ℝ) ^ (-(9 : ℝ)) = 1 / 512 := by
    rw [Real.rpow_neg two_pos.le, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have n5 : (2 : ℝ) ^ (-(5 : ℝ)) = 1 / 32 := by
    rw [Real.rpow_neg two_pos.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have ha := h2 (-(j : ℝ))
  rintro ⟨u, y⟩ ⟨hu, hy⟩
  obtain ⟨w, ⟨v, hv, rfl⟩, s, hs, rfl⟩ := hy
  refine ⟨⟨hu.1, hu.2.trans e1⟩, ?_⟩
  have hs1 : ∀ i, |s i| ≤ (2 : ℝ) ^ (-(j : ℝ)) * (1 / 512) := fun i => by
    have h3 : |s i| ≤ ‖s‖ := by simpa using abs_coord_le s 0 i
    refine h3.trans ((mem_closedBall_zero_iff.1 hs).trans ?_)
    calc R * (2 : ℝ) ^ (-((j + b₁ : ℕ) : ℝ)) ≤ R * ((2 : ℝ) ^ (-(j : ℝ)) * (2 : ℝ) ^ (-(b₀ : ℝ))) := by rw [← e2]; gcongr
      _ = (2 : ℝ) ^ (-(j : ℝ)) * (R * (2 : ℝ) ^ (-(b₀ : ℝ))) := by ring
      _ ≤ _ := by rw [← n9]; gcongr
  have e3 : ∀ i, (affE (twoPow (-(j : ℝ))) z v + s) i - z i = (2 : ℝ) ^ (-(j : ℝ)) * v i + s i := fun i => by
    rw [affE_apply]
    change z i + (2 : ℝ) ^ (-(j : ℝ)) * v i + s i - z i = _
    ring
  constructor
  · intro i
    change |(affE (twoPow (-(j : ℝ))) z v + s) i - z i| < _
    rw [e3]
    have h4 : |v i| < 16 + 1 / 512 := by simpa using hv.1 i
    calc |(2 : ℝ) ^ (-(j : ℝ)) * v i + s i| ≤ (2 : ℝ) ^ (-(j : ℝ)) * |v i| + |s i| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_pos ha]
      _ < _ := by nlinarith [hs1 i]
  · intro hin
    refine hv.2 fun i => ?_
    have h5 : |(affE (twoPow (-(j : ℝ))) z v + s) i - z i| ≤ _ := hin i
    rw [e3, n5] at h5
    have h6 : (2 : ℝ) ^ (-(j : ℝ)) * |v i| ≤ |(2 : ℝ) ^ (-(j : ℝ)) * v i + s i| + |s i| := by
      have h7 := abs_sub ((2 : ℝ) ^ (-(j : ℝ)) * v i + s i) (s i)
      rwa [add_sub_cancel_right, abs_mul, abs_of_pos ha] at h7
    have h8 : (2 : ℝ) ^ (-(j : ℝ)) * |v i| ≤ (2 : ℝ) ^ (-(j : ℝ)) * (1 / 16 - 1 / 512) := by nlinarith [hs1 i]
    simpa using le_of_mul_le_mul_left h8 ha

/-! ### The hypothesis of Lemma 9.10 -/

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {O : Type*}

/-- The `σ`-algebra of the internal metrics of `e^{-ξ H_k} · D` and `e^{-ξ H_k} · E` in `U`, as in (S4). -/
@[reducible] def rawSig (ξ : ℝ) {P : Measure (Triple d)} (S : Setup K P) (U : Set (Space d)) (k : ℕ) : MeasurableSpace (Triple d) :=
  ⨆ (F : Polycube d) (_ : (F : Set (Space d)) ⊆ U),
    MeasurableSpace.comap (fun p : Triple d => (weylMet p.2.1 fun x => Real.exp (-ξ * S.H 0 k x p)).fam F) inferInstance ⊔
    MeasurableSpace.comap (fun p : Triple d => (weylMet p.2.2 fun x => Real.exp (-ξ * S.H 0 k x p)).fam F) inferInstance

theorem indep_labels {A : ScaleData d O} (hA : IsScaleFamily K ξ A) (ω : O) (V : A.Field K ω) {b₀ b₁ L J₁ N : ℕ} (hb₀ : IsBaseShift K b₀)
    (hb : b₀ ≤ b₁) (hL : b₀ + 12 ≤ L) (z : Fin N → Space d)
    (hz : ∀ i i' : Fin N, i < i' → z i' ∈ cbox (z i) ((2 : ℝ) ^ (-(8 : ℝ)) * (2 : ℝ) ^ (-((J₁ + i * L : ℕ) : ℝ)))) :
    iIndep (fun o : Option (Fin N) => o.elim
        (noiseBlockSigma (A.law ω) V.1.W ((Ioi (0 : ℝ) ×ˢ univ) \ ⋃ i : Fin N, labelRegion b₀ (z i) (J₁ + i * L)))
        fun i => noiseBlockSigma (A.law ω) V.1.W (labelRegion b₀ (z i) (J₁ + i * L)) ⊔
          wnsComplete (rawSig ξ V.1 (zU (z i) (J₁ + i * L)) (J₁ + i * L + b₁)) (A.law ω)) (A.law ω) := by
  have := hA.isProbabilityMeasure ω
  obtain ⟨R, hR, hRb⟩ := hb₀
  have hR0 : 0 ≤ R := zero_le_one.trans hR.1
  let U : Fin (N + 1) → Set (Space d) := Fin.cases ∅ fun i => zU (z i) (J₁ + i * L)
  let k : Fin (N + 1) → ℕ := Fin.cases 0 fun i => J₁ + i * L + b₁
  let Q : Set (ℝ × Space d) := Ioi (0 : ℝ) ×ˢ univ
  let LR : Fin N → Set (ℝ × Space d) := fun i => labelRegion b₀ (z i) (J₁ + i * L)
  let NB : Fin (N + 1) → Set (ℝ × Space d) := fun i => noiseBox (U i) (R * (2 : ℝ) ^ (-(k i : ℝ))) 0 ((2 : ℝ) ^ (-(k i : ℝ)))
  have hNB0 : NB 0 = ∅ := by
    change noiseBox (∅ : Set (Space d)) _ _ _ = ∅
    rw [noiseBox, empty_add, prod_empty]
  have hNB : ∀ i : Fin N, NB i.succ ⊆ LR i := fun i => noiseBox_zU_sub hR0 hRb hb (z i) _
  have hLRQ : ∀ i, LR i ⊆ Q := fun i p hp => ⟨hp.1.1, mem_univ _⟩
  have hLR : ∀ i i' : Fin N, i ≠ i' → Disjoint (LR i) (LR i') := fun i i' hii => by
    rcases lt_or_gt_of_ne hii with h | h
    · exact Cor.disjoint_labelRegions hL hz h
    · exact (Cor.disjoint_labelRegions hL hz h).symm
  have hNBd : Pairwise fun i i' => Disjoint (NB i) (NB i') := by
    intro i i' hii
    refine Fin.cases ?_ (fun i => ?_) i i' hii
    · intro i' _; rw [hNB0]; exact empty_disjoint _
    · intro i' hii
      revert hii
      refine Fin.cases (fun _ => ?_) (fun i' hii => ?_) i'
      · rw [hNB0]; exact disjoint_empty _
      · exact (hLR i i' fun h => hii (by rw [h])).mono (hNB i) (hNB i')
  have h4 := iIndep_wnsComplete (hA.local_indep ω V R hR (N + 1) U k (Fin.cases ⟨isOpen_empty, Bornology.isBounded_empty⟩
    fun i => ⟨isOpen_zU _ _, isBounded_zU _ _⟩) hNBd)
  let mA : Fin (N + 1) → MeasurableSpace (Triple d) := fun i => wnsComplete (noiseBlockSigma (A.law ω) V.1.W (NB i) ⊔ rawSig ξ V.1 (U i) (k i)) (A.law ω)
  let m₀ : Unit → MeasurableSpace (Triple d) := fun _ => wnsComplete (noiseBlockSigma (A.law ω) V.1.W (Q \ ⋃ i, NB i)) (A.law ω)
  have h4' : iIndep (fun o : Option (Fin (N + 1)) => o.elim (m₀ ()) mA) (A.law ω) := by
    convert h4 using 2 with o
    cases o <;> rfl
  let E : Fin (N + 1) → Set (ℝ × Space d) := Fin.cases (Q \ ⋃ i, LR i) fun i => LR i \ NB i.succ
  let mE : Fin (N + 1) → MeasurableSpace (Triple d) := fun i => noiseBlockSigma (A.law ω) V.1.W (E i)
  have hEi : iIndep mE (A.law ω) := by
    refine iIndep_noiseBlockSigma V.1.whiteNoise E ?_
    intro i i' hii
    refine Fin.cases ?_ (fun i => ?_) i i' hii
    · intro i'
      refine Fin.cases (fun h => absurd rfl h) (fun i' _ => ?_) i'
      exact Set.disjoint_left.2 fun p hp hp' => hp.2 (mem_iUnion.2 ⟨i', hp'.1⟩)
    · intro i'
      refine Fin.cases (fun _ => ?_) (fun i' hii => ?_) i'
      · exact Set.disjoint_left.2 fun p hp' hp => hp.2 (mem_iUnion.2 ⟨i, hp'.1⟩)
      · exact (hLR i i' fun h => hii (by rw [h])).mono sdiff_subset sdiff_subset
  have hEs : ∀ i, E i ⊆ Q \ ⋃ i, NB i := by
    refine Fin.cases (fun p hp => ⟨hp.1, fun h => ?_⟩) fun i p hp => ⟨hLRQ i hp.1, fun h => ?_⟩
    · obtain ⟨i', hi'⟩ := mem_iUnion.1 h
      revert hi'
      refine Fin.cases (fun hi' => ?_) (fun i' hi' => hp.2 (mem_iUnion.2 ⟨i', hNB i' hi'⟩)) i'
      rw [hNB0] at hi'; exact hi'
    · obtain ⟨i', hi'⟩ := mem_iUnion.1 h
      revert hi'
      refine Fin.cases (fun hi' => ?_) (fun i' hi' => ?_) i'
      · rw [hNB0] at hi'; exact hi'
      · by_cases hii : i = i'
        · subst hii; exact hp.2 hi'
        · exact Set.disjoint_left.1 (hLR i i' hii) hp.1 (hNB i' hi')
  have hc : ∀ E : Set (ℝ × Space d), noiseBlockSigma (A.law ω) V.1.W E ≤ wnsComplete (noiseBlockSigma (A.law ω) V.1.W E) (A.law ω) := fun E =>
    le_wnsComplete (wnsComplete_le _ _)
  have h5 := iIndep_sup_of_option h4' hEi (fun i => (noise_mono (hEs i)).trans (hc _)) (fun i => wnsComplete_le _ _) (wnsComplete_le _ _)
  have h6 := h5.precomp (g := fun o : Option (Fin N) => o.elim 0 Fin.succ) (by
    rintro (_ | i) (_ | i') h
    · rfl
    · exact absurd h.symm (Fin.succ_ne_zero _)
    · exact absurd h (Fin.succ_ne_zero _)
    · exact congrArg some (Fin.succ_injective _ h))
  refine iIndep_mono h6 ?_
  rintro (_ | i)
  · exact (le_sup_right : mE 0 ≤ mA 0 ⊔ mE 0)
  · refine (sup_le ?_ ?_ : _ ≤ mA i.succ ⊔ mE i.succ)
    · have hm : MeasurableSet (E i.succ) := by
        have h1 : MeasurableSet (LR i) := measurableSet_Ioc.prod
          ((HigherDimLFPP.DGZ.isOpen_obox _ _).measurableSet.diff (HigherDimLFPP.DGZ.isClosed_cbox _ _).measurableSet)
        have h2 : MeasurableSet (NB i.succ) := measurableSet_Ioc.prod ((isOpen_zU (z i) _).add_right).measurableSet
        exact h1.diff h2
      refine (noise_split V.1.whiteNoise (A := NB i.succ) hm fun p hp => ?_).trans (sup_le_sup_right ?_ _)
      · by_cases h : p ∈ NB i.succ
        · exact Or.inl h
        · exact Or.inr ⟨hp, h⟩
      · exact (hc _).trans (S04Edg.wnsComplete_mono le_sup_left)
    · exact (S04Edg.wnsComplete_mono (le_sup_right : rawSig ξ V.1 (U i.succ) (k i.succ) ≤ _)).trans le_sup_left

end NonposCharge.Proofs.Sys
