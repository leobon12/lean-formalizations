import NonposCharge.Defs.S09Cert
import NonposCharge.Proofs.S02Ind
import NonposCharge.Proofs.S02IndLocal

/-!
# Lemma 9.10 (`lem:density`), part (a): the events `𝓑_j^ε` are independent

`𝓑_j^ε` is a function of `Y_j`, the noise in `N_j` and the noise in `coarseRegion j`, the scales `(2^{-j-b₀}, 2^{-j+b}]` near `z_j`. The sets
`coarseRegion j` are pairwise disjoint and do not meet `⋃ N_i`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs

/-- If the `mA i` and `m₀` are independent and the `mE i ≤ m₀` are independent, then the `mA i ⊔ mE i` are independent. -/
theorem iIndep_sup_of_option {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type*}
    {m₀ : MeasurableSpace Ω} {mA mE : ι → MeasurableSpace Ω}
    (h : iIndep (fun o : Option ι => o.elim m₀ mA) P) (hE : iIndep mE P) (hle : ∀ i, mE i ≤ m₀)
    (hA : ∀ i, mA i ≤ mΩ) (h₀ : m₀ ≤ mΩ) : iIndep (fun i => mA i ⊔ mE i) P := by
  classical
  have key : ∀ (s : Finset ι) (a e : ι → Set Ω), (∀ i ∈ s, MeasurableSet[mA i] (a i)) →
      (∀ i ∈ s, MeasurableSet[mE i] (e i)) →
      P (⋂ i ∈ s, a i ∩ e i) = (∏ i ∈ s, P (a i)) * ∏ i ∈ s, P (e i) := by
    intro s a e ha he
    have h1 := (iIndep_iff _ _).1 h (Finset.insertNone s) (f := fun o => o.elim (⋂ i ∈ s, e i) a) (by
      intro o ho
      cases o with
      | none => exact Finset.measurableSet_biInter s fun i hi => hle i _ (he i hi)
      | some i => exact ha i (Finset.some_mem_insertNone.1 ho))
    have h2 := (iIndep_iff _ _).1 hE s (f := e) he
    rw [Finset.prod_insertNone] at h1
    change _ = P (⋂ i ∈ s, e i) * ∏ i ∈ s, P (a i) at h1
    rw [h2] at h1
    rw [mul_comm, ← h1]
    congr 1
    ext ω
    simp only [mem_iInter, mem_inter_iff, Option.forall, Finset.none_mem_insertNone, Finset.some_mem_insertNone,
      Option.elim, forall_true_left]
    exact ⟨fun H => ⟨fun i hi => (H i hi).2, fun i hi => (H i hi).1⟩, fun H i hi => ⟨H.2 i hi, H.1 i hi⟩⟩
  refine iIndepSets.iIndep (fun i => sup_le (hA i) ((hle i).trans h₀))
    (fun i => {s | ∃ a e, MeasurableSet[mA i] a ∧ MeasurableSet[mE i] e ∧ s = a ∩ e}) ?_ ?_ ?_
  · rintro i _ ⟨a, e, ha, he, rfl⟩ _ ⟨a', e', ha', he', rfl⟩ -
    exact ⟨a ∩ a', e ∩ e', ha.inter ha', he.inter he', inter_inter_inter_comm _ _ _ _⟩
  · intro i
    refine le_antisymm (sup_le (fun s hs => ?_) fun s hs => ?_) (MeasurableSpace.generateFrom_le ?_)
    · exact MeasurableSpace.measurableSet_generateFrom ⟨s, univ, hs, MeasurableSet.univ, (inter_univ s).symm⟩
    · exact MeasurableSpace.measurableSet_generateFrom ⟨univ, s, MeasurableSet.univ, hs, (univ_inter s).symm⟩
    · rintro _ ⟨a, e, ha, he, rfl⟩
      exact MeasurableSet.inter ((le_sup_left : mA i ≤ mA i ⊔ mE i) _ ha) ((le_sup_right : mE i ≤ mA i ⊔ mE i) _ he)
  · refine (iIndepSets_iff _ _).2 fun s f hf => ?_
    choose! a e ha he hfe using hf
    have h1 : ∀ i ∈ s, P (f i) = P (a i) * P (e i) := fun i hi => by
      have := key {i} a e (by simpa using ha i hi) (by simpa using he i hi)
      simpa [hfe i hi] using this
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, ← key s a e ha he]
    exact congrArg _ (iInter₂_congr hfe)

variable {d : ℕ}

/-- The noise at the scales `(2^{-j-b₀}, 2^{-j+b}]` which is used by the bands `H_{j-b,t}` near `z`. -/
def coarseRegion (R : ℝ) (b₀ b : ℕ) (z : Space d) (j : ℕ) : Set (ℝ × Space d) :=
  Ioc ((2 : ℝ) ^ (-(j : ℝ) - b₀)) ((2 : ℝ) ^ (-((j - b : ℕ) : ℝ))) ×ˢ
    cbox z (17 * (2 : ℝ) ^ (-(j : ℝ)) + R * (2 : ℝ) ^ (-((j - b : ℕ) : ℝ)))

theorem isClosed_cbox' (z : Space d) (r : ℝ) : IsClosed (cbox z r) := by
  have : cbox z r = ⋂ i, {x : Space d | |x i - z i| ≤ r} := by ext x; simp [cbox]
  rw [this]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

theorem measurableSet_coarseRegion (R : ℝ) (b₀ b : ℕ) (z : Space d) (j : ℕ) : MeasurableSet (coarseRegion R b₀ b z j) :=
  measurableSet_Ioc.prod (isClosed_cbox' _ _).measurableSet

theorem abs_coord_le (x y : Space d) (i : Fin d) : |x i - y i| ≤ ‖x - y‖ := by
  simpa using PiLp.norm_apply_le (x - y) i

/-- `k_{j-b,t,x}`, `x = z + 2^{-j}x₀`, vanishes off `N_j ∪ coarseRegion j`. -/
theorem bandKer_eq_zero_off {K : NoiseKernel d} {R : ℝ} (hR : IsKernelRadius K R) {b₀ : ℕ}
    (hb₀ : R * (2 : ℝ) ^ (-(b₀ : ℝ)) ≤ (2 : ℝ) ^ (-(9 : ℝ))) (b : ℕ) (z x₀ : Space d) (j : ℕ) {t : ℝ}
    (hx : x₀ ∈ cbox (0 : Space d) 17) (ht : t ≤ j + b₀ ∨ x₀ ∈ (annA : Set (Space d))) :
    ∀ᵐ p ∂(volume : Measure (ℝ × Space d)), p ∉ labelRegion b₀ z j ∪ coarseRegion R b₀ b z j →
      bandKer K ((j - b : ℕ) : ℝ) t (z + (2 : ℝ) ^ (-(j : ℝ)) • x₀) p = 0 := by
  have h2 : ∀ r : ℝ, (0 : ℝ) < (2 : ℝ) ^ r := fun r => Real.rpow_pos_of_pos (by norm_num) _
  set x := z + (2 : ℝ) ^ (-(j : ℝ)) • x₀ with hxdef
  have hxz : ∀ i, x i - z i = (2 : ℝ) ^ (-(j : ℝ)) * x₀ i := fun i => by simp [hxdef]
  filter_upwards [HigherDimLFPP.coeFn_bandVec K.2 (scaleOf t).2 ((2 : ℝ) ^ (-((j - b : ℕ) : ℝ))) x] with p hp hpn
  refine hp.trans ?_
  rw [HigherDimLFPP.bandKernel]
  by_cases hu : p.1 ∈ Ioo ((2 : ℝ) ^ (-t)) ((2 : ℝ) ^ (-((j - b : ℕ) : ℝ)))
  swap
  · exact indicator_of_notMem hu _
  refine (indicator_of_mem hu _).trans ?_
  have hu0 : 0 < p.1 := (h2 _).trans hu.1
  by_contra hne
  have hnear : ‖x - p.2‖ ≤ R * p.1 := by
    by_contra h
    refine hne ?_
    have : R < ‖p.1⁻¹ • (x - p.2)‖ := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hu0.le, inv_mul_eq_div, lt_div_iff₀ hu0]; exact not_le.1 h
    rw [HigherDimLFPP.scaleKernel, hR.2 _ this, mul_zero]
  have hR0 : 0 < R := one_pos.trans_le hR.1
  have ha := h2 (-(j : ℝ))
  set a := (2 : ℝ) ^ (-(j : ℝ)) with hadef
  have hc : ∀ i, |x i - p.2 i| ≤ R * p.1 := fun i => (abs_coord_le _ _ i).trans hnear
  rcases le_or_gt p.1 ((2 : ℝ) ^ (-(j : ℝ) - b₀)) with hsm | hbg
  · refine hpn (Or.inl ⟨⟨hu0, hsm⟩, ?_, ?_⟩)
    all_goals
      have hx₀ : x₀ ∈ (annA : Set (Space d)) := by
        refine ht.resolve_left fun h => ?_
        have h3 : (2 : ℝ) ^ (-(j : ℝ) - b₀) ≤ (2 : ℝ) ^ (-t) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        linarith [hu.1]
      have h9 : R * p.1 ≤ 1 / 512 * a := by
        have h4 : (2 : ℝ) ^ (-(j : ℝ) - b₀) = a * (2 : ℝ) ^ (-(b₀ : ℝ)) := by
          rw [hadef, ← Real.rpow_add two_pos]; congr 1
        have h5 : (2 : ℝ) ^ (-(9 : ℝ)) = 1 / 512 := by
          rw [Real.rpow_neg two_pos.le, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
        calc R * p.1 ≤ R * (a * (2 : ℝ) ^ (-(b₀ : ℝ))) := by rw [← h4]; gcongr
          _ = a * (R * (2 : ℝ) ^ (-(b₀ : ℝ))) := by ring
          _ ≤ a * (1 / 512) := by rw [← h5]; gcongr
          _ = _ := by ring
    · intro i
      have h1 := hx₀.1 i
      simp only [PiLp.zero_apply, sub_zero] at h1
      have h3 : |p.2 i - z i| ≤ |x i - p.2 i| + |x i - z i| := by
        rw [abs_sub_comm (x i) (p.2 i)]
        simpa using abs_sub_le (p.2 i) (x i) (z i)
      rw [hxz, abs_mul, abs_of_pos ha] at h3
      nlinarith [hc i]
    · intro hin
      refine hx₀.2 fun i => ?_
      have h1 := hin i
      have h5 : (2 : ℝ) ^ (-(5 : ℝ)) = 1 / 32 := by
        rw [Real.rpow_neg two_pos.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      rw [h5] at h1
      have h3 : |x i - z i| ≤ |x i - p.2 i| + |p.2 i - z i| := abs_sub_le _ _ _
      rw [hxz, abs_mul, abs_of_pos ha] at h3
      simp only [PiLp.zero_apply, sub_zero]
      nlinarith [hc i]
  · refine hpn (Or.inr ⟨⟨hbg, hu.2.le⟩, fun i => ?_⟩)
    have h1 := hx i
    simp only [PiLp.zero_apply, sub_zero] at h1
    have h3 : |p.2 i - z i| ≤ |x i - p.2 i| + |x i - z i| := by
      rw [abs_sub_comm (x i) (p.2 i)]
      simpa using abs_sub_le (p.2 i) (x i) (z i)
    rw [hxz, abs_mul, abs_of_pos ha] at h3
    have h4 : R * p.1 ≤ R * (2 : ℝ) ^ (-((j - b : ℕ) : ℝ)) := by have := hu.2.le; gcongr
    nlinarith [hc i]

/-- A variable which is a.s. `W(f)`, `f = 0` off `A ∪ E`, is a function of the noise in `A` and the noise in `E`. -/
theorem measurable_sup_noise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {A E : Set (ℝ × Space d)} (hE : MeasurableSet E) {X : Ω → ℝ} (hX : Measurable X)
    {f : WhiteNoiseIndex d} (hf : ∀ᵐ p ∂(volume : Measure (ℝ × Space d)), p ∉ A ∪ E → f p = 0) (h : X =ᵐ[P] W f) :
    Measurable[noiseBlockSigma P W A ⊔ noiseBlockSigma P W E] X := by
  set f₁ : WhiteNoiseIndex d := ((Lp.memLp f).indicator hE).toLp _
  have h1 : (f₁ : ℝ × Space d → ℝ) =ᵐ[volume] E.indicator f := MemLp.coeFn_toLp _
  have hm1 : Measurable[noiseBlockSigma P W E] (W f₁) :=
    measurable_noiseBlockSigma (hW.measurable f₁) (f := f₁) (by
      filter_upwards [h1] with p hp hpE
      rw [hp, indicator_of_notMem hpE]) EventuallyEq.rfl
  have hm2 : Measurable[noiseBlockSigma P W A] fun ω => X ω - W f₁ ω := by
    refine measurable_noiseBlockSigma (hX.sub (hW.measurable f₁)) (f := f - f₁) ?_ ?_
    · filter_upwards [h1, hf, Lp.coeFn_sub f f₁] with p hp hfp hs hpA
      rw [hs, Pi.sub_apply, hp]
      by_cases hpE : p ∈ E
      · rw [indicator_of_mem hpE, sub_self]
      · rw [indicator_of_notMem hpE, hfp (by simp [hpA, hpE]), sub_zero]
    · filter_upwards [h, hW.sub_ae f f₁] with ω h3 h4
      rw [h3, h4]
  have : X = fun ω => (X ω - W f₁ ω) + W f₁ ω := by funext ω; ring
  rw [this]
  exact Measurable.add (hm2.mono le_sup_left le_rfl) (hm1.mono le_sup_right le_rfl)

/-! ### The regions of different labels -/

section Regions

variable {R : ℝ} {b₀ L J₁ N : ℕ} {z : Fin N → Space d}

theorem two_rpow_add_nat (a : ℝ) (n : ℕ) : (2 : ℝ) ^ (a - n) = (2 : ℝ) ^ a * (1 / 2) ^ n := by
  rw [Real.rpow_sub two_pos, Real.rpow_natCast, one_div, inv_pow, div_eq_mul_inv]

theorem level_le (hL : b₀ + 12 ≤ L) (hJ : L - b₀ ≤ J₁) {i i' : ℕ} (h : i < i') :
    J₁ + i * L + b₀ ≤ J₁ + i' * L - (L - b₀) := by
  have h1 : (i + 1) * L ≤ i' * L := Nat.mul_le_mul_right _ h
  have h2 : (i + 1) * L = i * L + L := by ring
  omega

theorem disjoint_coarseRegion (hL : b₀ + 12 ≤ L) (hJ : L - b₀ ≤ J₁) {i i' : Fin N} (h : i < i') :
    Disjoint (coarseRegion R b₀ (L - b₀) (z i) (J₁ + i * L)) (coarseRegion R b₀ (L - b₀) (z i') (J₁ + i' * L)) := by
  refine Set.disjoint_left.2 fun p hp hp' => ?_
  have h1 := hp.1.1
  have h2 := hp'.1.2
  have h3 : (2 : ℝ) ^ (-((J₁ + i' * L - (L - b₀) : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-((J₁ + i * L : ℕ) : ℝ) - b₀) := by
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have h4 : ((J₁ + i * L + b₀ : ℕ) : ℝ) ≤ ((J₁ + i' * L - (L - b₀) : ℕ) : ℝ) :=
      Nat.cast_le.2 (level_le hL hJ (Fin.lt_def.1 h))
    rw [Nat.cast_add _ b₀] at h4
    linarith
  linarith

theorem disjoint_labelRegion (hR : 1 ≤ R) (hb₀ : R * (2 : ℝ) ^ (-(b₀ : ℝ)) ≤ (2 : ℝ) ^ (-(9 : ℝ)))
    (hL : b₀ + 12 ≤ L) (hJ : L - b₀ ≤ J₁)
    (hz : ∀ i i' : Fin N, i < i' → z i' ∈ cbox (z i) ((2 : ℝ) ^ (-(8 : ℝ)) * (2 : ℝ) ^ (-((J₁ + i * L : ℕ) : ℝ))))
    (i i' : Fin N) :
    Disjoint (coarseRegion R b₀ (L - b₀) (z i) (J₁ + i * L)) (labelRegion b₀ (z i') (J₁ + i' * L)) := by
  refine Set.disjoint_left.2 fun p hp hp' => ?_
  have h1 := hp.1.1
  have h2 := hp'.1.2
  rcases le_or_gt i i' with h | h
  · have h3 : (2 : ℝ) ^ (-((J₁ + i' * L : ℕ) : ℝ) - b₀) ≤ (2 : ℝ) ^ (-((J₁ + i * L : ℕ) : ℝ) - b₀) := by
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have h4 : ((J₁ + i * L : ℕ) : ℝ) ≤ ((J₁ + i' * L : ℕ) : ℝ) :=
        Nat.cast_le.2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Fin.le_def.1 h)) _)
      linarith
    linarith
  · refine hp'.2.2 fun k => ?_
    have hb := level_le hL hJ (Fin.lt_def.1 h)
    set a := (2 : ℝ) ^ (-((J₁ + i' * L : ℕ) : ℝ)) with ha
    have ha0 : 0 < a := Real.rpow_pos_of_pos two_pos _
    have hp2 : |p.2 k - z i k| ≤ _ := hp.2 k
    have hz2 : |z i k - z i' k| ≤ (2 : ℝ) ^ (-(8 : ℝ)) * a := hz i' i h k
    have e1 : (2 : ℝ) ^ (-((J₁ + i * L - (L - b₀) : ℕ) : ℝ)) ≤ a * (2 : ℝ) ^ (-(b₀ : ℝ)) := by
      rw [ha, ← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have h4 := Nat.cast_le (α := ℝ) |>.2 hb
      rw [Nat.cast_add _ b₀] at h4
      linarith
    have e2 : (2 : ℝ) ^ (-((J₁ + i * L : ℕ) : ℝ)) ≤ a * (1 / 4096) := by
      have h5 : J₁ + i' * L + 12 ≤ J₁ + i * L := by omega
      have h6 : ((J₁ + i' * L : ℕ) : ℝ) + 12 ≤ ((J₁ + i * L : ℕ) : ℝ) := by exact_mod_cast h5
      calc (2 : ℝ) ^ (-((J₁ + i * L : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-((J₁ + i' * L : ℕ) : ℝ) - (12 : ℕ)) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast at h6 ⊢; linarith)
        _ = _ := by rw [two_rpow_add_nat]; norm_num [ha]
    have n9 : (2 : ℝ) ^ (-(9 : ℝ)) = 1 / 512 := by
      rw [Real.rpow_neg two_pos.le, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    have n8 : (2 : ℝ) ^ (-(8 : ℝ)) = 1 / 256 := by
      rw [Real.rpow_neg two_pos.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    have n5 : (2 : ℝ) ^ (-(5 : ℝ)) = 1 / 32 := by
      rw [Real.rpow_neg two_pos.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    rw [n9] at hb₀
    rw [n8] at hz2
    rw [n5]
    have e3 : R * (2 : ℝ) ^ (-((J₁ + i * L - (L - b₀) : ℕ) : ℝ)) ≤ a * (1 / 512) :=
      calc _ ≤ R * (a * (2 : ℝ) ^ (-(b₀ : ℝ))) := by gcongr
        _ = a * (R * (2 : ℝ) ^ (-(b₀ : ℝ))) := by ring
        _ ≤ _ := by gcongr
    have h7 := abs_sub_le (p.2 k) (z i k) (z i' k)
    linarith

end Regions

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- **Lemma 9.10 (a)** for the events `𝓑_j^ε`: they are independent. -/
theorem measure_biInter_label (S : Setup K P) {b₀ L J₁ N : ℕ} (hb₀ : IsBaseShift K b₀) (hL : b₀ + 12 ≤ L)
    (hJ : L - b₀ ≤ J₁) (z : Fin N → Space d)
    (hz : ∀ i i' : Fin N, i < i' → z i' ∈ cbox (z i) ((2 : ℝ) ^ (-(8 : ℝ)) * (2 : ℝ) ^ (-((J₁ + i * L : ℕ) : ℝ))))
    (mY : Fin N → MeasurableSpace Ω) (hmY : ∀ i, mY i ≤ mΩ)
    (hind : iIndep (fun o : Option (Fin N) => o.elim
        (noiseBlockSigma P S.W ((Ioi (0 : ℝ) ×ˢ univ) \ ⋃ i : Fin N, labelRegion b₀ (z i) (J₁ + i * L)))
        fun i => noiseBlockSigma P S.W (labelRegion b₀ (z i) (J₁ + i * L)) ⊔ mY i) P)
    (Bε : Fin N → Set Ω)
    (hB : ∀ i : Fin N, DeterminedBy P (mY i ⊔
        (⨆ (l : ℝ) (_ : 0 ≤ l) (x ∈ (annA : Set (Space d))), MeasurableSpace.comap
          (S.H ((J₁ + i * L - (L - b₀) : ℕ) : ℝ) ((J₁ + i * L : ℕ) + l)
            (z i + (2 : ℝ) ^ (-((J₁ + i * L : ℕ) : ℝ)) • x)) inferInstance) ⊔
        ⨆ x ∈ cbox (0 : Space d) 17, MeasurableSpace.comap
          (S.H ((J₁ + i * L - (L - b₀) : ℕ) : ℝ) ((J₁ + i * L : ℕ) : ℝ)
            (z i + (2 : ℝ) ^ (-((J₁ + i * L : ℕ) : ℝ)) • x)) inferInstance) (Bε i))
    (I : Finset (Fin N)) : P (⋂ i ∈ I, Bε i) = ∏ i ∈ I, P (Bε i) := by
  have := S.isProbabilityMeasure
  obtain ⟨R, hR, hRb⟩ := hb₀
  have hle : ∀ A : Set (ℝ × Space d), noiseBlockSigma P S.W A ≤ mΩ := fun A => wnsComplete_le _ P
  have hE : iIndep (fun i : Fin N => noiseBlockSigma P S.W (coarseRegion R b₀ (L - b₀) (z i) (J₁ + i * L))) P := by
    refine iIndep_noiseBlockSigma S.whiteNoise _ fun i i' hii => ?_
    rcases lt_or_gt_of_ne hii with h | h
    · exact disjoint_coarseRegion hL hJ h
    · exact (disjoint_coarseRegion hL hJ h).symm
  have hsub : ∀ i : Fin N, noiseBlockSigma P S.W (coarseRegion R b₀ (L - b₀) (z i) (J₁ + i * L)) ≤
      noiseBlockSigma P S.W ((Ioi (0 : ℝ) ×ˢ univ) \ ⋃ i : Fin N, labelRegion b₀ (z i) (J₁ + i * L)) := by
    intro i
    have hss : coarseRegion R b₀ (L - b₀) (z i) (J₁ + i * L) ⊆
        (Ioi (0 : ℝ) ×ˢ univ) \ ⋃ i : Fin N, labelRegion b₀ (z i) (J₁ + i * L) := fun p hp =>
      ⟨⟨(Real.rpow_pos_of_pos two_pos _).trans hp.1.1, mem_univ _⟩, fun hU => by
        obtain ⟨i', hi'⟩ := mem_iUnion.1 hU
        exact Set.disjoint_left.1 (disjoint_labelRegion hR.1 hRb hL hJ hz i i') hp hi'⟩
    rintro A ⟨hA, B, hB, hAB⟩
    refine ⟨hA, B, ?_, hAB⟩
    refine (?_ : MeasurableSpace.comap (fullNoiseRestriction S.W _) MeasurableSpace.pi ≤ _) B hB
    refine Measurable.comap_le (@measurable_pi_iff _ _ _ (_) _ _ |>.2 fun f => ?_)
    have h0 : f.1 ∈ supportedNoiseVectors ((Ioi (0 : ℝ) ×ˢ univ) \ ⋃ i : Fin N, labelRegion b₀ (z i) (J₁ + i * L)) := by
      have h2 : ∀ᵐ p ∂(volume : Measure (ℝ × Space d)),
        p ∉ coarseRegion R b₀ (L - b₀) (z i) (J₁ + i * L) → f.1 p = 0 := f.2
      exact h2.mono fun p hp hn => hp fun h => hn (hss h)
    have h1 : Measurable[MeasurableSpace.comap (fullNoiseRestriction S.W
        ((Ioi (0 : ℝ) ×ˢ univ) \ ⋃ i : Fin N, labelRegion b₀ (z i) (J₁ + i * L))) MeasurableSpace.pi]
        (fullNoiseRestriction S.W ((Ioi (0 : ℝ) ×ˢ univ) \ ⋃ i : Fin N, labelRegion b₀ (z i) (J₁ + i * L))) :=
      comap_measurable _
    exact (measurable_pi_apply (⟨f.1, h0⟩ : supportedNoiseVectors _)).comp h1
  have hfin := iIndep_sup_of_option hind hE hsub (fun i => sup_le (hle _) (hmY i)) (hle _)
  choose B' hB' hBB' using hB
  have hmeas : ∀ i, MeasurableSet[(noiseBlockSigma P S.W (labelRegion b₀ (z i) (J₁ + i * L)) ⊔ mY i) ⊔
      noiseBlockSigma P S.W (coarseRegion R b₀ (L - b₀) (z i) (J₁ + i * L))] (B' i) := by
    intro i
    refine (?_ : _ ≤ (noiseBlockSigma P S.W (labelRegion b₀ (z i) (J₁ + i * L)) ⊔ mY i) ⊔
      noiseBlockSigma P S.W (coarseRegion R b₀ (L - b₀) (z i) (J₁ + i * L))) _ (hB' i)
    have hlt : J₁ + (i : ℕ) * L - (L - b₀) < J₁ + i * L := by omega
    have hlt' : ((J₁ + i * L - (L - b₀) : ℕ) : ℝ) < ((J₁ + i * L : ℕ) : ℝ) := Nat.cast_lt.2 hlt
    have hH : ∀ (t : ℝ) (x : Space d), ((J₁ + i * L - (L - b₀) : ℕ) : ℝ) < t → x ∈ cbox (0 : Space d) 17 →
        (t ≤ ((J₁ + i * L : ℕ) : ℝ) + b₀ ∨ x ∈ (annA : Set (Space d))) →
        MeasurableSpace.comap (S.H ((J₁ + i * L - (L - b₀) : ℕ) : ℝ) t
          (z i + (2 : ℝ) ^ (-((J₁ + i * L : ℕ) : ℝ)) • x)) inferInstance ≤
        (noiseBlockSigma P S.W (labelRegion b₀ (z i) (J₁ + i * L)) ⊔ mY i) ⊔
          noiseBlockSigma P S.W (coarseRegion R b₀ (L - b₀) (z i) (J₁ + i * L)) := by
      intro t x hst hx ht
      refine Measurable.comap_le ?_
      refine (measurable_sup_noise S.whiteNoise (measurableSet_coarseRegion R b₀ (L - b₀) (z i) (J₁ + i * L))
        (S.measurable_H hst.le _) (bandKer_eq_zero_off hR hRb (L - b₀) (z i) x (J₁ + i * L) hx ht)
        ((S.band _ t hst).ae_eq _)).mono ?_ le_rfl
      exact sup_le (le_sup_left.trans le_sup_left) le_sup_right
    refine sup_le (sup_le (le_sup_right.trans le_sup_left) ?_) ?_
    · refine iSup_le fun l => iSup_le fun hl => iSup_le fun x => iSup_le fun hx => ?_
      exact hH _ x (by linarith) (fun k => (hx.1 k).trans (by norm_num)) (Or.inr hx)
    · refine iSup_le fun x => iSup_le fun hx => ?_
      exact hH _ x hlt' hx (Or.inl (by linarith [(Nat.cast_nonneg b₀ : (0 : ℝ) ≤ b₀)]))
  calc P (⋂ i ∈ I, Bε i) = P (⋂ i ∈ I, B' i) :=
        measure_congr (Finset.eventuallyEqSet_iInter I fun i _ => hBB' i)
    _ = ∏ i ∈ I, P (B' i) := (iIndep_iff _ _).1 hfin I fun i _ => hmeas i
    _ = _ := Finset.prod_congr rfl fun i _ => (measure_congr (hBB' i)).symm

end NonposCharge.Proofs
