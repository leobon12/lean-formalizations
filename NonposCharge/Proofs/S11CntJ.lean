import NonposCharge.Proofs.S11CntI

/-!
# Proposition 11.17 (`prop:count`), part B5: good sub-labels of windows

`contract_windows` and `noise_windows`: the events of Step 2 for windows, for all centers in `C_12`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Cnt
open NonposCharge.Proofs.Sys NonposCharge.Proofs.Den NonposCharge.Proofs.Con

variable {d : ℕ}

/-- The union over the sequences of centers. -/
theorem union_centers {X : Type*} [MeasurableSpace X] {P : Measure X} {R m : ℕ} (hR : 1 ≤ R) {q : ℕ → Space d → X → Prop} {a c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y : Space d, P {p | a < (Set.ncard {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ q j (centerAt j y) p} : ℝ)} ≤ ENNReal.ofReal c) :
    P {p | ¬ ∀ x ∈ cbox (0 : Space d) R, (Set.ncard {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ q j (centerAt j x) p} : ℝ) ≤ a} ≤ ENNReal.ofReal ((2 : ℝ) ^ (12 * d) * R ^ d * 2 ^ (d * (2 * m)) * c) := by
  have hsub : {p | ¬ ∀ x ∈ cbox (0 : Space d) R, (Set.ncard {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ q j (centerAt j x) p} : ℝ) ≤ a} ⊆
      ⋃ v ∈ Cor.idxBox d R (2 * m), {p | a < (Set.ncard {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ q j (centerAt j (Cor.gpt (2 * m) v)) p} : ℝ)} := by
    intro p hp
    obtain ⟨x, hx, hxp⟩ : ∃ x ∈ cbox (0 : Space d) R, a < (Set.ncard {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ q j (centerAt j x) p} : ℝ) := by simpa using hp
    refine mem_iUnion₂.2 ⟨Cor.idx (2 * m) x, Cor.idx_mem hx, hxp.trans_eq ?_⟩
    congr 2
    ext j
    refine and_congr_right fun _ => and_congr_right fun h5 => ?_
    rw [Cor.centerAt_gpt h5 x]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun v _ => h _).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Cor.card_idxBox hR _) hc)

/-- The counting events are universally measurable. -/
theorem um_centers {X : Type*} [MeasurableSpace X] {G : ℕ → Space d → Set X} (μ : Measure X) (hG : ∀ j z, NullMeasurableSet (G j z) μ) (m : ℕ) (a : ℝ) (S : Set (Space d)) :
    NullMeasurableSet {t | ∀ x ∈ S, (Set.ncard {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ t ∈ G j (centerAt j x)} : ℝ) ≤ a} μ := by
  classical
  have hfin : ∀ (x : Space d) (t : X), {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ t ∈ G j (centerAt j x)}.Finite := fun x t => (Set.finite_Icc m (2 * m)).subset fun _ h => ⟨h.1, h.2.1⟩
  have hone : ∀ x : Space d, NullMeasurableSet {t | (Set.ncard {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ t ∈ G j (centerAt j x)} : ℝ) ≤ a} μ := fun x => by
    have h : {t | (Set.ncard {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ t ∈ G j (centerAt j x)} : ℝ) ≤ a} = ⋃ (s : Finset ℕ) (_ : (s.card : ℝ) ≤ a), ⋂ (j : ℕ) (_ : m ≤ j ∧ j ≤ 2 * m ∧ j ∉ s),
        (G j (centerAt j x))ᶜ := by
      ext t
      simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, exists_prop]
      constructor
      · intro h
        refine ⟨(hfin x t).toFinset, by rwa [← Set.ncard_eq_toFinset_card _ (hfin x t)], fun j hj hn => ?_⟩
        exact hj.2.2 ((hfin x t).mem_toFinset.2 ⟨hj.1, hj.2.1, hn⟩)
      · rintro ⟨s, hs, h⟩
        refine le_trans (Nat.cast_le.2 ?_) hs
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard (fun j hj => ?_) s.finite_toSet
        by_contra hn
        exact h j ⟨hj.1, hj.2.1, fun hjs => hn (Finset.mem_coe.2 hjs)⟩ hj.2.2
    rw [h]
    exact NullMeasurableSet.iUnion fun s => NullMeasurableSet.iUnion fun _ => NullMeasurableSet.iInter fun j => null_imp _ fun _ => (hG j _).compl
  have h : {t | ∀ x ∈ S, (Set.ncard {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ t ∈ G j (centerAt j x)} : ℝ) ≤ a} = ⋂ (v : Zd d) (_ : v ∈ Cor.idx (2 * m) '' S),
      {t | (Set.ncard {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ t ∈ G j (centerAt j (Cor.gpt (2 * m) v))} : ℝ) ≤ a} := by
    have hx : ∀ (x : Space d) t, {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ t ∈ G j (centerAt j x)} = {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ t ∈ G j (centerAt j (Cor.gpt (2 * m) (Cor.idx (2 * m) x)))} := fun x t => by
      ext j
      refine and_congr_right fun _ => and_congr_right fun h2 => ?_
      rw [← Cor.centerAt_gpt h2 x]
    ext t
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · rintro h _ ⟨x, hxS, rfl⟩
      rw [← hx]; exact h x hxS
    · intro h x hxS
      rw [hx]; exact h _ ⟨x, hxS, rfl⟩
  rw [h]
  exact NullMeasurableSet.iInter fun v => null_imp _ fun _ => hone _

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {v : ℕ → TestNoise d} {AP ℓ₀ ε₀ : ℝ} {O : Type*} {A : ScaleData d O}

/-- The pair of a sub-label on `𝐀`, as a Borel function of the triple. -/
def prS (ξ : ℝ) (κ : ℕ → PosReal) (z : Space d) (j : ℕ) (t : Win.TC d) : FamA d := fun F => ((Win.subM ξ κ z j t).2.1 F.1, (Win.subM ξ κ z j t).2.2 F.1)

omit [NeZero d] in
theorem measurable_prS (ξ : ℝ) (κ : ℕ → PosReal) (z : Space d) (j : ℕ) : Measurable (prS ξ κ z j : Win.TC d → FamA d) :=
  measurable_pi_iff.2 fun F => ((measurable_pi_apply F.1).comp (measurable_fst.comp (measurable_snd.comp (Win.measurable_subM ξ κ z j)))).prodMk
    ((measurable_pi_apply F.1).comp (measurable_snd.comp (measurable_snd.comp (Win.measurable_subM ξ κ z j))))

omit [NeZero d] in
theorem prS_eq (ξ : ℝ) (κ : ℕ → PosReal) (z : Space d) (j : ℕ) {t : Win.TC d} (h : Win.Reg t) :
    prS ξ κ z j t = annPair (Win.subC ξ κ z j t).2.1 (Win.subC ξ κ z j t).2.2 := by
  funext F
  rw [prS, ← Win.iT_subC ξ κ z j h]
  rfl

theorem contract_windows (hd : 3 ≤ d) (hξ : 0 < ξ) (hA : IsScaleFamily K ξ A) (hv : ∀ i, NonposCharge.IsBump ((v i).T K)) (hε : 0 < ε₀) {M : ℕ} (hM : 2 ≤ M) {b₀ b : ℕ} {ϑ B p₀ a₀ : ℝ} (hb : 1 ≤ b)
    (hden : DensP K b₀ ϑ B b p₀ A ξ) (ha₀ : 1 ≤ a₀) (hp₀ : 0 < p₀) {Bd : Set O}
    (hc : ∀ ω (V : A.Field K ω), (A.law ω).map (V.coarseC b) (clB d a₀)ᶜ ≤ ENNReal.ofReal (p₀ / 2))
    (hBd : ∀ ω, ω ∉ Bd → A.law ω {p | NC K ξ v AP ℓ₀ ε₀ M (a₀ + 1) p.2.1 p.2.2} ≤ ENNReal.ofReal (p₀ / 2)) {ω : O} (hω : ω ∈ Win.goodO A) (V : A.Field K ω) (b' m : ℕ) (hm : b + b₀ ≤ m) :
    V.windowLaw b' {p | ¬ ∀ x ∈ cbox (0 : Space d) 12, (Set.ncard {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ ¬ A.shift^[j] ω ∈ Bd ∧
      ¬ IsContracted K ξ v AP ℓ₀ ε₀ M (V.subTriple ξ p (centerAt j x) j).2.1 (V.subTriple ξ p (centerAt j x) j).2.2} : ℝ) ≤ ϑ * m} ≤
      ENNReal.ofReal ((2 : ℝ) ^ (12 * d) * (12 : ℕ) ^ d * 2 ^ (d * (2 * m)) * ((b + b₀ : ℕ) * (3 * (2 : ℝ) ^ (-(B * m))))) := by
  obtain ⟨ω', rfl⟩ := hω.2 b'
  obtain ⟨V'⟩ := hA.nonempty_field ω'
  obtain ⟨S₀, hSu₀, hS₀⟩ := exists_ncSet (AP := AP) (ℓ₀ := ℓ₀) (by omega : 2 ≤ d) hξ.le hv hε hM (a := 0) le_rfl
  obtain ⟨S₁, hSu₁, hS₁⟩ := exists_ncSet (AP := AP) (ℓ₀ := ℓ₀) (by omega : 2 ≤ d) hξ.le hv hε hM (a := 1) zero_le_one
  have hlab := contract_label hd hξ hA hv hε hM hb hden hSu₁ hS₀ hS₁ (Bd := Bd) (fun ω₁ V₁ h => by
    obtain ⟨V₂⟩ := hA.nonempty_field (A.shift^[b] ω₁)
    exact label_nc hd hξ hA hSu₁ hS₁ V₁ b V₂ (window_nc hd hξ hA hv hε hM ha₀ hp₀ V₂ b (hc _ V₂) (hBd _ h))) ω' V' (b' + m) m hm (Nat.le_add_left m b')
  let κ : ℕ → PosReal := (A.kD · (A.shift^[b'] ω'))
  let Q : Win.TC d → Prop := fun t => ∀ x ∈ cbox (0 : Space d) ((12 : ℕ) : ℝ), (Set.ncard {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ t ∈ {t | ¬ A.shift^[j] (A.shift^[b'] ω') ∈ Bd ∧ prS ξ κ (centerAt j x) j t ∈ S₀}} : ℝ) ≤ ϑ * m
  have h : V.windowLaw b' {p | ¬ Q (Win.winC V ξ p)} = A.law ω' {p | ¬ Q (Win.labC V' ξ 0 b' p)} :=
    Win.transfer hd hξ.le hA b' V' V (T := {t | Q t}) (fun μ _ => um_centers μ (G := fun j z => {t | ¬ A.shift^[j] (A.shift^[b'] ω') ∈ Bd ∧ prS ξ κ z j t ∈ S₀})
      (fun j z => by
        by_cases hb : A.shift^[j] (A.shift^[b'] ω') ∈ Bd
        · rw [show {t | ¬ A.shift^[j] (A.shift^[b'] ω') ∈ Bd ∧ prS ξ κ z j t ∈ S₀} = ∅ from eq_empty_iff_forall_notMem.2 fun t ht => ht.1 hb]
          exact MeasurableSet.empty.nullMeasurableSet
        · convert Win.um_preimage (measurable_prS ξ κ z j) (fun ν _ => hSu₀ ν) μ using 1
          ext t; exact and_iff_right hb) m _ _) (Q := Q) fun t _ => Iff.rfl
  have h1 : V.windowLaw b' {p | ¬ ∀ x ∈ cbox (0 : Space d) 12, (Set.ncard {j : ℕ | m ≤ j ∧ j ≤ 2 * m ∧ ¬ A.shift^[j] (A.shift^[b'] ω') ∈ Bd ∧
      ¬ IsContracted K ξ v AP ℓ₀ ε₀ M (V.subTriple ξ p (centerAt j x) j).2.1 (V.subTriple ξ p (centerAt j x) j).2.2} : ℝ) ≤ ϑ * m} ≤ V.windowLaw b' {p | ¬ Q (Win.winC V ξ p)} := by
    refine measure_mono_ae ?_
    filter_upwards [Win.ae_reg_win (ξ := ξ) hA V b'] with p hp h2 h3
    refine h2 fun x hx => le_trans (le_of_eq ?_) (h3 x (by exact_mod_cast hx))
    congr 2
    ext j
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    have hr := hp.sub ξ κ (centerAt j x) j
    rw [prS_eq ξ κ _ j hp, hS₀ _ _ hr.1 hr.2]
    exact (nc_zero hr.1 hr.2).symm
  refine h1.trans (h.le.trans ((measure_mono_ae ?_).trans (union_centers (P := A.law ω') (R := 12) (m := m) (a := ϑ * m) (by norm_num)
    (q := fun j z p => ¬ A.shift^[j] (A.shift^[b'] ω') ∈ Bd ∧ labPair A ξ ω' V'.1 ((2 : ℝ) ^ (-(b' : ℝ)) • z) (b' + j) p ∈ S₀) (by positivity) fun y => ?_)))
  · filter_upwards [Win.ae_reg_lab (ξ := ξ) hA V' 0 b'] with p hp h2 h3
    refine h2 fun x hx => le_trans (le_of_eq ?_) (h3 x hx)
    congr 2
    ext j
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [prS_eq ξ κ _ j hp, Win.sub_lab hA V' b' j (centerAt j x) (hω.1 j) p]
    exact Iff.rfl
  · refine le_trans (measure_mono fun p hp => ?_) (hlab ((2 : ℝ) ^ (-(b' : ℝ)) • y))
    rw [mem_ofPred_eq] at hp ⊢
    refine lt_of_lt_of_le hp (Nat.cast_le.2 ?_)
    rw [← Set.ncard_image_of_injective _ (add_right_injective b')]
    refine Set.ncard_le_ncard ?_ ((Set.finite_Icc (b' + m) (b' + m + m)).subset fun j h => ⟨h.1, h.2.1⟩)
    rintro _ ⟨j, ⟨h1, h2, h3, h4⟩, rfl⟩
    refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩
    · dsimp only
      rwa [Nat.add_comm b' j, Function.iterate_add_apply]
    · rw [Win.centerAt_scaled] at h4
      exact h4

end NonposCharge.Proofs.Cnt
