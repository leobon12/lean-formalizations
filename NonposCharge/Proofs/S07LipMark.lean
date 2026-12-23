import NonposCharge.Proofs.S07LipKer
import NonposCharge.Checks.S07

/-!
# Lemma 7.5 (`lem:marklip`), part 2: comparison of `U^𝗐(G)`, `𝒥(G)` and `F` at two sequences of fields

`exists_sliceBound`: `S(τ)`, a bound for `|⟨v, k_{0,m+l,x} - k_{0,m,z}⟩|` for ALL `x ∈ 𝖶` with `x_i = τ`, with `∫_I S ≤ C |I| ‖v‖`. So `U^𝗐(G)` is Lipschitz
for every set `G`, and no measurable choice of points of `G` is needed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox isOpen_obox)
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- `q` with the `i`-th coordinate replaced by `τ` -/
def sec (i : Fin d) (q : Space d) (τ : ℝ) : Space d := q + (τ - q i) • EuclideanSpace.single i (1 : ℝ)

theorem sec_same (i : Fin d) (q : Space d) (τ : ℝ) : sec i q τ i = τ := by simp [sec]

theorem sec_ne {i j : Fin d} (h : j ≠ i) (q : Space d) (τ : ℝ) : sec i q τ j = q j := by simp [sec, h]

theorem sec_self {i : Fin d} {q : Space d} {τ : ℝ} (h : q i = τ) : sec i q τ = q := by simp [sec, h]

theorem continuous_coord (i : Fin d) : Continuous fun x : Space d => x i := by fun_prop

theorem norm_le_of_forall_abs_le {x : Space d} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |x i| ≤ c) : ‖x‖ ≤ √(d : ℝ) * c := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hc, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, c ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact h i) 2
    _ = _ := by simp

namespace Target

variable {m : ℕ} (w : Target d m)

theorem abs_sub_center_le {τ : ℝ} (h : τ ∈ Icc w.lo w.hi) : |τ - w.center w.dir| ≤ 3 / 4 * (2 : ℝ) ^ (-(m : ℝ)) := by
  have hr : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℝ)) := scale_pos _
  obtain ⟨h1, h2⟩ := h
  unfold Target.lo at h1
  unfold Target.hi at h2
  rw [abs_le]
  split_ifs at h1 h2 <;> constructor <;> linarith

theorem sec_mem_win {q : Space d} (hq : q ∈ w.win) {τ : ℝ} (h : τ ∈ Icc w.lo w.hi) : sec w.dir q τ ∈ w.win := by
  intro j
  by_cases hj : j = w.dir
  · subst hj
    rw [sec_same]
    exact (abs_sub_center_le w h).trans_lt (by linarith [scale_pos (-(m : ℝ))])
  · rw [sec_ne hj]; exact hq j

theorem norm_sub_center_le {x : Space d} (hx : x ∈ w.win) : ‖x - w.center‖ ≤ (√(d : ℝ) * 2) * (2 : ℝ) ^ (-(m : ℝ)) := by
  rw [mul_assoc]
  exact norm_le_of_forall_abs_le (mul_nonneg two_pos.le (scale_pos _).le) fun i => (hx i).le

end Target

theorem exists_sliceBound (K : NoiseKernel d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} (w : Target d m) (N : ℕ) (v : WhiteNoiseIndex d), ∃ S : ℝ → ℝ≥0∞, Measurable S ∧
      (∀ τ, ∀ x ∈ w.win, x w.dir = τ → ∀ l ≤ N, ENNReal.ofReal |⟪v, windowKer K m w.center l x⟫| ≤ S τ) ∧
      ∫⁻ τ in Icc w.lo w.hi, S τ ≤ ENNReal.ofReal (C * ‖v‖ * (w.hi - w.lo)) := by
  obtain ⟨C, hC, hG⟩ := abs_inner_windowKer_le K (ρ := √(d : ℝ) * 2) (by positivity)
  refine ⟨C + 5, by positivity, fun {m} w N v => ?_⟩
  obtain ⟨D, hDw, hDc, hD⟩ := (TopologicalSpace.IsSeparable.of_separableSpace w.win).exists_countable_dense_subset
  have := hDc.to_subtype
  set κ : D × Fin (N + 1) → ℝ → WhiteNoiseIndex d := fun p τ => windowKer K m w.center p.2 (sec w.dir p.1 τ) with hκ
  have hκc : ∀ p, Continuous (κ p) := fun p =>
    (continuous_windowKer K m w.center p.2).comp (by unfold sec; fun_prop)
  have hterm : ∀ p, Measurable fun τ => ENNReal.ofReal |⟪v, κ p τ⟫| := fun p =>
    (((innerSL ℝ v).continuous.comp (hκc p)).abs.measurable).ennreal_ofReal
  refine ⟨fun τ => ⨆ p, ENNReal.ofReal |⟪v, κ p τ⟫|, .iSup hterm, fun τ x hx hxτ l hl => ?_, ?_⟩
  · have hcl : IsClosed {q : Space d | ENNReal.ofReal |⟪v, windowKer K m w.center l (sec w.dir q τ)⟫| ≤ ⨆ p, ENNReal.ofReal |⟪v, κ p τ⟫|} := by
      refine isClosed_le (ENNReal.continuous_ofReal.comp (((innerSL ℝ v).continuous.comp
        ((continuous_windowKer K m w.center l).comp ?_)).abs)) continuous_const
      unfold sec; fun_prop
    have h1 := closure_minimal (s := D) (fun q hq => by
      exact le_iSup (fun p => ENNReal.ofReal |⟪v, κ p τ⟫|) (⟨q, hq⟩, ⟨l, Nat.lt_succ_of_le hl⟩)) hcl (hD hx)
    rwa [mem_ofPred_eq, sec_self hxτ] at h1
  · have hr : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℝ)) := scale_pos _
    have hlen : 2 * (w.hi - w.lo) = (2 : ℝ) ^ (-(m : ℝ)) := by rw [w.hi_sub_lo]; ring
    simp_rw [iSup_eq_iSup_finset (fun p => ENNReal.ofReal |⟪v, κ p _⟫|), ← Finset.sup_eq_iSup]
    rw [lintegral_iSup_directed]
    · refine iSup_le fun J => ?_
      rw [mul_right_comm]
      refine lintegral_sup_inner_le v κ (fun p => (hκc p).stronglyMeasurable) J w.lo_lt_hi hC
        (B := 2 * √(((m + N : ℕ) : ℝ) * Real.log 2)) (fun p _ t => (norm_windowKer_le K m w.center p.2 _).trans ?_) ?_
      · refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg one_le_two))) two_pos.le
        exact_mod_cast Nat.add_le_add_left (Nat.lt_succ_iff.1 p.2.2) m
      · intro p _ p' _ s hs t ht hst
        have hsx := Target.sec_mem_win w (hDw p.1.2) hs
        have hty := Target.sec_mem_win w (hDw p'.1.2) ht
        have h1 : |s - t| ≤ ‖sec w.dir p.1 s - sec w.dir p'.1 t‖ := by
          have := PiLp.norm_apply_le (sec w.dir p.1 s - sec w.dir p'.1 t) w.dir
          rwa [PiLp.sub_apply, sec_same, sec_same, Real.norm_eq_abs] at this
        have h0 : 0 < |s - t| := abs_pos.2 (sub_ne_zero.2 hst)
        refine (hG m p.2 p'.2 w.center _ _ (Target.norm_sub_center_le w hsx) (Target.norm_sub_center_le w hty) fun h => ?_).trans ?_
        · rw [h, sub_self, norm_zero] at h1; exact h0.not_ge h1
        · have h2 : |s - t| ≤ w.hi - w.lo := abs_sub_le_iff.2 ⟨by linarith [hs.2, ht.1], by linarith [ht.2, hs.1]⟩
          rw [hlen, ← Real.log_div hr.ne' h0.ne']
          refine add_le_add le_rfl (max_le (Real.log_nonneg ((one_le_div h0).2 (by linarith))) ?_)
          exact Real.log_le_log (div_pos hr (h0.trans_le h1)) (div_le_div_of_nonneg_left hr.le h0 h1)
    · intro J
      simp_rw [Finset.sup_eq_iSup]
      exact (Measurable.iSup fun p => Measurable.iSup fun _ => hterm p).aemeasurable
    · exact Monotone.directed_le fun J J' h τ => Finset.sup_mono h

namespace Target

variable {m : ℕ} (w : Target d m)

/-- the integrand of `U^𝗐(G)` -/
def slice (α κ : ℝ) (f : ℕ → Space d → ℝ) (n : ℕ) (G : Set (Space d)) (τ : ℝ) : ℝ :=
  sInf (insert κ (w.barrier α f n '' {x | x ∈ G ∩ w.win ∧ x w.dir = τ}))

theorem mark_eq (α κ : ℝ) (f : ℕ → Space d → ℝ) (n : ℕ) (G : Set (Space d)) :
    w.mark α κ f n G = (∫⁻ τ in Icc w.lo w.hi, ENNReal.ofReal (Target.slice w α κ f n G τ)).toReal / (w.hi - w.lo) := rfl

theorem slice_lower {κ : ℝ} (hκ : 0 ≤ κ) (α : ℝ) (f : ℕ → Space d → ℝ) (n : ℕ) (G : Set (Space d)) (τ : ℝ) :
    0 ∈ lowerBounds (insert κ (w.barrier α f n '' {x | x ∈ G ∩ w.win ∧ x w.dir = τ})) := by
  rintro _ (rfl | ⟨x, -, rfl⟩)
  · exact hκ
  · exact w.barrier_nonneg _ _ _ _

theorem slice_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (α : ℝ) (f : ℕ → Space d → ℝ) (n : ℕ) (G : Set (Space d)) (τ : ℝ) : 0 ≤ Target.slice w α κ f n G τ :=
  le_csInf (insert_nonempty _ _) (Target.slice_lower w hκ α f n G τ)

theorem slice_le {κ : ℝ} (hκ : 0 ≤ κ) (α : ℝ) (f : ℕ → Space d → ℝ) (n : ℕ) (G : Set (Space d)) (τ : ℝ) : Target.slice w α κ f n G τ ≤ κ :=
  csInf_le ⟨0, Target.slice_lower w hκ α f n G τ⟩ (mem_insert _ _)

theorem slice_le_barrier {κ : ℝ} (hκ : 0 ≤ κ) (α : ℝ) (f : ℕ → Space d → ℝ) (n : ℕ) {G : Set (Space d)} {τ : ℝ} {x : Space d}
    (hx : x ∈ G ∩ w.win) (hτ : x w.dir = τ) : Target.slice w α κ f n G τ ≤ w.barrier α f n x :=
  csInf_le ⟨0, Target.slice_lower w hκ α f n G τ⟩ (mem_insert_of_mem _ (mem_image_of_mem _ ⟨hx, hτ⟩))

theorem lintegral_slice_le {κ : ℝ} (hκ : 0 ≤ κ) (α : ℝ) (f : ℕ → Space d → ℝ) (n : ℕ) (G : Set (Space d)) :
    ∫⁻ τ in Icc w.lo w.hi, ENNReal.ofReal (Target.slice w α κ f n G τ) ≤ ENNReal.ofReal (κ * (w.hi - w.lo)) := by
  refine (lintegral_mono fun τ => ENNReal.ofReal_le_ofReal (Target.slice_le w hκ α f n G τ)).trans_eq ?_
  rw [setLIntegral_const, Real.volume_Icc, ENNReal.ofReal_mul hκ]

/-- If `∫_I g ≤ ∫_I g' + c|I|` for the two integrands, then `U ≤ U' + c`. -/
theorem mark_le_add_of_lintegral {κ : ℝ} (hκ : 0 ≤ κ) {α : ℝ} {f f' : ℕ → Space d → ℝ} {n : ℕ} {G G' : Set (Space d)} {c : ℝ} (hc : 0 ≤ c)
    (h : ∫⁻ τ in Icc w.lo w.hi, ENNReal.ofReal (Target.slice w α κ f n G τ) ≤
      (∫⁻ τ in Icc w.lo w.hi, ENNReal.ofReal (Target.slice w α κ f' n G' τ)) + ENNReal.ofReal (c * (w.hi - w.lo))) :
    w.mark α κ f n G ≤ w.mark α κ f' n G' + c := by
  have hpos := sub_pos.2 w.lo_lt_hi
  have hfin := ((Target.lintegral_slice_le w hκ α f' n G').trans_lt ENNReal.ofReal_lt_top).ne
  rw [mark_eq, mark_eq, div_add' _ _ _ hpos.ne']
  refine div_le_div_of_nonneg_right ?_ hpos.le
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩) h).trans_eq ?_
  rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (mul_nonneg hc hpos.le)]

theorem barrier_le_add {α : ℝ} {f f' : ℕ → Space d → ℝ} {n : ℕ} {x : Space d} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ l ≤ n - m, |(f (m + l) x - f m w.center) - (f' (m + l) x - f' m w.center)| ≤ s) :
    w.barrier α f n x ≤ w.barrier α f' n x + s := by
  refine Finset.sup'_le _ _ fun l hl => ?_
  have h1 := Finset.le_sup' (fun l => max 0 (f' (m + l) x - f' m w.center - α * l * Real.log 2)) hl
  have h2 := (abs_le.1 (h l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)))).2
  have h3 := le_max_right 0 (f' (m + l) x - f' m w.center - α * l * Real.log 2)
  have h4 := le_max_left 0 (f' (m + l) x - f' m w.center - α * l * Real.log 2)
  refine max_le ?_ ?_ <;> unfold Target.barrier <;> linarith

/-- Comparison of `U^𝗐(G)` at two sequences. -/
theorem mark_le_add {κ : ℝ} (hκ : 0 ≤ κ) {α : ℝ} {f f' : ℕ → Space d → ℝ} {n : ℕ} {G : Set (Space d)} {c : ℝ} (hc : 0 ≤ c)
    {S : ℝ → ℝ≥0∞} (hS : Measurable S)
    (h : ∀ τ, ∀ x ∈ G ∩ w.win, x w.dir = τ → ∀ l ≤ n - m,
      ENNReal.ofReal |(f (m + l) x - f m w.center) - (f' (m + l) x - f' m w.center)| ≤ S τ)
    (hI : ∫⁻ τ in Icc w.lo w.hi, S τ ≤ ENNReal.ofReal (c * (w.hi - w.lo))) :
    w.mark α κ f n G ≤ w.mark α κ f' n G + c := by
  refine Target.mark_le_add_of_lintegral w hκ hc (le_trans ?_ (add_le_add le_rfl hI))
  rw [← lintegral_add_right _ hS]
  refine lintegral_mono fun τ => ?_
  rcases eq_or_ne (S τ) ∞ with hτ | hτ
  · simp [hτ]
  have hs : 0 ≤ (S τ).toReal := ENNReal.toReal_nonneg
  dsimp only
  rw [← ENNReal.ofReal_toReal hτ, ← ENNReal.ofReal_add (Target.slice_nonneg w hκ _ _ _ _ _) hs]
  refine ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.1 (le_csInf (insert_nonempty _ _) ?_))
  rintro _ (rfl | ⟨x, ⟨hx, hxτ⟩, rfl⟩)
  · linarith [Target.slice_le w hκ α f n G τ]
  · have h1 := Target.slice_le_barrier w hκ α f n hx hxτ
    have h2 := Target.barrier_le_add w (α := α) hs fun l hl => (ENNReal.ofReal_le_iff_le_toReal hτ).1 (h τ x hx hxτ l hl)
    linarith

end Target

/-! ### `len_{f,Φ}`, `𝒥` and `F` -/

theorem graphLen_le_of_abs_le {ξ : ℝ} (hξ : 0 ≤ ξ) (a : ℕ) {f f' : Space d → ℝ} {G : Set (Space d)} (hG : MeasurableSet G) {M : ℝ}
    (h : ∀ x ∈ G, |f x - f' x| ≤ M) : graphLen ξ a f G ≤ ENNReal.ofReal (Real.exp (ξ * M)) * graphLen ξ a f' G := by
  unfold graphLen
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hG fun x hx => ?_
  have hΦ : 0 ≤ phiW a x := zero_le_one.trans (le_max_left _ _)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_left_comm, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hΦ)
  have h1 := (abs_le.1 (h x hx)).2
  nlinarith

section Functionals

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem kHat_nonneg (S : Setup K P) (ξ η : ℝ) (M : MarkData d) : 0 ≤ S.kHat ξ η M := by
  have := S.one_le_sN ξ η M.n
  have := M.m.cast_nonneg (α := ℝ)
  unfold Setup.kHat; linarith

theorem markJ_le_of_le (S : Setup K P) {ξ : ℝ} (hξ : 0 < ξ) (η : ℝ) (a : ℕ) (M : MarkData d) {f f' : ℕ → Space d → ℝ} {G : Set (Space d)} {c : ℝ}
    (h : graphLen ξ a (f M.n) G ≤ ENNReal.ofReal (Real.exp c) * graphLen ξ a (f' M.n) G)
    (h₀ : M.lam * M.w₀.mark (alphaPar K ξ) (S.kHat ξ η M) f M.n G ≤ M.lam * M.w₀.mark (alphaPar K ξ) (S.kHat ξ η M) f' M.n G + c)
    (h₁ : M.lam * M.w₁.mark (alphaPar K ξ) (S.kHat ξ η M) f M.n G ≤ M.lam * M.w₁.mark (alphaPar K ξ) (S.kHat ξ η M) f' M.n G + c) :
    S.markJ ξ η a M f G ≤ ENNReal.ofReal (Real.exp c) * S.markJ ξ η a M f' G := by
  have key : ∀ {u u' : ℝ}, u ≤ u' + c → ENNReal.ofReal (S.envC ξ η M.n * Real.exp u) ≤
      ENNReal.ofReal (Real.exp c) * ENNReal.ofReal (S.envC ξ η M.n * Real.exp u') := fun {u u'} hu => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_left_comm, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (S.envC_pos hξ η M.n).le)
  unfold Setup.markJ
  rw [mul_add, mul_add]
  exact add_le_add (add_le_add h (key h₀)) (key h₁)

theorem le_markJ (S : Setup K P) {ξ : ℝ} (hξ : 0 < ξ) (η : ℝ) (a : ℕ) (M : MarkData d) (hM : 0 ≤ M.lam) (f : ℕ → Space d → ℝ) (G : Set (Space d)) :
    ENNReal.ofReal (2 * S.envC ξ η M.n) ≤ S.markJ ξ η a M f G := by
  have hC := (S.envC_pos hξ η M.n).le
  have key : ∀ w : Target d M.m, ENNReal.ofReal (S.envC ξ η M.n) ≤
      ENNReal.ofReal (S.envC ξ η M.n * Real.exp (M.lam * w.mark (alphaPar K ξ) (S.kHat ξ η M) f M.n G)) := fun w =>
    ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hC (Real.one_le_exp (mul_nonneg hM (w.mark_nonneg _ _ _ _ _))))
  rw [two_mul, ENNReal.ofReal_add hC hC]
  exact add_le_add ((key M.w₀).trans le_add_self) (key M.w₁)

theorem le_markF (S : Setup K P) {ξ : ℝ} (hξ : 0 < ξ) (η : ℝ) (a : ℕ) (M : MarkData d) (hM : 0 ≤ M.lam) (f : ℕ → Space d → ℝ) :
    ENNReal.ofReal (2 * S.envC ξ η M.n) ≤ S.markF ξ η a M f := le_iInf₂ fun G _ => le_markJ S hξ η a M hM f G

theorem markJ_lt_top (S : Setup K P) (ξ η : ℝ) (a : ℕ) (M : MarkData d) {f : ℕ → Space d → ℝ} {G : Set (Space d)}
    (h : graphLen ξ a (f M.n) G < ∞) : S.markJ ξ η a M f G < ∞ :=
  ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨h, ENNReal.ofReal_lt_top⟩, ENNReal.ofReal_lt_top⟩

theorem markF_lt_top (S : Setup K P) (ξ η : ℝ) (a : ℕ) (M : MarkData d) (f : ℕ → Space d → ℝ) : S.markF ξ η a M f < ∞ := by
  refine (iInf₂_le _ (ratSegGraphs_subset singleton_mem_ratSegGraphs)).trans_lt (markJ_lt_top S ξ η a M ?_)
  have := Measure.nullSingletonClass_hausdorff (Space d) one_pos
  rw [graphLen, Measure.restrict_singleton, measure_singleton]
  simp

theorem markF_le_of_le (S : Setup K P) {ξ η : ℝ} {a : ℕ} {M : MarkData d} {f f' : ℕ → Space d → ℝ} {c : ℝ}
    (h : ∀ G ∈ segGraphs d, S.markJ ξ η a M f G ≤ ENNReal.ofReal (Real.exp c) * S.markJ ξ η a M f' G) :
    S.markF ξ η a M f ≤ ENNReal.ofReal (Real.exp c) * S.markF ξ η a M f' := by
  have h0 := (ENNReal.ofReal_pos.2 (Real.exp_pos c)).ne'
  unfold Setup.markF
  simp only [ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  exact iInf₂_mono h

end Functionals

end NonposCharge.Proofs
