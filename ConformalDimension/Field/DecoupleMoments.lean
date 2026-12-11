import ConformalDimension.Field.DecoupleModulus

/-!
# Band decomposition and coarse exponential moments (blueprint B Lemma B5.1(d), Proposition B5.3, packet PB6)

* **B5.1(d)** (`coarseField_eq_add_ae`, `coarseField_eq_sum_bandField_ae`, `iIndepFun_bandField`): for cutoffs
  `c_0 ≤ … ≤ c_{n−1}`, almost surely `G^c_{[c_i,∞)} = Σ_{i ≤ k < n} H^⊥_{B_k}` as continuous functions, with the bands
  `B_k = [c_k, c_{k+1})` (`k + 1 < n`), `B_{n−1} = [c_{n−1}, ∞)` (`bandSet`); the band fields are mutually independent
  (orthogonal white-noise vectors) and vanish at `0` (`bandField_zero_ae`).
* **B5.3** (`lintegral_exp_sum_supAbs_coarseField_le`, sorted scales; `lintegral_exp_sum_supAbs_coarseField_le_finset`,
  pairwise separated scales): for scales with gaps `≥ 1`, cutoffs `b_i = r₀ e^{t_i}` and the balls
  `B̄(0, ρ₂ e^{t_i})`, `E exp(β Σ_i sup_{B̄(0, ρ₂ e^{t_i})} |G^c_{b_i}|) ≤ C^m`, `C = coarseMomentConst d β (ρ₂/r₀)`.

**[CHANGED]** Proof of B5.3: instead of unit bands and the random constants `L_j`, the bands are adapted to the given
scales; `Σ_i sup |G^c_{b_i}| ≤ Σ_k T_k` with `T_k = Σ_{i ≤ k} sup_{B̄(0,ρ₂e^{t_i})} |H^⊥_{B_k}|`, the `T_k` are
independent, and `E e^{β T_k} ≤ C` by Jensen's inequality with geometric weights and the per-ball sub-Gaussian bound
(B5.2, `lintegral_exp_supAbs_bandField_le`), using `B̄(0, ρ₂ e^{t_i}) ⊆ B̄(0, (ρ₂/r₀) e^{-(k-i)} b_k)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace ConformalDimension.Field

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-! ## The two-band split and the band decomposition (B5.1(d)) -/

theorem bandField_eq_coarseField (b : ℝ) : bandField P W (Ici b) = coarseField (d := d) P W b := rfl

/-- **Two-band split**: for `0 < a ≤ b`, a.s. `G^c_a = H^⊥_{[a,b)} + G^c_b` as continuous functions. -/
theorem coarseField_eq_add_ae (hW : IsWhiteNoise P W) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∀ᵐ ω ∂P, coarseField (d := d) P W a ω = bandField P W (Ico a b) ω + coarseField P W b ω := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hsplit : ∀ x : Rd d, bandResVec (Ici a) x = bandResVec (Ico a b) x + bandResVec (Ici b) x := fun x => by
    rw [← Ico_union_Ici_eq_Ici hab]
    exact bandResVec_union measurableSet_Ico measurableSet_Ici ha Ico_subset_Ici_self
      (Ici_subset_Ici.2 hab) ((Iio_disjoint_Ici le_rfl).mono_left Ico_subset_Iio_self) x
  have hpt : ∀ x : Rd d, (fun ω => coarseField P W a ω x) =ᵐ[P]
      fun ω => (bandField P W (Ico a b) ω + coarseField P W b ω) x := fun x => by
    filter_upwards [bandField_ae hW measurableSet_Ici ha subset_rfl x,
      bandField_ae hW measurableSet_Ico ha Ico_subset_Ici_self x,
      bandField_ae hW measurableSet_Ici hb subset_rfl x,
      hW.add_ae (bandResVec (Ico a b) x) (bandResVec (Ici b) x)] with ω h1 h2 h3 h4
    rw [ContinuousMap.add_apply, ← bandField_eq_coarseField, ← bandField_eq_coarseField, h1, h2, h3, hsplit, h4]
  filter_upwards [ae_forall_eq_of_continuous (X := fun x ω => coarseField P W a ω x)
    (Y := fun x ω => (bandField P W (Ico a b) ω + coarseField P W b ω) x)
    (fun ω => (coarseField P W a ω).continuous)
    (fun ω => (bandField P W (Ico a b) ω + coarseField P W b ω).continuous) hpt] with ω hω
  exact ContinuousMap.ext hω

/-- The `k`-th band of `n` cutoffs `c`: `[c_k, c_{k+1})` below the top, `[c_k, ∞)` at the top. -/
def bandSet (n : ℕ) (c : ℕ → ℝ) (k : ℕ) : Set ℝ :=
  if k + 1 < n then Ico (c k) (c (k + 1)) else Ici (c k)

theorem measurableSet_bandSet (n : ℕ) (c : ℕ → ℝ) (k : ℕ) : MeasurableSet (bandSet n c k) := by
  unfold bandSet; split_ifs
  · exact measurableSet_Ico
  · exact measurableSet_Ici

theorem bandSet_subset_Ici (n : ℕ) (c : ℕ → ℝ) (k : ℕ) : bandSet n c k ⊆ Ici (c k) := by
  unfold bandSet; split_ifs
  · exact Ico_subset_Ici_self
  · exact subset_rfl

theorem bandSet_of_lt {n : ℕ} {c : ℕ → ℝ} {k : ℕ} (hk : k + 1 < n) : bandSet n c k = Ico (c k) (c (k + 1)) :=
  ite_eq_left hk

theorem bandSet_of_not_lt {n : ℕ} {c : ℕ → ℝ} {k : ℕ} (hk : ¬ k + 1 < n) : bandSet n c k = Ici (c k) :=
  ite_eq_right hk

/-- Monotone cutoffs: `c_i ≤ c_j` for `i ≤ j < n`. -/
theorem cutoff_mono {n : ℕ} {c : ℕ → ℝ} (hc : ∀ k, k + 1 < n → c k ≤ c (k + 1)) {i j : ℕ} (hij : i ≤ j)
    (hj : j < n) : c i ≤ c j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (hc j hj)

theorem disjoint_bandSet {n : ℕ} {c : ℕ → ℝ} (hc : ∀ k, k + 1 < n → c k ≤ c (k + 1)) {k k' : ℕ}
    (hkk' : k < k') (hk' : k' < n) : Disjoint (bandSet n c k) (bandSet n c k') := by
  rw [bandSet_of_lt (by omega : k + 1 < n)]
  refine Disjoint.mono_right ((bandSet_subset_Ici n c k').trans (Ici_subset_Ici.2 ?_))
    ((Iio_disjoint_Ici le_rfl).mono_left Ico_subset_Iio_self)
  exact cutoff_mono hc (by omega) hk'

/-- **B5.1(d), band decomposition of the coarse field**: for cutoffs `0 < c_0 ≤ … ≤ c_{n−1}` and `i < n`, a.s.
`G^c_{c_i} = Σ_{i ≤ k < n} H^⊥_{B_k}`. -/
theorem coarseField_eq_sum_bandField_ae (hW : IsWhiteNoise P W) {n : ℕ} {c : ℕ → ℝ}
    (hc0 : ∀ k, k < n → 0 < c k) (hc : ∀ k, k + 1 < n → c k ≤ c (k + 1)) {i : ℕ} (hi : i < n) :
    ∀ᵐ ω ∂P, coarseField (d := d) P W (c i) ω = ∑ k ∈ Finset.Ico i n, bandField P W (bandSet n c k) ω := by
  suffices h : ∀ m i, i + m + 1 = n → ∀ᵐ ω ∂P,
      coarseField (d := d) P W (c i) ω = ∑ k ∈ Finset.Ico i n, bandField P W (bandSet n c k) ω from
    h (n - 1 - i) i (by omega)
  intro m
  induction m with
  | zero =>
    intro i hi
    refine Eventually.of_forall fun ω => ?_
    rw [show Finset.Ico i n = {i} by rw [← hi]; simp, Finset.sum_singleton,
      bandSet_of_not_lt (by omega : ¬ i + 1 < n)]
    rfl
  | succ m ih =>
    intro i hi
    filter_upwards [coarseField_eq_add_ae (d := d) hW (hc0 i (by omega)) (hc i (by omega)),
      ih (i + 1) (by omega)] with ω h1 h2
    rw [h1, h2, Finset.sum_eq_sum_Ico_succ_bot (by omega : i < n), bandSet_of_lt (by omega : i + 1 < n)]

/-- **B5.1(d), independence of the bands**: the band fields `H^⊥_{B_k}` (`k < n`) are mutually independent. -/
theorem iIndepFun_bandField (hW : IsWhiteNoise P W) {n : ℕ} {c : ℕ → ℝ} (hc0 : ∀ k, k < n → 0 < c k)
    (hc : ∀ k, k + 1 < n → c k ≤ c (k + 1)) :
    iIndepFun (fun (k : Fin n) ω (x : Rd d) => bandField P W (bandSet n c k) ω x) P := by
  refine hW.iIndepFun_of_ae_eq (S := fun _ => Rd d)
    (fun (k : Fin n) (x : Rd d) => bandResVec (bandSet n c k) x) (fun k₁ k₂ hk x₁ x₂ => ?_)
    (X := fun (k : Fin n) (x : Rd d) ω => bandField P W (bandSet n c k) ω x)
    (fun k x => bandField_ae hW (measurableSet_bandSet n c k) (hc0 k k.2) (bandSet_subset_Ici n c k) x)
  have hm := fun k : Fin n => measurableSet_bandSet n c k
  have hs := fun k : Fin n => bandSet_subset_Ici n c k
  rcases lt_or_gt_of_ne hk with h | h
  · exact inner_bandResVec_eq_zero (hm k₁) (hm k₂) (hc0 k₁ k₁.2) (hc0 k₂ k₂.2) (hs k₁) (hs k₂)
      (disjoint_bandSet hc (Fin.lt_def.1 h) k₂.2) x₁ x₂
  · exact inner_bandResVec_eq_zero (hm k₁) (hm k₂) (hc0 k₁ k₁.2) (hc0 k₂ k₂.2) (hs k₁) (hs k₂)
      (disjoint_bandSet hc (Fin.lt_def.1 h) k₁.2).symm x₁ x₂

/-! ## Suprema along dense sequences (measurable functionals on all functions) -/

/-- `sup_n |g(u_n)|` along a dense sequence `u` of `K` (`0` for `K = ∅`): a measurable functional of `g : ℝ^d → ℝ`
equal to `sup_K |g|` for continuous `g`. -/
def seqSupAbs (K : Set (Rd d)) (g : Rd d → ℝ) : ℝ := by
  classical
  exact if h : K.Nonempty then
    (haveI : Nonempty K := h.to_subtype; ⨆ n, |g (TopologicalSpace.denseSeq K n)|) else 0

theorem measurable_seqSupAbs (K : Set (Rd d)) : Measurable (seqSupAbs K) := by
  classical
  unfold seqSupAbs
  split_ifs with h
  · have : Nonempty K := h.to_subtype
    exact Measurable.iSup fun n => (measurable_pi_apply _).abs
  · exact measurable_const

theorem seqSupAbs_coe {K : Set (Rd d)} (hK : IsCompact K) (f : C(Rd d, ℝ)) : seqSupAbs K f = supAbs K f := by
  classical
  unfold seqSupAbs
  split_ifs with h
  · have : Nonempty K := h.to_subtype
    exact (supAbs_eq_iSup_denseSeq hK f).symm
  · have : IsEmpty K := by rw [not_nonempty_iff_eq_empty.1 h]; exact Set.isEmpty_coe_sort.2 rfl
    rw [supAbs, Real.iSup_of_isEmpty]

/-! ## Jensen's inequality for exponential moments -/

/-- **Jensen with weights**: `E exp(Σ_i Y_i) ≤ Σ_i w_i E exp(Y_i / w_i)` for positive weights summing to `1`. -/
theorem lintegral_exp_sum_le_jensen {ι : Type*} (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 < w i)
    (hw1 : ∑ i ∈ s, w i = 1) {Y : ι → Ω → ℝ} (hY : ∀ i ∈ s, Measurable (Y i)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i ∈ s, Y i ω)) ∂P ≤
      ∑ i ∈ s, ENNReal.ofReal (w i) * ∫⁻ ω, ENNReal.ofReal (Real.exp (Y i ω / w i)) ∂P := by
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (∑ i ∈ s, Y i ω)) ≤
      ∑ i ∈ s, ENNReal.ofReal (w i) * ENNReal.ofReal (Real.exp (Y i ω / w i)) := by
    intro ω
    have e : ∑ i ∈ s, Y i ω = ∑ i ∈ s, w i • (Y i ω / w i) := Finset.sum_congr rfl fun i hi => by
      rw [smul_eq_mul, mul_div_cancel₀ _ (hw i hi).ne']
    have hJ := convexOn_exp.map_sum_le (t := s) (w := w) (p := fun i => Y i ω / w i)
      (fun i hi => (hw i hi).le) hw1 (fun i _ => mem_univ _)
    rw [e]
    refine (ENNReal.ofReal_le_ofReal hJ).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun i hi => smul_nonneg (hw i hi).le (Real.exp_pos _).le]
    refine le_of_eq (Finset.sum_congr rfl fun i hi => ?_)
    rw [smul_eq_mul, ENNReal.ofReal_mul (hw i hi).le]
  refine (lintegral_mono hpt).trans_eq ?_
  rw [lintegral_finsetSum _ fun i hi => (((hY i hi).div_const _).exp.ennreal_ofReal.const_mul _)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [lintegral_const_mul _ ((hY i hi).div_const _).exp.ennreal_ofReal]

/-! ## Proposition B5.3 -/

/-- `q = e^{-1/2}` and `Z∞ = Σ_j q^j = 1/(1 − q)`. -/
def geomQ : ℝ := Real.exp (-(1 / 2))

theorem geomQ_pos : 0 < geomQ := Real.exp_pos _

theorem geomQ_lt_one : geomQ < 1 := by
  unfold geomQ; rw [Real.exp_lt_one_iff]; norm_num

/-- The constant of B5.3: `3 exp(κ c + 16 L' c²)` with `c = β ρ / (1 − e^{-1/2})`, `ρ = ρ₂ / r₀`. -/
def coarseMomentConst (d : ℕ) (β ρ : ℝ) : ℝ :=
  3 * Real.exp (bandKappa d * (β * ρ / (1 - geomQ)) + 16 * bandL d * (β * ρ / (1 - geomQ)) ^ 2)

theorem coarseMomentConst_pos (β ρ : ℝ) : 0 < coarseMomentConst d β ρ := by
  unfold coarseMomentConst; positivity

/-- Consecutive gaps `≥ 1` give `t_i + (j − i) ≤ t_j`. -/
theorem le_of_consecutive {n : ℕ} {t : ℕ → ℝ} (ht : ∀ i, i + 1 < n → t i + 1 ≤ t (i + 1)) {i j : ℕ}
    (hij : i ≤ j) (hj : j < n) : t i + ((j - i : ℕ) : ℝ) ≤ t j := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have h1 := ih (by omega)
    have h2 := ht j hj
    have e : ((j + 1 - i : ℕ) : ℝ) = ((j - i : ℕ) : ℝ) + 1 := by
      rw [Nat.sub_add_comm hij]; push_cast; ring
    rw [e]
    linarith

/-- **The per-band moment** (Jensen + B5.2): with `T_k = Σ_{i ≤ k} sup_{B̄(0, ρ₂ e^{t_i})} |H^⊥_{B_k}|`,
`E exp(β T_k) ≤ C`. -/
theorem lintegral_exp_bandSum_le (hW : IsWhiteNoise P W) {n : ℕ} {t : ℕ → ℝ}
    (ht : ∀ i, i + 1 < n → t i + 1 ≤ t (i + 1)) {r₀ ρ₂ β : ℝ} (hr₀ : 0 < r₀) (hρ₂ : 0 < ρ₂) (hβ : 0 < β)
    {k : ℕ} (hk : k < n) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (β * ∑ i ∈ Finset.range (k + 1),
        supAbs (closedBall (0 : Rd d) (ρ₂ * Real.exp (t i)))
          (bandField P W (bandSet n (fun j => r₀ * Real.exp (t j)) k) ω))) ∂P ≤
      ENNReal.ofReal (coarseMomentConst d β (ρ₂ / r₀)) := by
  have := hW.isProbabilityMeasure
  set c : ℕ → ℝ := fun j => r₀ * Real.exp (t j) with hcdef
  set B : Set ℝ := bandSet n c k with hB
  have hBm : MeasurableSet B := measurableSet_bandSet n c k
  have hck : 0 < c k := by positivity
  have hBc : B ⊆ Ici (c k) := bandSet_subset_Ici n c k
  set q : ℝ := geomQ with hq
  have hq0 : 0 < q := geomQ_pos
  have hq1 : q < 1 := geomQ_lt_one
  set ρ : ℝ := ρ₂ / r₀ with hρ
  have hρ0 : 0 < ρ := div_pos hρ₂ hr₀
  set s : Finset ℕ := Finset.range (k + 1) with hs
  set Z : ℝ := ∑ i ∈ s, q ^ (k - i) with hZ
  have hZpos : 0 < Z := Finset.sum_pos (fun i _ => pow_pos hq0 _) ⟨k, Finset.mem_range.2 (by omega)⟩
  have hZle : Z ≤ 1 / (1 - q) := by
    have e : Z = ∑ j ∈ Finset.range (k + 1), q ^ j := by
      rw [hZ, hs]
      exact Finset.sum_range_reflect (fun j => q ^ j) (k + 1)
    rw [e, Finset.range_eq_Ico]
    have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := k + 1) hq0.le hq1
    rwa [pow_zero] at h
  set w : ℕ → ℝ := fun i => q ^ (k - i) / Z with hw
  have hwpos : ∀ i ∈ s, 0 < w i := fun i _ => div_pos (pow_pos hq0 _) hZpos
  have hw1 : ∑ i ∈ s, w i = 1 := by rw [hw, ← Finset.sum_div, div_self hZpos.ne']
  set X : ℕ → Ω → ℝ := fun i ω => supAbs (closedBall (0 : Rd d) (ρ₂ * Real.exp (t i))) (bandField P W B ω)
    with hX
  have hXm : ∀ i, Measurable (X i) := fun i =>
    (measurable_supAbs (isCompact_closedBall _ _)).comp (measurable_bandField hW hBm hck hBc)
  -- the radii: `B̄(0, ρ₂ e^{t_i}) ⊆ B̄(0, ρ q^{2(k−i)} c_k)`
  have hrad : ∀ i ∈ s, ρ₂ * Real.exp (t i) ≤ (ρ * q ^ (2 * (k - i))) * c k := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1 := le_of_consecutive ht hik hk
    have hq2 : q ^ (2 * (k - i)) = Real.exp (-((k - i : ℕ) : ℝ)) := by
      rw [hq, geomQ, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hq2, hρ, hcdef]
    have e : ρ₂ / r₀ * Real.exp (-((k - i : ℕ) : ℝ)) * (r₀ * Real.exp (t k)) =
        ρ₂ * Real.exp (t k - ((k - i : ℕ) : ℝ)) := by
      rw [sub_eq_add_neg, Real.exp_add]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hρ₂.le
  -- each term
  have hterm : ∀ i ∈ s, ∫⁻ ω, ENNReal.ofReal (Real.exp (β * X i ω / w i)) ∂P ≤
      ENNReal.ofReal (coarseMomentConst d β ρ) := by
    intro i hi
    set ρi : ℝ := ρ * q ^ (2 * (k - i)) with hρi
    have hρi0 : 0 < ρi := by positivity
    set l : ℝ := β / w i with hl
    have hl0 : 0 < l := div_pos hβ (hwpos i hi)
    have hmono : ∀ ω, ENNReal.ofReal (Real.exp (β * X i ω / w i)) ≤
        ENNReal.ofReal (Real.exp (l * supAbs (closedBall (0 : Rd d) (ρi * c k)) (bandField P W B ω))) := by
      intro ω
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      rw [hl, mul_div_right_comm, div_mul_eq_mul_div, mul_div_assoc]
      have h1 : X i ω ≤ supAbs (closedBall (0 : Rd d) (ρi * c k)) (bandField P W B ω) :=
        supAbs_mono (isCompact_closedBall _ _) (closedBall_subset_closedBall (hrad i hi)) _
      have h2 : 0 ≤ β / w i := (div_pos hβ (hwpos i hi)).le
      calc β * (X i ω / w i) = β / w i * X i ω := by ring
        _ ≤ β / w i * supAbs (closedBall (0 : Rd d) (ρi * c k)) (bandField P W B ω) :=
          mul_le_mul_of_nonneg_left h1 h2
    refine (lintegral_mono hmono).trans ((lintegral_exp_supAbs_bandField_le hW hBm hck hBc hρi0 hl0).trans
      (ENNReal.ofReal_le_ofReal ?_))
    -- `l ρ_i = β Z ρ q^{k−i} ≤ β ρ / (1 − q)`
    have hlρ : l * ρi = β * Z * ρ * q ^ (k - i) := by
      rw [hl, hw, hρi, pow_mul]
      field_simp
      ring
    have hlρ0 : 0 ≤ l * ρi := by positivity
    have hlρle : l * ρi ≤ β * ρ / (1 - q) := by
      rw [hlρ]
      have h1 : q ^ (k - i) ≤ 1 := pow_le_one₀ hq0.le hq1.le
      have h2 : Z * q ^ (k - i) ≤ 1 / (1 - q) :=
        (mul_le_of_le_one_right hZpos.le h1).trans hZle
      calc β * Z * ρ * q ^ (k - i) = β * ρ * (Z * q ^ (k - i)) := by ring
        _ ≤ β * ρ * (1 / (1 - q)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = β * ρ / (1 - q) := by ring
    unfold coarseMomentConst
    rw [← hq]
    have hκ := bandKappa_nonneg (d := d)
    have hL := bandL_pos (d := d)
    gcongr
  -- Jensen
  have hJ := lintegral_exp_sum_le_jensen (P := P) s hwpos hw1 (Y := fun i ω => β * X i ω)
    (fun i _ => (hXm i).const_mul β)
  have e : ∀ ω, β * ∑ i ∈ s, X i ω = ∑ i ∈ s, β * X i ω := fun ω => Finset.mul_sum _ _ _
  show ∫⁻ ω, ENNReal.ofReal (Real.exp (β * ∑ i ∈ s, X i ω)) ∂P ≤ _
  simp_rw [e]
  refine hJ.trans ?_
  calc ∑ i ∈ s, ENNReal.ofReal (w i) * ∫⁻ ω, ENNReal.ofReal (Real.exp (β * X i ω / w i)) ∂P
      ≤ ∑ i ∈ s, ENNReal.ofReal (w i) * ENNReal.ofReal (coarseMomentConst d β ρ) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_right (hterm i hi) _
    _ = ENNReal.ofReal (coarseMomentConst d β ρ) := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i hi => (hwpos i hi).le, hw1,
          ENNReal.ofReal_one, one_mul]

/-- **Proposition B5.3 (coarse exponential moments), sorted scales**: for scales `t_0, …, t_{n−1}` with consecutive
gaps `≥ 1`, cutoffs `b_i = r₀ e^{t_i}` and `β > 0`,
`E exp(β Σ_{i<n} sup_{B̄(0, ρ₂ e^{t_i})} |G^c_{b_i}|) ≤ C^n`, `C = coarseMomentConst d β (ρ₂/r₀)`. -/
theorem lintegral_exp_sum_supAbs_coarseField_le (hW : IsWhiteNoise P W) {n : ℕ} {t : ℕ → ℝ}
    (ht : ∀ i, i + 1 < n → t i + 1 ≤ t (i + 1)) {r₀ ρ₂ β : ℝ} (hr₀ : 0 < r₀) (hρ₂ : 0 < ρ₂) (hβ : 0 < β) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (β * ∑ i ∈ Finset.range n,
        supAbs (closedBall (0 : Rd d) (ρ₂ * Real.exp (t i))) (coarseField P W (r₀ * Real.exp (t i)) ω))) ∂P ≤
      ENNReal.ofReal (coarseMomentConst d β (ρ₂ / r₀)) ^ n := by
  have := hW.isProbabilityMeasure
  set c : ℕ → ℝ := fun j => r₀ * Real.exp (t j) with hcdef
  have hc0 : ∀ k, k < n → 0 < c k := fun k _ => by positivity
  have hc : ∀ k, k + 1 < n → c k ≤ c (k + 1) := fun k hk =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [ht k hk])) hr₀.le
  set K : ℕ → Set (Rd d) := fun i => closedBall (0 : Rd d) (ρ₂ * Real.exp (t i)) with hK
  have hKc : ∀ i, IsCompact (K i) := fun i => isCompact_closedBall _ _
  set Z : ℕ → Ω → C(Rd d, ℝ) := fun k => bandField P W (bandSet n c k) with hZ
  set T : ℕ → Ω → ℝ := fun k ω => ∑ i ∈ Finset.range (k + 1), supAbs (K i) (Z k ω) with hT
  -- pathwise bound `Σ_i sup |G^c_{b_i}| ≤ Σ_k T_k`
  have hdec : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range n,
      coarseField (d := d) P W (c i) ω = ∑ k ∈ Finset.Ico i n, Z k ω := by
    refine (Filter.eventually_all_finset _).2 fun i hi => ?_
    exact coarseField_eq_sum_bandField_ae hW hc0 hc (Finset.mem_range.1 hi)
  have hbound : ∀ᵐ ω ∂P, ∑ i ∈ Finset.range n, supAbs (K i) (coarseField (d := d) P W (c i) ω) ≤
      ∑ k ∈ Finset.range n, T k ω := by
    filter_upwards [hdec] with ω hω
    calc ∑ i ∈ Finset.range n, supAbs (K i) (coarseField P W (c i) ω)
        ≤ ∑ i ∈ Finset.range n, ∑ k ∈ Finset.Ico i n, supAbs (K i) (Z k ω) :=
          Finset.sum_le_sum fun i hi => by rw [hω i hi]; exact supAbs_sum_le _ (hKc i) _
      _ = ∑ k ∈ Finset.range n, T k ω := by
          rw [hT]
          refine Finset.sum_comm' fun i k => ?_
          simp only [Finset.mem_range, Finset.mem_Ico]
          omega
  -- independence of the `T_k`
  have hind : iIndepFun (fun (k : Fin n) ω => ENNReal.ofReal (Real.exp (β * T k ω))) P := by
    have h := iIndepFun_bandField (d := d) hW hc0 hc
    have h2 := h.comp (fun (k : Fin n) (g : Rd d → ℝ) =>
        ENNReal.ofReal (Real.exp (β * ∑ i ∈ Finset.range ((k : ℕ) + 1), seqSupAbs (K i) g)))
      (fun k => ((Finset.measurable_sum _ fun i _ => measurable_seqSupAbs (K i)).const_mul β).exp.ennreal_ofReal)
    have e : (fun (k : Fin n) ω => ENNReal.ofReal (Real.exp (β * T k ω))) = fun (k : Fin n) =>
        (fun (g : Rd d → ℝ) => ENNReal.ofReal (Real.exp (β * ∑ i ∈ Finset.range ((k : ℕ) + 1),
          seqSupAbs (K i) g))) ∘ fun ω (x : Rd d) => bandField P W (bandSet n c k) ω x := by
      funext k ω
      simp only [Function.comp_apply, hT, hZ]
      congr 3
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (seqSupAbs_coe (hKc i) _).symm
    rw [e]
    exact h2
  have hTm : ∀ k : Fin n, Measurable fun ω => ENNReal.ofReal (Real.exp (β * T k ω)) := fun k =>
    ((Finset.measurable_sum _ fun i _ => (measurable_supAbs (hKc i)).comp
      (measurable_bandField hW (measurableSet_bandSet n c k) (hc0 k k.2) (bandSet_subset_Ici n c k))).const_mul
        β).exp.ennreal_ofReal
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (β * ∑ i ∈ Finset.range n,
        supAbs (K i) (coarseField P W (c i) ω))) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (β * ∑ k ∈ Finset.range n, T k ω)) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hbound] with ω hω
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω hβ.le))
    _ = ∫⁻ ω, ∏ k : Fin n, ENNReal.ofReal (Real.exp (β * T k ω)) ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [← Fin.sum_univ_eq_sum_range (fun k => T k ω), Finset.mul_sum, Real.exp_sum,
          ENNReal.ofReal_prod_of_nonneg fun k _ => (Real.exp_pos _).le]
    _ = ∏ k : Fin n, ∫⁻ ω, ENNReal.ofReal (Real.exp (β * T k ω)) ∂P :=
        lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hind hTm
    _ ≤ ∏ _k : Fin n, ENNReal.ofReal (coarseMomentConst d β (ρ₂ / r₀)) :=
        Finset.prod_le_prod fun k _ => lintegral_exp_bandSum_le hW ht hr₀ hρ₂ hβ k.2
    _ = ENNReal.ofReal (coarseMomentConst d β (ρ₂ / r₀)) ^ n := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end ConformalDimension.Field
