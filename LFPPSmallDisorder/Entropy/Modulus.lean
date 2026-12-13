import LFPPSmallDisorder.Defs.Lower
import LFPPSmallDisorder.Entropy.Packing
import HigherDimLFPP.Var.EnergyBall
import HigherDimLFPP.Var.Lemma22Family
import LQGDimension.Section2.Lemma23Aux
import LQGDimension.Gaussian.Concentration
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# E2 — The modulus of `G` on the energy ball: SD (5.24) (`SD:eq5.24`, `ext:dudley`)

For `m ≥ 1`, `n`, `0 < a ≤ 1` and every finite family `S` of pairs `(f, g)` of the unit energy ball
of `V_n(ℝ^m)` with `‖f − g‖₁ ≤ a`,
`E max_{(f,g) ∈ S} (G(f) − G(g)) ≤ C (m 2ⁿ a log(C/a))^{1/2}` with an absolute constant `C`
(`P_E2_modulus`; here `C = 100`, `Modulus.modulus_le`).

Route (the net route of LS-PROOFS-45 P45-5.6d; Dudley's bound is proved only in the form used):
* `Modulus.slopeVec`: the energy ball of `V_n(ℝ^m)` is a Euclidean ball of `ℝ^{2ⁿ m}`
  (host `Lower.energy_eq_sum`);
* `Modulus.exists_net`: a maximal separated subfamily in the energy norm; its size by E1
  (`P_E1_packing`) — volumetric in the energy norm, so no `log m` enters;
* `Modulus.Wg_one_toReal_le` (`ext:dudley` in the form used): `W_n(ℝ^m)(1) ≤ 32 (2ⁿ m)^{1/2}`, by
  one net step at scale `1/4` (cells reduced to the energy ball of radius `1/16` by the
  translation identity and homogeneity `W(s⁴) = s W(1)`, host `Var.Wg_pow_four`), the Gaussian
  concentration bound over cells (`LQGDimension.L23.integral_fsup_fsup_le`), and self-improvement
  with `W(1) < ∞` (host `Var.W_ne_top`);
* `Modulus.modulus_le`: one net step at scale `a` on the pairs; cells are indexed by pairs of net
  points; the variance of every increment is `2π ‖f − g‖₁ ≤ 2πa`; the cell means are
  `≤ 2 a^{1/2} W(1)`.

Source: SD l. 1170–1176; LS-PROOFS-45 P45-5.6d.  Packet P-LS-E2 of `planning/PACKETS-LS.md`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace LFPPSmallDisorder

open HigherDimLFPP (Rd Vg gCov energy)
open LQGDimension (gaussianExpectedMax vecExpectedMax)

namespace Modulus

open HigherDimLFPP.Lower (incr)

/-- The scaled dyadic increments of a profile, as a vector of `ℝ^{2ⁿ m}`:
`slopeVec m n f = (2ⁿ/2)^{1/2} (f((k+1)/2ⁿ) − f(k/2ⁿ))_j`.  On `V_n(ℝ^m)` its squared norm is the
energy (`norm_slopeVec_sq`), so the unit energy ball is a Euclidean ball of `ℝ^{2ⁿ m}`. -/
def slopeVec (m n : ℕ) (f : ℝ → Rd m) : EuclideanSpace ℝ (Fin (2 ^ n * m)) :=
  WithLp.toLp 2 (fun i => Real.sqrt ((2 : ℝ) ^ n / 2) *
    (incr (2 ^ n) f (finProdFinEquiv.symm i).1).ofLp (finProdFinEquiv.symm i).2)

lemma slopeVec_sub {m n : ℕ} (f g : ℝ → Rd m) :
    slopeVec m n (f - g) = slopeVec m n f - slopeVec m n g := by
  ext i
  simp [slopeVec, incr, mul_sub]
  ring

lemma norm_slopeVec_sq {m n : ℕ} {f : ℝ → Rd m} (hf : f ∈ Vg (Rd m) n) :
    ‖slopeVec m n f‖ ^ 2 = energy f := by
  rw [EuclideanSpace.real_norm_sq_eq, HigherDimLFPP.Lower.energy_eq_sum hf]
  simp only [slopeVec]
  rw [← (finProdFinEquiv (m := 2 ^ n) (n := m)).sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, mul_pow]
  rw [Real.sq_sqrt (by positivity)]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_range]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [EuclideanSpace.real_norm_sq_eq]

/-- **Energy-norm net** of a finite family in the unit energy ball: a maximal `η`-separated
subfamily `N ⊆ F₀` (separation in the energy norm) with `#N ≤ (1 + 2/η)^{2ⁿ m}` (E1, volumetric
packing), and a nearest-point map `π : F₀ → N` with `E(f − π f) ≤ η²`. -/
theorem exists_net {m n : ℕ} (F₀ : Finset (Vg (Rd m) n)) {η : ℝ} (hη : 0 < η)
    (hball : ∀ f ∈ F₀, energy (f : ℝ → Rd m) ≤ 1) :
    ∃ (N : Finset (Vg (Rd m) n)) (π : Vg (Rd m) n → Vg (Rd m) n), N ⊆ F₀ ∧
      (N.card : ℝ) ≤ (1 + 2 / η) ^ (2 ^ n * m) ∧
      ∀ f ∈ F₀, π f ∈ N ∧ energy ((f : ℝ → Rd m) - (π f : ℝ → Rd m)) ≤ η ^ 2 := by
  classical
  set Φ : Vg (Rd m) n → EuclideanSpace ℝ (Fin (2 ^ n * m)) := fun f => slopeVec m n f with hΦ
  set Sep : Finset (Vg (Rd m) n) → Prop :=
    fun T => ∀ f ∈ T, ∀ g ∈ T, f ≠ g → η ≤ ‖Φ f - Φ g‖ with hSep
  have hne : (F₀.powerset.filter Sep).Nonempty :=
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, fun f hf => absurd hf (by simp)⟩⟩
  obtain ⟨N, hNmem, hNmax⟩ := Finset.exists_max_image (F₀.powerset.filter Sep) Finset.card hne
  rw [Finset.mem_filter, Finset.mem_powerset] at hNmem
  obtain ⟨hNF, hNsep⟩ := hNmem
  have hcov : ∀ f ∈ F₀, ∃ c ∈ N, ‖Φ f - Φ c‖ < η := by
    intro f hf
    by_contra hcon
    push Not at hcon
    have hfN : f ∉ N := fun h => by
      have := hcon f h
      rw [sub_self, norm_zero] at this
      linarith
    have hsep' : Sep (insert f N) := by
      intro x hx y hy hxy
      rcases Finset.mem_insert.1 hx with hxf | hxN <;> rcases Finset.mem_insert.1 hy with hyf | hyN
      · exact absurd (hxf.trans hyf.symm) hxy
      · rw [hxf]
        exact hcon y hyN
      · rw [hyf, norm_sub_rev]
        exact hcon x hxN
      · exact hNsep x hxN y hyN hxy
    have := hNmax (insert f N)
      (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset hf hNF), hsep'⟩)
    rw [Finset.card_insert_of_notMem hfN] at this
    omega
  let π : Vg (Rd m) n → Vg (Rd m) n := fun f =>
    if h : ∃ c ∈ N, ‖Φ f - Φ c‖ < η then h.choose else f
  refine ⟨N, π, hNF, ?_, ?_⟩
  · have hinj : Set.InjOn Φ N := by
      intro x hx y hy hxy
      by_contra hxy'
      have := hNsep x hx y hy hxy'
      rw [hxy, sub_self, norm_zero] at this
      linarith
    rw [← Finset.card_image_of_injOn hinj]
    refine P_E1_packing (2 ^ n * m) hη (N.image Φ) ?_ ?_
    · intro x hx
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hx
      have h1 : ‖Φ f‖ ^ 2 = energy (f : ℝ → Rd m) := norm_slopeVec_sq f.2
      have h2 := hball f (hNF hf)
      nlinarith [norm_nonneg (Φ f)]
    · intro x hx y hy hxy
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hy
      exact hNsep f hf g hg (fun h => hxy (by rw [h]))
  · intro f hf
    have h := hcov f hf
    have e : π f = h.choose := dite_eq_left h
    obtain ⟨hc, hlt⟩ := h.choose_spec
    refine ⟨e ▸ hc, ?_⟩
    rw [e, ← norm_slopeVec_sq (HigherDimLFPP.Var.sub_mem_Vg f.2 h.choose.2), slopeVec_sub]
    exact pow_le_pow_left₀ (norm_nonneg _) hlt.le 2

/-- `E ⟪u, X⟫ = 0` for a standard Gaussian vector `X`. -/
lemma integral_inner_stdGaussian {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] (u : H) :
    ∫ x, ⟪u, x⟫ ∂(stdGaussian H) = 0 := by
  have h := integral_inner (𝕜 := ℝ) (IsGaussian.integrable_id (μ := stdGaussian H)) u
  simp only [id] at h
  rw [h, integral_id_stdGaussian, inner_zero_right]

/-- **Translation and scaling.** For a Gram realization `v` of `gCov` on `H`, a subfamily `T ⊆ H`
whose members are `s⁴`-close in energy to `c ∈ H` has `E max_{f ∈ T} (G(f) − G(c)) ≤ s w`
whenever `W(1) ≤ w` (`(G(f) − G(c))_f` has the law of `(G(f − c))_f`; `W(s⁴) = s W(1)`). -/
lemma vecEM_shift_le {m n : ℕ} {H : Finset (Vg (Rd m) n)}
    (v : Vg (Rd m) n → EuclideanSpace ℝ H)
    (hv : ∀ f ∈ H, ∀ g ∈ H, ⟪v f, v g⟫ = gCov (f : ℝ → Rd m) g)
    {T : Finset (Vg (Rd m) n)} (hT : T ⊆ H) {c : Vg (Rd m) n} (hc : c ∈ H) {s w : ℝ}
    (hs : 0 < s) (hw : HigherDimLFPP.Wg (Rd m) n 1 ≤ (w : EReal))
    (hE : ∀ f ∈ T, energy ((f : ℝ → Rd m) - (c : ℝ → Rd m)) ≤ s ^ 4) :
    vecExpectedMax T (fun f => v f - v c) (fun _ => 0) ≤ s * w := by
  classical
  have hdiff : ∀ f : Vg (Rd m) n, (f : ℝ → Rd m) - (c : ℝ → Rd m) ∈ Vg (Rd m) n :=
    fun f => HigherDimLFPP.Var.sub_mem_Vg f.2 c.2
  let sub : Vg (Rd m) n → Vg (Rd m) n := fun f => ⟨(f : ℝ → Rd m) - (c : ℝ → Rd m), hdiff f⟩
  have h1 : vecExpectedMax T (fun f => v f - v c) (fun _ => 0) =
      gaussianExpectedMax (T.image sub) (fun f g => gCov (f : ℝ → Rd m) g) 0 := by
    rw [HigherDimLFPP.Var.gEM_image T sub _ _ (HigherDimLFPP.Var.gCov_psdOn_Vg n _),
      ← LQGDimension.gaussianExpectedMax_gram_eq_vecExpectedMax]
    refine LQGDimension.Subadd.gEM_congr T (fun f hf g hg => ?_) (fun f _ => rfl)
    exact HigherDimLFPP.Var.inner_sub_sub_of_gram (fun f : Vg (Rd m) n => (f : ℝ → Rd m)) v
      (HigherDimLFPP.Var.Vg_continuous f.2) (HigherDimLFPP.Var.Vg_continuous g.2)
      (HigherDimLFPP.Var.Vg_continuous c.2) (hv f (hT hf) f (hT hf)) (hv g (hT hg) g (hT hg))
      (hv _ hc _ hc) (hv f (hT hf) g (hT hg)) (hv f (hT hf) _ hc) (hv g (hT hg) _ hc)
  rw [h1]
  have h2 := HigherDimLFPP.Var.le_Wg (E := Rd m) (n := n) (r := s ^ 4) (T.image sub)
    (fun g hg => by
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg
      exact hE f hf)
  rw [HigherDimLFPP.Var.Wg_pow_four n hs] at h2
  have h3 : (s : EReal) * HigherDimLFPP.Wg (Rd m) n 1 ≤ (s : EReal) * (w : EReal) :=
    mul_le_mul_of_nonneg_left hw (EReal.coe_nonneg.2 hs.le)
  rw [← EReal.coe_mul] at h3
  exact EReal.coe_le_coe_iff.1 (h2.trans h3)

/-- The same bound for `E max_{f ∈ T} (G(c) − G(f))` (same Gram matrix). -/
lemma vecEM_shift_neg_le {m n : ℕ} {H : Finset (Vg (Rd m) n)}
    (v : Vg (Rd m) n → EuclideanSpace ℝ H)
    (hv : ∀ f ∈ H, ∀ g ∈ H, ⟪v f, v g⟫ = gCov (f : ℝ → Rd m) g)
    {T : Finset (Vg (Rd m) n)} (hT : T ⊆ H) {c : Vg (Rd m) n} (hc : c ∈ H) {s w : ℝ}
    (hs : 0 < s) (hw : HigherDimLFPP.Wg (Rd m) n 1 ≤ (w : EReal))
    (hE : ∀ f ∈ T, energy ((f : ℝ → Rd m) - (c : ℝ → Rd m)) ≤ s ^ 4) :
    vecExpectedMax T (fun f => v c - v f) (fun _ => 0) ≤ s * w := by
  have e : vecExpectedMax T (fun f => v c - v f) (fun _ => 0) =
      vecExpectedMax T (fun f => v f - v c) (fun _ => 0) := by
    rw [← LQGDimension.gaussianExpectedMax_gram_eq_vecExpectedMax,
      ← LQGDimension.gaussianExpectedMax_gram_eq_vecExpectedMax]
    refine LQGDimension.gaussianExpectedMax_congr T _ (fun f _ g _ => ?_)
    rw [← neg_sub (v f) (v c), ← neg_sub (v g) (v c), inner_neg_neg]
  rw [e]
  exact vecEM_shift_le v hv hT hc hs hw hE

/-- `W_n(ℝ^m)(1) < ∞` for `m ≥ 1` (host `Var.W_ne_top` with `d = m + 1`). -/
lemma Wg_ne_top {m : ℕ} (hm : 1 ≤ m) (n : ℕ) : HigherDimLFPP.Wg (Rd m) n 1 ≠ ⊤ :=
  HigherDimLFPP.Var.W_ne_top (d := m + 1) (by omega) n 1

lemma Wg_coe_toReal {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (((HigherDimLFPP.Wg (Rd m) n 1).toReal : ℝ) : EReal) = HigherDimLFPP.Wg (Rd m) n 1 :=
  EReal.coe_toReal (Wg_ne_top hm n) (HigherDimLFPP.Var.Wg_ne_bot n 1)

lemma one_le_dim (m n : ℕ) (hm : 1 ≤ m) : (1 : ℝ) ≤ ((2 ^ n * m : ℕ) : ℝ) := by
  have : 1 ≤ 2 ^ n * m := Nat.one_le_iff_ne_zero.2 (by positivity)
  exact_mod_cast this

/-- One net step on the unit energy ball (net scale `η = 1/4`, cells of energy radius `1/16`):
`E max_{F₀} G ≤ (2ⁿ m)^{1/2} (log 9 + π³/4) + W(1)/2`. -/
lemma gEM_ball_le {m n : ℕ} (hm : 1 ≤ m) (F₀ : Finset (Vg (Rd m) n))
    (hF₀ : ∀ f ∈ F₀, energy (f : ℝ → Rd m) ≤ 1) :
    gaussianExpectedMax F₀ (fun f g => gCov (f : ℝ → Rd m) g) 0 ≤
      Real.sqrt ((2 ^ n * m : ℕ) : ℝ) * (Real.log 9 + Real.pi ^ 3 / 4) +
        (HigherDimLFPP.Wg (Rd m) n 1).toReal / 2 := by
  classical
  set D : ℝ := ((2 ^ n * m : ℕ) : ℝ) with hDdef
  set w : ℝ := (HigherDimLFPP.Wg (Rd m) n 1).toReal with hwdef
  have hD1 : 1 ≤ D := one_le_dim m n hm
  have hw0 : 0 ≤ w := EReal.toReal_nonneg (HigherDimLFPP.Var.Wg_nonneg n 1)
  have hwle : HigherDimLFPP.Wg (Rd m) n 1 ≤ (w : EReal) := (Wg_coe_toReal hm n).ge
  have hlog9 : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
  have hK0 : 0 ≤ Real.sqrt D * (Real.log 9 + Real.pi ^ 3 / 4) := by positivity
  rcases F₀.eq_empty_or_nonempty with rfl | hF₀ne
  · rw [HigherDimLFPP.Var.gEM_empty]
    linarith
  obtain ⟨N, π, hNF, hNcard, hπ⟩ := exists_net F₀ (η := 1 / 4) (by norm_num) hF₀
  obtain ⟨v, hv, hvb⟩ := LQGDimension.exists_vecExpectedMax_eq_gaussianExpectedMax F₀
    (fun f g => gCov (f : ℝ → Rd m) g) (HigherDimLFPP.Var.gCov_psdOn_Vg n F₀)
  rw [hvb 0]
  set cell : Vg (Rd m) n → Finset (Vg (Rd m) n) :=
    fun l => insert l (F₀.filter (fun f => π f = l)) with hcell
  have hcellF : ∀ l ∈ N, cell l ⊆ F₀ := fun l hl =>
    Finset.insert_subset (hNF hl) (Finset.filter_subset _ _)
  have hpt : ∀ x : EuclideanSpace ℝ F₀, (⨆ f : F₀, ⟪v f, x⟫ + (0 : Vg (Rd m) n → ℝ) f) ≤
      ⨆ l : N, ⨆ f : cell l, ⟪v f, x⟫ := by
    intro x
    refine LQGDimension.L23.fsup_le' hF₀ne
      (g := fun f => ⟪v f, x⟫ + (0 : Vg (Rd m) n → ℝ) f) fun f hf => ?_
    have hfc : f ∈ cell (π f) := Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hf, rfl⟩)
    have h1 := LQGDimension.L23.le_fsup (fun g => ⟪v g, x⟫) hfc
    have h2 := LQGDimension.L23.le_fsup (fun l => ⨆ g : cell l, ⟪v g, x⟫) (hπ f hf).1
    simp only [Pi.zero_apply, add_zero]
    exact h1.trans h2
  have hnorm : ∀ l ∈ N, ∀ f ∈ cell l, ‖v f‖ ≤ Real.sqrt (2 * Real.pi) := by
    intro l hl f hf
    have hfF := hcellF l hl hf
    apply Real.le_sqrt_of_sq_le
    rw [← real_inner_self_eq_norm_sq, hv f hfF f hfF]
    have h1 := HigherDimLFPP.Var.gCov_self_le f.2
    have h2 : Real.sqrt (energy (f : ℝ → Rd m)) ≤ 1 := Real.sqrt_le_one.mpr (hF₀ f hfF)
    nlinarith [Real.pi_pos]
  have hmean : ∀ l ∈ N, vecExpectedMax (cell l) (fun f => v f) (fun _ => 0) ≤ w / 2 := by
    intro l hl
    have hlF := hNF hl
    have hshift := vecEM_shift_le v hv (hcellF l hl) hlF (s := 1 / 2) (w := w) (by norm_num) hwle
      (fun f hf => by
        rcases Finset.mem_insert.1 hf with hfl | hf'
        · rw [hfl, sub_self, HigherDimLFPP.Var.energy_zero]
          norm_num
        · have hπf : π f = l := (Finset.mem_filter.1 hf').2
          have h := (hπ f (Finset.mem_filter.1 hf').1).2
          rw [hπf] at h
          norm_num at h ⊢
          linarith)
    rw [LQGDimension.L23.vecExpectedMax_zero_eq] at hshift ⊢
    have hpt2 : ∀ x : EuclideanSpace ℝ F₀,
        (⨆ f : cell l, ⟪v f, x⟫) ≤ ⟪v l, x⟫ + ⨆ f : cell l, ⟪v f - v l, x⟫ := by
      intro x
      refine LQGDimension.L23.fsup_le' (Finset.insert_nonempty _ _)
        (g := fun f => ⟪v f, x⟫) fun f hf => ?_
      have h1 := LQGDimension.L23.le_fsup (fun g => ⟪v g - v l, x⟫) hf
      simp only [inner_sub_left] at h1 ⊢
      linarith
    have hint1 := LQGDimension.L23.integrable_fsup_inner (cell l) v
    have hint2 := LQGDimension.L23.integrable_fsup_inner (cell l) (fun f => v f - v l)
    have hint3 : Integrable (fun x => ⟪v l, x⟫) (stdGaussian (EuclideanSpace ℝ F₀)) :=
      IsGaussian.integrable_id.const_inner (v l)
    calc ∫ x, (⨆ f : cell l, ⟪v f, x⟫) ∂stdGaussian (EuclideanSpace ℝ F₀)
        ≤ ∫ x, (⟪v l, x⟫ + ⨆ f : cell l, ⟪v f - v l, x⟫) ∂stdGaussian (EuclideanSpace ℝ F₀) :=
          integral_mono hint1 (hint3.add hint2) hpt2
      _ = ∫ x, ⟪v l, x⟫ ∂stdGaussian (EuclideanSpace ℝ F₀) +
            ∫ x, (⨆ f : cell l, ⟪v f - v l, x⟫) ∂stdGaussian (EuclideanSpace ℝ F₀) :=
          integral_add hint3 hint2
      _ ≤ w / 2 := by
          rw [integral_inner_stdGaussian]
          linarith
  have ht : 0 < Real.sqrt D := Real.sqrt_pos.2 (by linarith)
  have hmain := LQGDimension.L23.integral_fsup_fsup_le LQGDimension.maxConcentration N cell
    (fun _ f => v f) ht (by positivity : 0 ≤ w / 2) hnorm hmean
  have hlog : Real.log N.card ≤ D * Real.log 9 := by
    rcases Nat.eq_zero_or_pos N.card with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      positivity
    · have h9 : (N.card : ℝ) ≤ 9 ^ (2 ^ n * m) := by
        have h := hNcard
        norm_num at h
        exact h
      calc Real.log N.card ≤ Real.log (9 ^ (2 ^ n * m)) :=
            Real.log_le_log (by exact_mod_cast hpos) h9
        _ = D * Real.log 9 := by
            rw [Real.log_pow, hDdef]
  have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  rw [hsq] at hmain
  have hdivD : Real.log N.card / Real.sqrt D ≤ Real.sqrt D * Real.log 9 := by
    rw [div_le_iff₀ ht]
    have e : Real.sqrt D * Real.log 9 * Real.sqrt D = D * Real.log 9 := by
      rw [mul_comm (Real.sqrt D * _), ← mul_assoc, Real.mul_self_sqrt (by linarith)]
    rw [e]
    exact hlog
  have hpi : Real.pi ^ 2 / 8 * Real.sqrt D * (2 * Real.pi) = Real.sqrt D * (Real.pi ^ 3 / 4) := by
    ring
  unfold vecExpectedMax
  have hintL := LQGDimension.integrable_iSup_inner_add F₀ v 0
  have hintR := LQGDimension.L23.integrable_fsup N (fun l x => ⨆ f : cell l, ⟪v f, x⟫)
    (fun l _ => LQGDimension.L23.integrable_fsup_inner (cell l) v)
  calc ∫ x, (⨆ f : F₀, ⟪v f, x⟫ + (0 : Vg (Rd m) n → ℝ) f) ∂stdGaussian (EuclideanSpace ℝ F₀)
      ≤ ∫ x, (⨆ l : N, ⨆ f : cell l, ⟪v f, x⟫) ∂stdGaussian (EuclideanSpace ℝ F₀) :=
        integral_mono hintL hintR hpt
    _ ≤ Real.log N.card / Real.sqrt D + w / 2 + Real.pi ^ 2 / 8 * Real.sqrt D * (2 * Real.pi) :=
        hmain
    _ ≤ _ := by
        rw [hpi]
        nlinarith

/-- **Entropy bound on the unit energy ball** (`ext:dudley` in the form used; self-improvement of
`gEM_ball_le`, using `W(1) < ∞`): `w_{n,m+1} = W_n(ℝ^m)(1) ≤ 32 (2ⁿ m)^{1/2}`, with an absolute
constant (no `log m`: the net is volumetric in the energy norm). -/
theorem Wg_one_toReal_le {m n : ℕ} (hm : 1 ≤ m) :
    (HigherDimLFPP.Wg (Rd m) n 1).toReal ≤ 32 * Real.sqrt ((2 ^ n * m : ℕ) : ℝ) := by
  set w : ℝ := (HigherDimLFPP.Wg (Rd m) n 1).toReal with hwdef
  set D : ℝ := ((2 ^ n * m : ℕ) : ℝ) with hDdef
  have h : HigherDimLFPP.Wg (Rd m) n 1 ≤
      ((Real.sqrt D * (Real.log 9 + Real.pi ^ 3 / 4) + w / 2 : ℝ) : EReal) :=
    HigherDimLFPP.Var.Wg_le_of_forall fun F hF => EReal.coe_le_coe_iff.2 (gEM_ball_le hm F hF)
  have h' : ((w : ℝ) : EReal) ≤ ((Real.sqrt D * (Real.log 9 + Real.pi ^ 3 / 4) + w / 2 : ℝ) : EReal) :=
    (Wg_coe_toReal hm n).trans_le h
  have h'' := EReal.coe_le_coe_iff.1 h'
  have hlog9 : Real.log 9 ≤ 8 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 by norm_num)
    linarith
  have hpi3 : Real.pi ^ 3 ≤ 32 := by
    have h1 : Real.pi ^ 3 ≤ (3.15 : ℝ) ^ 3 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 3
    norm_num at h1
    linarith
  have hD0 : 0 ≤ Real.sqrt D := Real.sqrt_nonneg _
  nlinarith

/-- Mean of one pair cell: all first coordinates are `s⁴`-close in energy to `c₁`, all second
coordinates to `c₂`. -/
lemma vecEM_pairCell_le {m n : ℕ} {H : Finset (Vg (Rd m) n)}
    (v : Vg (Rd m) n → EuclideanSpace ℝ H)
    (hv : ∀ f ∈ H, ∀ g ∈ H, ⟪v f, v g⟫ = gCov (f : ℝ → Rd m) g)
    (T : Finset (Vg (Rd m) n × Vg (Rd m) n)) (hTne : T.Nonempty)
    (hT1 : ∀ p ∈ T, p.1 ∈ H) (hT2 : ∀ p ∈ T, p.2 ∈ H) {c₁ c₂ : Vg (Rd m) n}
    (hc₁ : c₁ ∈ H) (hc₂ : c₂ ∈ H) {s w : ℝ} (hs : 0 < s)
    (hw : HigherDimLFPP.Wg (Rd m) n 1 ≤ (w : EReal))
    (hE1 : ∀ p ∈ T, energy ((p.1 : ℝ → Rd m) - (c₁ : ℝ → Rd m)) ≤ s ^ 4)
    (hE2 : ∀ p ∈ T, energy ((p.2 : ℝ → Rd m) - (c₂ : ℝ → Rd m)) ≤ s ^ 4) :
    vecExpectedMax T (fun p => v p.1 - v p.2) (fun _ => 0) ≤ 2 * (s * w) := by
  classical
  set u : Vg (Rd m) n × Vg (Rd m) n → EuclideanSpace ℝ H := fun p => v p.1 - v p.2 with hu
  set u1 : Vg (Rd m) n × Vg (Rd m) n → EuclideanSpace ℝ H := fun p => v p.1 - v c₁ with hu1
  set u2 : Vg (Rd m) n × Vg (Rd m) n → EuclideanSpace ℝ H := fun p => v c₂ - v p.2 with hu2
  have hS1 : T.image Prod.fst ⊆ H := by
    intro f hf
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hf
    exact hT1 p hp
  have hS2 : T.image Prod.snd ⊆ H := by
    intro f hf
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hf
    exact hT2 p hp
  have sh1 := vecEM_shift_le v hv hS1 hc₁ hs hw (fun f hf => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hf
    exact hE1 p hp)
  have sh2 := vecEM_shift_neg_le v hv hS2 hc₂ hs hw (fun f hf => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hf
    exact hE2 p hp)
  have e1 : vecExpectedMax T u1 (fun _ => 0) =
      vecExpectedMax (T.image Prod.fst) (fun f => v f - v c₁) (fun _ => 0) :=
    LQGDimension.Subadd.vecEM_comp_image T Prod.fst (fun f => v f - v c₁) (fun _ => 0)
  have e2 : vecExpectedMax T u2 (fun _ => 0) =
      vecExpectedMax (T.image Prod.snd) (fun f => v c₂ - v f) (fun _ => 0) :=
    LQGDimension.Subadd.vecEM_comp_image T Prod.snd (fun f => v c₂ - v f) (fun _ => 0)
  rw [← e1] at sh1
  rw [← e2] at sh2
  rw [LQGDimension.L23.vecExpectedMax_zero_eq] at sh1 sh2 ⊢
  have hpt : ∀ x : EuclideanSpace ℝ H, (⨆ p : T, ⟪u p, x⟫) ≤
      ⟪v c₁ - v c₂, x⟫ + ((⨆ p : T, ⟪u1 p, x⟫) + ⨆ p : T, ⟪u2 p, x⟫) := by
    intro x
    refine LQGDimension.L23.fsup_le' hTne (g := fun p => ⟪u p, x⟫) fun p hp => ?_
    have h1 := LQGDimension.L23.le_fsup (fun p' => ⟪u1 p', x⟫) hp
    have h2 := LQGDimension.L23.le_fsup (fun p' => ⟪u2 p', x⟫) hp
    simp only [hu, hu1, hu2, inner_sub_left] at h1 h2 ⊢
    linarith
  have hint0 := LQGDimension.L23.integrable_fsup_inner T u
  have hint1 := LQGDimension.L23.integrable_fsup_inner T u1
  have hint2 := LQGDimension.L23.integrable_fsup_inner T u2
  have hint3 : Integrable (fun x => ⟪v c₁ - v c₂, x⟫) (stdGaussian (EuclideanSpace ℝ H)) :=
    IsGaussian.integrable_id.const_inner _
  calc ∫ x, (⨆ p : T, ⟪u p, x⟫) ∂stdGaussian (EuclideanSpace ℝ H)
      ≤ ∫ x, (⟪v c₁ - v c₂, x⟫ + ((⨆ p : T, ⟪u1 p, x⟫) + ⨆ p : T, ⟪u2 p, x⟫))
          ∂stdGaussian (EuclideanSpace ℝ H) :=
        integral_mono hint0 (hint3.add (hint1.add hint2)) hpt
    _ = ∫ x, ⟪v c₁ - v c₂, x⟫ ∂stdGaussian (EuclideanSpace ℝ H) +
          ∫ x, ((⨆ p : T, ⟪u1 p, x⟫) + ⨆ p : T, ⟪u2 p, x⟫) ∂stdGaussian (EuclideanSpace ℝ H) :=
        integral_add hint3 (hint1.add hint2)
    _ = ∫ x, ⟪v c₁ - v c₂, x⟫ ∂stdGaussian (EuclideanSpace ℝ H) +
          ((∫ x, (⨆ p : T, ⟪u1 p, x⟫) ∂stdGaussian (EuclideanSpace ℝ H)) +
          ∫ x, (⨆ p : T, ⟪u2 p, x⟫) ∂stdGaussian (EuclideanSpace ℝ H)) := by
        congr 1
        exact integral_add hint1 hint2
    _ ≤ 2 * (s * w) := by
        rw [integral_inner_stdGaussian]
        linarith

/-- `log #Λ ≤ 2 log b` when `#Λ ≤ (#N)²`, `#N ≤ b` and `1 ≤ b`. -/
lemma log_card_le_of_sq {α β : Type*} {Λ : Finset β} {N : Finset α}
    (h : Λ.card ≤ N.card * N.card) {b : ℝ} (hb : (N.card : ℝ) ≤ b) (hb1 : 1 ≤ b) :
    Real.log Λ.card ≤ 2 * Real.log b := by
  have hlb : 0 ≤ Real.log b := Real.log_nonneg hb1
  rcases Nat.eq_zero_or_pos Λ.card with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    linarith
  · have hc1 : (Λ.card : ℝ) ≤ b ^ 2 := by
      have h' : (Λ.card : ℝ) ≤ ((N.card * N.card : ℕ) : ℝ) := by exact_mod_cast h
      rw [Nat.cast_mul] at h'
      have hN0 : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
      nlinarith
    calc Real.log Λ.card ≤ Real.log (b ^ 2) := Real.log_le_log (by exact_mod_cast hpos) hc1
      _ = 2 * Real.log b := by rw [Real.log_pow]; norm_num

/-- The numerical step: the choice of `t` in the concentration bound. -/
lemma conc_arith {m n : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {K w : ℝ}
    (hK : K ≤ 2 * (((2 ^ n * m : ℕ) : ℝ) * Real.log (1 + 2 / a)))
    (hwD : w ≤ 32 * Real.sqrt ((2 ^ n * m : ℕ) : ℝ)) :
    ∃ t : ℝ, 0 < t ∧ K / t + 2 * (Real.sqrt a * w) + Real.pi ^ 2 / 8 * t * (2 * Real.pi * a) ≤
      100 * Real.sqrt (m * 2 ^ n * a * Real.log (100 / a)) := by
  set D : ℝ := ((2 ^ n * m : ℕ) : ℝ) with hDdef
  set X : ℝ := m * 2 ^ n * a * Real.log (100 / a) with hXdef
  have hD1 : 1 ≤ D := one_le_dim m n hm
  have hDX : D = (m : ℝ) * 2 ^ n := by
    rw [hDdef]
    push_cast
    ring
  have hinv : 1 ≤ 1 / a := by rw [le_div_iff₀ ha]; linarith
  have hlogC : 1 ≤ Real.log (100 / a) := by
    have h1 : Real.exp 1 ≤ 100 / a := by
      have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
      have : (100 : ℝ) ≤ 100 / a := by
        rw [le_div_iff₀ ha]
        nlinarith
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (100 / a) := Real.log_le_log (Real.exp_pos 1) h1
  set L : ℝ := 2 * (D * Real.log (1 + 2 / a)) with hLdef
  have h2a : 0 < 2 / a := by positivity
  have hlog12 : 0 < Real.log (1 + 2 / a) := Real.log_pos (by linarith)
  have hL0 : 0 < L := by positivity
  set t : ℝ := Real.sqrt (L / a) with htdef
  have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
  refine ⟨t, ht, ?_⟩
  have hLt : L / t = Real.sqrt (L * a) := by
    rw [div_eq_iff ht.ne', htdef, ← Real.sqrt_mul (by positivity)]
    have e : L * a * (L / a) = L ^ 2 := by
      field_simp
    rw [e, Real.sqrt_sq hL0.le]
  have hta : t * a = Real.sqrt (L * a) := by
    rw [htdef]
    have e : L * a = (L / a) * a ^ 2 := by
      field_simp
    rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq ha.le]
  have hpi3 : Real.pi ^ 3 ≤ 32 := by
    have h1 : Real.pi ^ 3 ≤ (3.15 : ℝ) ^ 3 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 3
    norm_num at h1
    linarith
  have hLa : Real.sqrt (L * a) ≤ 3 / 2 * Real.sqrt X := by
    have h1 : Real.log (1 + 2 / a) ≤ Real.log (100 / a) := by
      refine Real.log_le_log (by positivity) ?_
      rw [div_eq_mul_one_div 100 a, div_eq_mul_one_div 2 a]
      nlinarith
    have h2 : L * a ≤ 2 * X := by
      rw [hLdef, hXdef, ← hDX]
      have hDa : 0 ≤ D * a := by positivity
      have := mul_le_mul_of_nonneg_left h1 hDa
      nlinarith
    have h3 : Real.sqrt (2 * X) = Real.sqrt 2 * Real.sqrt X := Real.sqrt_mul (by norm_num) X
    have h4 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    calc Real.sqrt (L * a) ≤ Real.sqrt (2 * X) := Real.sqrt_le_sqrt h2
      _ = Real.sqrt 2 * Real.sqrt X := h3
      _ ≤ 3 / 2 * Real.sqrt X := mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _)
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have haD : Real.sqrt a * Real.sqrt D ≤ Real.sqrt X := by
    rw [← Real.sqrt_mul ha.le]
    refine Real.sqrt_le_sqrt ?_
    rw [hXdef, ← hDX]
    have hDa : 0 ≤ a * D := by positivity
    calc a * D = a * D * 1 := by ring
      _ ≤ a * D * Real.log (100 / a) := mul_le_mul_of_nonneg_left hlogC hDa
      _ = D * a * Real.log (100 / a) := by ring
  have hw2 : 2 * (Real.sqrt a * w) ≤ 64 * Real.sqrt X := by
    have h1 := mul_le_mul_of_nonneg_left hwD hsa.le
    calc 2 * (Real.sqrt a * w) ≤ 2 * (Real.sqrt a * (32 * Real.sqrt D)) := by linarith
      _ = 64 * (Real.sqrt a * Real.sqrt D) := by ring
      _ ≤ 64 * Real.sqrt X := by linarith
  have hsX : 0 ≤ Real.sqrt X := Real.sqrt_nonneg _
  have hsLa : 0 ≤ Real.sqrt (L * a) := Real.sqrt_nonneg _
  have h1 : K / t ≤ L / t := div_le_div_of_nonneg_right hK ht.le
  have h2 : Real.pi ^ 2 / 8 * t * (2 * Real.pi * a) = Real.pi ^ 3 / 4 * (t * a) := by ring
  rw [h2, hta]
  rw [hLt] at h1
  have h3 : Real.pi ^ 3 / 4 * Real.sqrt (L * a) ≤ 8 * Real.sqrt (L * a) :=
    mul_le_mul_of_nonneg_right (by linarith) hsLa
  linarith

/-- **SD (5.24) with the explicit constant `C = 100`.** For pairs `(f, g)` of the unit energy ball
of `V_n(ℝ^m)` with `‖f − g‖₁ ≤ a ≤ 1`, `E max (G(f) − G(g)) ≤ 100 (m 2ⁿ a log(100/a))^{1/2}`.
Proof: an energy-norm net at scale `a` (`exists_net`), cells indexed by pairs of net points, the
concentration bound over cells (`LQGDimension.L23.integral_fsup_fsup_le`; variance `≤ 2πa`,
`log #cells ≤ 2 m 2ⁿ log(1 + 2/a)`), and the cell means by `vecEM_pairCell_le` and
`Wg_one_toReal_le` (`≤ 2 a^{1/2} · 32 (2ⁿ m)^{1/2}`). -/
theorem modulus_le {m n : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (S : Finset (Vg (Rd m) n × Vg (Rd m) n))
    (hS : ∀ p ∈ S, energy (p.1 : ℝ → Rd m) ≤ 1 ∧ energy (p.2 : ℝ → Rd m) ≤ 1 ∧
        l1 (p.1 : ℝ → Rd m) p.2 ≤ a) :
    gaussianExpectedMax S
        (fun p p' => gCov (p.1 : ℝ → Rd m) p'.1 - gCov (p.1 : ℝ → Rd m) p'.2
          - gCov (p.2 : ℝ → Rd m) p'.1 + gCov (p.2 : ℝ → Rd m) p'.2) (fun _ => 0)
      ≤ 100 * Real.sqrt (m * 2 ^ n * a * Real.log (100 / a)) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · rw [HigherDimLFPP.Var.gEM_empty]
    positivity
  set w : ℝ := (HigherDimLFPP.Wg (Rd m) n 1).toReal with hwdef
  have hw0 : 0 ≤ w := EReal.toReal_nonneg (HigherDimLFPP.Var.Wg_nonneg n 1)
  have hwle : HigherDimLFPP.Wg (Rd m) n 1 ≤ (w : EReal) := (Wg_coe_toReal hm n).ge
  have hwD : w ≤ 32 * Real.sqrt ((2 ^ n * m : ℕ) : ℝ) := Wg_one_toReal_le hm
  set F₀ : Finset (Vg (Rd m) n) := S.image Prod.fst ∪ S.image Prod.snd with hF₀def
  have hfstF : ∀ p ∈ S, p.1 ∈ F₀ := fun p hp =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)
  have hsndF : ∀ p ∈ S, p.2 ∈ F₀ := fun p hp =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
  have hF₀ : ∀ f ∈ F₀, energy (f : ℝ → Rd m) ≤ 1 := by
    intro f hf
    rcases Finset.mem_union.1 hf with h | h
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h
      exact (hS p hp).1
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h
      exact (hS p hp).2.1
  obtain ⟨N, π, hNF, hNcard, hπ⟩ := exists_net F₀ ha hF₀
  obtain ⟨v, hv, -⟩ := LQGDimension.exists_vecExpectedMax_eq_gaussianExpectedMax F₀
    (fun f g => gCov (f : ℝ → Rd m) g) (HigherDimLFPP.Var.gCov_psdOn_Vg n F₀)
  set u : Vg (Rd m) n × Vg (Rd m) n → EuclideanSpace ℝ F₀ := fun p => v p.1 - v p.2 with hu
  have hgram : gaussianExpectedMax S
        (fun p p' => gCov (p.1 : ℝ → Rd m) p'.1 - gCov (p.1 : ℝ → Rd m) p'.2
          - gCov (p.2 : ℝ → Rd m) p'.1 + gCov (p.2 : ℝ → Rd m) p'.2) (fun _ => 0) =
      vecExpectedMax S u (fun _ => 0) := by
    rw [← LQGDimension.gaussianExpectedMax_gram_eq_vecExpectedMax]
    refine LQGDimension.gaussianExpectedMax_congr S _ (fun p hp q hq => ?_)
    simp only [hu, inner_sub_left, inner_sub_right]
    rw [hv _ (hfstF p hp) _ (hfstF q hq), hv _ (hfstF p hp) _ (hsndF q hq),
      hv _ (hsndF p hp) _ (hfstF q hq), hv _ (hsndF p hp) _ (hsndF q hq)]
    ring
  rw [hgram, LQGDimension.L23.vecExpectedMax_zero_eq]
  set Λ := S.image (fun p => (π p.1, π p.2)) with hΛ
  set cell : Vg (Rd m) n × Vg (Rd m) n → Finset (Vg (Rd m) n × Vg (Rd m) n) :=
    fun q => S.filter (fun p => (π p.1, π p.2) = q) with hcell
  have hcellS : ∀ q, cell q ⊆ S := fun q => Finset.filter_subset _ _
  have hpt : ∀ x : EuclideanSpace ℝ F₀, (⨆ p : S, ⟪u p, x⟫) ≤
      ⨆ q : Λ, ⨆ p : cell q, ⟪u p, x⟫ := by
    intro x
    refine LQGDimension.L23.fsup_le' hSne (g := fun p => ⟪u p, x⟫) fun p hp => ?_
    have hq : (π p.1, π p.2) ∈ Λ := Finset.mem_image_of_mem _ hp
    have hpc : p ∈ cell (π p.1, π p.2) := Finset.mem_filter.2 ⟨hp, rfl⟩
    have h1 := LQGDimension.L23.le_fsup (fun p' => ⟪u p', x⟫) hpc
    have h2 := LQGDimension.L23.le_fsup (fun q => ⨆ p' : cell q, ⟪u p', x⟫) hq
    exact h1.trans h2
  have hnorm : ∀ q ∈ Λ, ∀ p ∈ cell q, ‖u p‖ ≤ Real.sqrt (2 * Real.pi * a) := by
    intro q _ p hp
    have hpS := hcellS q hp
    apply Real.le_sqrt_of_sq_le
    simp only [hu]
    rw [HigherDimLFPP.Var.norm_sub_sq_of_gram (fun f : Vg (Rd m) n => (f : ℝ → Rd m)) v
      (HigherDimLFPP.Var.Vg_continuous p.1.2) (HigherDimLFPP.Var.Vg_continuous p.2.2)
      (hv _ (hfstF p hpS) _ (hfstF p hpS)) (hv _ (hsndF p hpS) _ (hsndF p hpS))
      (hv _ (hfstF p hpS) _ (hsndF p hpS))]
    have h := (hS p hpS).2.2
    unfold l1 at h
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsa4 : Real.sqrt a ^ 4 = a ^ 2 := by
    rw [show Real.sqrt a ^ 4 = (Real.sqrt a ^ 2) ^ 2 by ring, Real.sq_sqrt ha.le]
  have hmean : ∀ q ∈ Λ, vecExpectedMax (cell q) u (fun _ => 0) ≤ 2 * (Real.sqrt a * w) := by
    intro q hq
    obtain ⟨p₀, hp₀, hq₀⟩ := Finset.mem_image.1 hq
    have hq1 : q.1 ∈ F₀ := by
      rw [← hq₀]
      exact hNF (hπ p₀.1 (hfstF p₀ hp₀)).1
    have hq2 : q.2 ∈ F₀ := by
      rw [← hq₀]
      exact hNF (hπ p₀.2 (hsndF p₀ hp₀)).1
    refine vecEM_pairCell_le v hv (cell q) ⟨p₀, Finset.mem_filter.2 ⟨hp₀, hq₀⟩⟩
      (fun p hp => hfstF p (hcellS q hp)) (fun p hp => hsndF p (hcellS q hp)) hq1 hq2 hsa hwle
      (fun p hp => ?_) (fun p hp => ?_)
    · have h := (hπ p.1 (hfstF p (hcellS q hp))).2
      have hπ1 : π p.1 = q.1 := congrArg Prod.fst (Finset.mem_filter.1 hp).2
      rw [hπ1] at h
      rw [hsa4]
      exact h
    · have h := (hπ p.2 (hsndF p (hcellS q hp))).2
      have hπ2 : π p.2 = q.2 := congrArg Prod.snd (Finset.mem_filter.1 hp).2
      rw [hπ2] at h
      rw [hsa4]
      exact h
  have hΛcard : Λ.card ≤ N.card * N.card := by
    have hsub : Λ ⊆ N ×ˢ N := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      exact Finset.mem_product.2 ⟨(hπ p.1 (hfstF p hp)).1, (hπ p.2 (hsndF p hp)).1⟩
    have h := Finset.card_le_card hsub
    rwa [Finset.card_product] at h
  have hb1 : (1 : ℝ) ≤ (1 + 2 / a) ^ (2 ^ n * m) :=
    one_le_pow₀ (by have : 0 < 2 / a := by positivity
                    linarith)
  have hlogΛ := log_card_le_of_sq hΛcard hNcard hb1
  rw [Real.log_pow] at hlogΛ
  obtain ⟨t, ht, hfin⟩ := conc_arith hm ha ha1 (K := Real.log Λ.card) hlogΛ hwD
  have hmain := LQGDimension.L23.integral_fsup_fsup_le LQGDimension.maxConcentration Λ cell
    (fun _ p => u p) ht (by positivity) hnorm hmean
  have hσ : Real.sqrt (2 * Real.pi * a) ^ 2 = 2 * Real.pi * a := Real.sq_sqrt (by positivity)
  rw [hσ] at hmain
  have hintL := LQGDimension.L23.integrable_fsup_inner S u
  have hintR := LQGDimension.L23.integrable_fsup Λ
    (fun q x => ⨆ p : cell q, ⟪u p, x⟫)
    (fun q _ => LQGDimension.L23.integrable_fsup_inner (cell q) u)
  calc ∫ x, (⨆ p : S, ⟪u p, x⟫) ∂stdGaussian (EuclideanSpace ℝ F₀)
      ≤ ∫ x, (⨆ q : Λ, ⨆ p : cell q, ⟪u p, x⟫) ∂stdGaussian (EuclideanSpace ℝ F₀) :=
        integral_mono hintL hintR hpt
    _ ≤ _ := hmain
    _ ≤ _ := hfin

end Modulus

open Modulus in
/-- **E2** (ext:dudley proved in the form used; SD (5.24)): the modulus of `G` on the
unit energy ball, uniformly in the number `m` of transverse coordinates. -/
theorem P_E2_modulus : ∃ C : ℝ, ∀ (m n : ℕ), 1 ≤ m → ∀ a : ℝ, 0 < a → a ≤ 1 →
    ∀ S : Finset (Vg (Rd m) n × Vg (Rd m) n),
      (∀ p ∈ S, energy (p.1 : ℝ → Rd m) ≤ 1 ∧ energy (p.2 : ℝ → Rd m) ≤ 1 ∧
        l1 (p.1 : ℝ → Rd m) p.2 ≤ a) →
      gaussianExpectedMax S
        (fun p p' => gCov (p.1 : ℝ → Rd m) p'.1 - gCov (p.1 : ℝ → Rd m) p'.2
          - gCov (p.2 : ℝ → Rd m) p'.1 + gCov (p.2 : ℝ → Rd m) p'.2) (fun _ => 0)
        ≤ C * Real.sqrt (m * 2 ^ n * a * Real.log (C / a)) :=
  ⟨100, fun _ _ hm _ ha ha1 S hS => modulus_le hm ha ha1 S hS⟩

end LFPPSmallDisorder
