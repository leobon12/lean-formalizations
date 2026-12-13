import SmallParameterAllDim.F.SegPairing.Kolm

/-!
# F §2 (PG-SP): proof of F's companion target `segPairing_spec`

F Lemma 2.1 (p. 5) for the mollifier `bumpTest`, and F p. 2 ("the `L²` limit of smooth pairings"):
for `d ≥ 2` and every pinned LGF `h` on any probability space,

* almost surely the mollified segment pairings `∫ ⟨h, ψ_{n,z}⟩ μ_[x,y](dz)` converge to `segPairing h x y` at
  **every** pair `x ≠ y` at once, and `(x, y) ↦ segLenPairing h x y = |x - y| segPairing h x y` is continuous
  on `ℝ^d × ℝ^d` (including the diagonal, where it vanishes);
* at each fixed pair `x ≠ y` the convergence also holds in `L²(P)`.

`SmallParameterAllDim.F.segPairing_spec` has exactly the statement of the frozen anchor
`SmallParameterAllDim/Frozen/F/SegPairingSpec.lean` (the provider
`SmallParameterAllDim.Provider.F.segPairing_spec` can be `SmallParameterAllDim.F.segPairing_spec`).

Route (files under `F/SegPairing/`): `Bump.lean` (the mollified segment measure `segMol ε x y` as one test function
at every continuous scale `ε > 0`, with law `x + U(y - x) + εV`), `Law.lean` (growth, coupling and the transport
bound for the log kernel), `Moment.lean` (Gaussian moments of the increments of
`Z_ε(x, y) = |x - y| (⟨h, segMol ε x y⟩ - ⟨h, φ_*⟩)`, `E[(ΔZ)²] ≤ K_R |Δ(ε, x, y)|`), `Kolm.lean` (a.s. convergence
at a fixed pair, Fatou at `ε = 0`, Kolmogorov–Čentsov in `2d + 1` parameters). Here: the continuous modification
`Y` agrees with `Z` on the slices `ε = 2^{-n}` (countable dense set + continuity of each slice), so
`Z_{2^{-n}}(x, y) → Y(0, x, y)` for all `(x, y)`; hence `segPairing = Y(0, x, y)/|x - y| + ⟨h, φ_*⟩` off the diagonal and
`segLenPairing = Y(0, ·, ·) + |x - y| ⟨h, φ_*⟩` everywhere. The pinning `h₁(0) = 0` is not needed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace SmallParameterAllDim.F.SegPair

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open HigherDimLFPP.Upper (segMeasure)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

/-! ### Coordinates of a pair of endpoints -/

/-- `(x, y) ↦ (x₁, …, x_d, y₁, …, y_d)`. -/
def wOf (x y : Rd d) : Fin (d + d) → ℝ := Fin.append (WithLp.ofLp x) (WithLp.ofLp y)

/-- `w ↦ (w₁, …, w_d)`. -/
def wX (w : Fin (d + d) → ℝ) : Rd d := WithLp.toLp 2 fun i => w (Fin.castAdd d i)

/-- `w ↦ (w_{d+1}, …, w_{2d})`. -/
def wY (w : Fin (d + d) → ℝ) : Rd d := WithLp.toLp 2 fun i => w (Fin.natAdd d i)

theorem wX_wOf (x y : Rd d) : wX (wOf x y) = x := by
  simp only [wX, wOf, Fin.append_left]

theorem wY_wOf (x y : Rd d) : wY (wOf x y) = y := by
  simp only [wY, wOf, Fin.append_right]

theorem pX_cons (e : ℝ) (w : Fin (d + d) → ℝ) :
    pX (Fin.cons e w : Fin (d + d + 1) → ℝ) = wX w := by
  simp only [pX, wX, Fin.cons_succ]

theorem pY_cons (e : ℝ) (w : Fin (d + d) → ℝ) :
    pY (Fin.cons e w : Fin (d + d + 1) → ℝ) = wY w := by
  simp only [pY, wY, Fin.cons_succ]

theorem continuous_wX : Continuous (wX (d := d)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)

theorem continuous_wY : Continuous (wY (d := d)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)

theorem continuous_wOf : Continuous fun p : Rd d × Rd d => wOf p.1 p.2 := by
  refine continuous_pi fun j => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [wOf, Fin.append_left]
    exact (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
  · simp only [wOf, Fin.append_right]
    exact (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)

theorem continuous_cons' : Continuous fun p : ℝ × (Fin (d + d) → ℝ) =>
    (Fin.cons p.1 p.2 : Fin (d + d + 1) → ℝ) := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]; exact continuous_fst
  · simp only [Fin.cons_succ]; exact (continuous_apply j).comp continuous_snd

omit [MeasurableSpace Ω] in
theorem kProc_cons_two_pow_inv (n : ℕ) (w : Fin (d + d) → ℝ) (ω : Ω) :
    kProc h (Fin.cons ((2 : ℝ) ^ n)⁻¹ w) ω = zMol (h ω) ((2 : ℝ) ^ n)⁻¹ (wX w) (wY w) := by
  have h0 : 0 < (Fin.cons ((2 : ℝ) ^ n)⁻¹ w : Fin (d + d + 1) → ℝ) 0 := by
    rw [Fin.cons_zero]; positivity
  rw [kProc_of_pos h0, pX_cons, pY_cons, pE, Fin.cons_zero,
    clampE_of_mem (by positivity) (two_pow_inv_le_one n)]

omit [MeasurableSpace Ω] in
theorem kProc_cons_zero (w : Fin (d + d) → ℝ) (ω : Ω) :
    kProc h (Fin.cons 0 w) ω = zLim (h ω) (wX w) (wY w) := by
  have h0 : (Fin.cons 0 w : Fin (d + d + 1) → ℝ) 0 ≤ 0 := by rw [Fin.cons_zero]
  rw [kProc_of_nonpos h0, pX_cons, pY_cons]

/-- The slices `ε = 2^{-n}` of `Z` are continuous in the endpoints. -/
theorem continuous_zMol_slice (g : DistRd d) (n : ℕ) :
    Continuous fun w : Fin (d + d) → ℝ => zMol g ((2 : ℝ) ^ n)⁻¹ (wX w) (wY w) := by
  have e : (fun w : Fin (d + d) → ℝ => zMol g ((2 : ℝ) ^ n)⁻¹ (wX w) (wY w)) =
      fun w => dist (wX w) (wY w) *
        ((∫ z, g (bumpTest n z) ∂(segMeasure (wX w) (wY w))) - g (refTest d)) := by
    funext w
    rw [zMol, integral_segMeasure_eq_apply_segMol]
  rw [e]
  have hc := (continuous_integral_segMeasure g n).comp (continuous_wX.prodMk continuous_wY)
  exact (continuous_wX.dist continuous_wY).mul (hc.sub continuous_const)

/-! ### The almost-sure part -/

/-- **A.s. convergence at all pairs and joint continuity** (F Lemma 2.1 for `bumpTest`). -/
theorem ae_continuous_segLenPairing [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (hh : IsWholeSpaceLGF h P) :
    ∀ᵐ ω ∂P, Continuous (fun p : Rd d × Rd d => segLenPairing (h ω) p.1 p.2) ∧
      ∀ x y : Rd d, x ≠ y →
        Tendsto (fun n : ℕ => ∫ z, h ω (bumpTest n z) ∂(segMeasure x y)) atTop
          (𝓝 (segPairing (h ω) x y)) := by
  obtain ⟨Y, hYc, hYZ⟩ := exists_continuous_modification_kProc (P := P) hd hh
  have hcount : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ s : Fin (d + d) → ℚ,
      Y (Fin.cons ((2 : ℝ) ^ n)⁻¹ fun i => (s i : ℝ)) ω =
        kProc h (Fin.cons ((2 : ℝ) ^ n)⁻¹ fun i => (s i : ℝ)) ω := by
    rw [ae_all_iff]; intro n
    rw [ae_all_iff]; intro s
    exact hYZ _
  filter_upwards [hcount] with ω hω
  -- agreement on the slices `ε = 2^{-n}`
  have hslice : ∀ n : ℕ, ∀ w : Fin (d + d) → ℝ,
      Y (Fin.cons ((2 : ℝ) ^ n)⁻¹ w) ω = zMol (h ω) ((2 : ℝ) ^ n)⁻¹ (wX w) (wY w) := by
    intro n
    have hdense : Dense (Set.pi univ fun _ : Fin (d + d) => range ((↑) : ℚ → ℝ)) :=
      dense_pi univ fun i _ => Rat.denseRange_cast
    have hc1 : Continuous fun w : Fin (d + d) → ℝ => Y (Fin.cons ((2 : ℝ) ^ n)⁻¹ w) ω :=
      (hYc ω).comp (continuous_cons'.comp (continuous_const.prodMk continuous_id))
    have hext := Continuous.ext_on hdense hc1 (continuous_zMol_slice (h ω) n) (fun w hw => by
      have hw' : ∀ i, ∃ q : ℚ, (q : ℝ) = w i := fun i => hw i (mem_univ i)
      choose s hs using hw'
      have ev : w = fun i => (s i : ℝ) := funext fun i => (hs i).symm
      subst ev
      rw [hω n s, kProc_cons_two_pow_inv])
    exact fun w => congrFun hext w
  -- the limit `W(x, y) = Y(0, x, y)`
  set W : Rd d × Rd d → ℝ := fun p => Y (Fin.cons 0 (wOf p.1 p.2)) ω with hW
  have hWc : Continuous W :=
    (hYc ω).comp (continuous_cons'.comp (continuous_const.prodMk continuous_wOf))
  have hlimZ : ∀ x y : Rd d,
      Tendsto (fun n : ℕ => zMol (h ω) ((2 : ℝ) ^ n)⁻¹ x y) atTop (𝓝 (W (x, y))) := by
    intro x y
    have hq : Tendsto (fun n : ℕ => (Fin.cons ((2 : ℝ) ^ n)⁻¹ (wOf x y) : Fin (d + d + 1) → ℝ))
        atTop (𝓝 (Fin.cons 0 (wOf x y))) :=
      (continuous_cons'.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp
        tendsto_two_pow_inv
    refine (((hYc ω).tendsto _).comp hq).congr fun n => ?_
    simp only [Function.comp_apply]
    rw [hslice n, wX_wOf, wY_wOf]
  have hH : ∀ x y : Rd d, x ≠ y →
      Tendsto (fun n : ℕ => ∫ z, h ω (bumpTest n z) ∂(segMeasure x y)) atTop
        (𝓝 (W (x, y) / dist x y + h ω (refTest d))) := by
    intro x y hxy
    have hd0 : dist x y ≠ 0 := dist_ne_zero.2 hxy
    refine ((hlimZ x y).div_const (dist x y)).add_const (h ω (refTest d)) |>.congr fun n => ?_
    rw [zMol, integral_segMeasure_eq_apply_segMol]
    field_simp
    ring
  have hsp : ∀ x y : Rd d, x ≠ y → segPairing (h ω) x y = W (x, y) / dist x y + h ω (refTest d) :=
    fun x y hxy => (hH x y hxy).limUnder_eq
  refine ⟨?_, fun x y hxy => (hsp x y hxy) ▸ hH x y hxy⟩
  have heq : (fun p : Rd d × Rd d => segLenPairing (h ω) p.1 p.2) =
      fun p => W p + dist p.1 p.2 * h ω (refTest d) := by
    funext p
    obtain ⟨x, y⟩ := p
    by_cases hxy : x = y
    · subst hxy
      have hW0 : W (x, x) = 0 := by
        refine tendsto_nhds_unique (hlimZ x x) ?_
        simp only [zMol, dist_self, zero_mul]
        exact tendsto_const_nhds
      simp only [segLenPairing, dist_self, zero_mul, hW0, add_zero]
    · simp only [segLenPairing]
      rw [hsp x y hxy]
      have hd0 : dist x y ≠ 0 := dist_ne_zero.2 hxy
      field_simp
  rw [heq]
  exact hWc.add ((continuous_fst.dist continuous_snd).mul continuous_const)

/-! ### The `L²` part -/

theorem norm_cons_sub_cons (a : ℝ) (w : Fin (d + d) → ℝ) :
    ‖(Fin.cons a w : Fin (d + d + 1) → ℝ) - Fin.cons 0 w‖ ≤ |a| := by
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg a)).2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Fin.cons_zero]
  · simp [Fin.cons_succ]

theorem cons_mem_boxD {a : ℝ} (ha : |a| ≤ 1) (w : Fin (d + d) → ℝ) {R : ℕ} (hR : ‖w‖ + 1 ≤ R) :
    (Fin.cons a w : Fin (d + d + 1) → ℝ) ∈ QuantumZipper.KolmD.boxD R := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Fin.cons_zero]; linarith [norm_nonneg w]
  · rw [Fin.cons_succ]
    have := norm_le_pi_norm w j
    rw [Real.norm_eq_abs] at this
    linarith

/-- **`L²` convergence at a fixed pair** (F p. 2). -/
theorem tendsto_eLpNorm_segPairing [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (hh : IsWholeSpaceLGF h P) {x y : Rd d} (hxy : x ≠ y) :
    Tendsto (fun n : ℕ => eLpNorm (fun ω => (∫ z, h ω (bumpTest n z)
        ∂(segMeasure x y)) - segPairing (h ω) x y) 2 P) atTop (𝓝 0) := by
  set w := wOf x y with hw
  obtain ⟨R, hR⟩ := exists_nat_ge (‖w‖ + 1)
  obtain ⟨K, hK0, hK⟩ := momentBound_kProc (P := P) hd hh 1 R
  have hd0 : 0 < dist x y := dist_pos.2 hxy
  set c : ℝ := K / dist x y ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hbound : ∀ n : ℕ, eLpNorm (fun ω => (∫ z, h ω (bumpTest n z) ∂(segMeasure x y)) -
      segPairing (h ω) x y) 2 P ≤ ENNReal.ofReal (c * ((2 : ℝ) ^ n)⁻¹) ^ (1 / (2 : ℝ)) := by
    intro n
    have hmem := hK _ (cons_mem_boxD (a := ((2 : ℝ) ^ n)⁻¹)
      (by rw [abs_of_pos (by positivity)]; exact two_pow_inv_le_one n) w hR)
      _ (cons_mem_boxD (a := 0) (by simp) w hR)
    have hpt : ∀ ω, kProc h (Fin.cons ((2 : ℝ) ^ n)⁻¹ w) ω - kProc h (Fin.cons 0 w) ω =
        dist x y * ((∫ z, h ω (bumpTest n z) ∂(segMeasure x y)) - segPairing (h ω) x y) := by
      intro ω
      rw [kProc_cons_two_pow_inv, kProc_cons_zero, hw, wX_wOf, wY_wOf, zMol, zLim,
        integral_segMeasure_eq_apply_segMol]
      ring
    simp_rw [hpt] at hmem
    have hnorm := norm_cons_sub_cons ((2 : ℝ) ^ n)⁻¹ w
    rw [abs_of_pos (by positivity)] at hnorm
    have hmem' : ∫⁻ ω, ENNReal.ofReal (|(∫ z, h ω (bumpTest n z) ∂(segMeasure x y)) -
        segPairing (h ω) x y| ^ 2) ∂P ≤ ENNReal.ofReal (c * ((2 : ℝ) ^ n)⁻¹) := by
      have e : ∀ ω, ENNReal.ofReal (|dist x y * ((∫ z, h ω (bumpTest n z) ∂(segMeasure x y)) -
          segPairing (h ω) x y)| ^ (2 * 1)) = ENNReal.ofReal (dist x y ^ 2) *
          ENNReal.ofReal (|(∫ z, h ω (bumpTest n z) ∂(segMeasure x y)) -
            segPairing (h ω) x y| ^ 2) := by
        intro ω
        rw [← ENNReal.ofReal_mul (by positivity), abs_mul, abs_of_pos hd0, mul_pow]
      simp_rw [e] at hmem
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hmem
      have hpos : ENNReal.ofReal (dist x y ^ 2) ≠ 0 := by
        rw [ENNReal.ofReal_ne_zero_iff]; positivity
      rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top)] at hmem
      refine hmem.trans ?_
      rw [← ENNReal.ofReal_div_of_pos (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [pow_one, hc, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm hK0) (by positivity)
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    refine le_trans (le_of_eq ?_) hmem'
    refine lintegral_congr fun ω => ?_
    rw [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofNat,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two]
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (c * ((2 : ℝ) ^ n)⁻¹) ^ (1 / (2 : ℝ))) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (c * ((2 : ℝ) ^ n)⁻¹)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => c * ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
        simpa using tendsto_two_pow_inv.const_mul c
      have := (ENNReal.continuous_ofReal.tendsto 0).comp h0
      rwa [ENNReal.ofReal_zero] at this
    have h2 := ((ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0).comp h1
    rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => bot_le) hbound

end SmallParameterAllDim.F.SegPair

namespace SmallParameterAllDim.F

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

/-- **The segment pairing is F's continuous version** (F Lemma 2.1, p. 5; F p. 2). For `d ≥ 2`, on every pinned LGF:
almost surely, `(x, y) ↦ L_h(x, y)` is continuous and the mollified segment pairings converge to `segPairing` at
every pair of distinct endpoints; and for each pair of distinct endpoints the convergence also holds in `L²`. -/
theorem segPairing_spec :
    ∀ d : ℕ, 2 ≤ d →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsNormalizedLGF h P →
      (∀ᵐ ω ∂P, Continuous (fun p : Rd d × Rd d => segLenPairing (h ω) p.1 p.2) ∧
        ∀ x y : Rd d, x ≠ y →
          Tendsto (fun n : ℕ => ∫ z, h ω (bumpTest n z) ∂(HigherDimLFPP.Upper.segMeasure x y)) atTop
            (𝓝 (segPairing (h ω) x y))) ∧
      ∀ x y : Rd d, x ≠ y →
        Tendsto (fun n : ℕ => eLpNorm (fun ω => (∫ z, h ω (bumpTest n z)
            ∂(HigherDimLFPP.Upper.segMeasure x y)) - segPairing (h ω) x y) 2 P) atTop (𝓝 0) := by
  intro d hd Ω _ P _ h hh
  exact ⟨SegPair.ae_continuous_segLenPairing hd hh.1,
    fun x y hxy => SegPair.tendsto_eLpNorm_segPairing hd hh.1 hxy⟩

end SmallParameterAllDim.F
