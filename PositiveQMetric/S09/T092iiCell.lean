import PositiveQMetric.S09.T092iiRef
import PositiveQMetric.S09.T092iiCellGeo
import PositiveQMetric.S09.T092iiCellSharp

/-!
# T09-2ii (8): Lemma 9.1 at cell scale for the convolution field

`t092ii_cell_level_tail`: on the copy space, almost surely, simultaneously for every cell of a countable
family of centers `z`, every center `c₀` and box `Sb`, every coordinate `j`, every coarse level `c'` and
oscillation `G` of the coarse convolution on the cell's band, every bound `L`, and every connected
polygonal core `K'` in the cell's band that covers the cell's window
`J = Ioo (z_j - 2^{-K} r₁) (z_j + 2^{-K} r₁)` and has old mass at most `2^{-K} e^{ξ(c'+G)} L` (the form of
`s08_cell_nets_cross`), there is a section `s` of `J` in `K'` with
`|{t ∈ J : v < Z(s t)}| ≤ |J| min(1, A e^{-cv})` for the old barrier `Z = s06_barrier H m n c₀ α`, where
`A = (1 + C0 e^{2ξG} L / C_{n-K}) e^{c Z*} e^{c B}`, `Z* = t092iiRefZ` read at the cell coordinates and
`B = 2 T_{n,K}` (the old sharp suprema over the box through depth `K`).

Route: rescale the core to reference coordinates (`t092iiRefTrace`), compare masses through the a.s.
identity of the old convolution field with coarse part plus reference field (`ae_cell_ref_eq_copyDiff`),
apply the reference level tail (`t092ii_ref_level_tail`), split the barrier at the cell into the coarse
bound `B` and the reference fine barrier (`t092ii_barrier_le` with the a.s. sharp identity
`t092ii_ae_cell_sharp`), and transfer the section back (`t092ii_section_transfer`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- Points of the box are dominated by `T_{N,m}`. -/
theorem t092ii_abs_le_depthSupMax {Ω : Type*} {H : ℕ → Space d → Ω → ℝ}
    (hc : ∀ j ω, Continuous fun z => H j z ω) (x₀ : Space d) (R : ℝ) (N m : ℕ) (ω : Ω) {k : ℕ}
    (hk : k ≤ min m N) {x : Space d} (hx : x ∈ Osc.box x₀ R) :
    |H k x ω| ≤ depthSupMax H x₀ R N m ω := by
  unfold depthSupMax
  have hkr : k ∈ Finset.range (min m N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  refine le_trans ?_ (Finset.le_sup' (fun j => ⨆ z : Osc.box x₀ R, |H j z ω|) hkr)
  have hbdd : BddAbove (range fun z : Osc.box x₀ R => |H k z ω|) := by
    obtain ⟨B, hB⟩ := (Osc.isCompact_box x₀ R).bddAbove_image ((hc k ω).abs.continuousOn)
    refine ⟨B, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hB ⟨z.1, z.2, rfl⟩
  exact le_ciSup hbdd ⟨x, hx⟩

/-- The old sharp fields of the copy space. -/
abbrev t092iiOldH (Kn : NoiseKernel d) (K Mb : ℕ) (k : ℕ) (x : Space d)
    (p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)) : ℝ :=
  coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn k) (copyOldPoint p) x

/-- The reference crossing envelope `C_N`. -/
abbrev t092iiEnv (Kn : NoiseKernel d) (ρ : Mollifier d) (xi p₀ : ℝ) (R : ℕ) (η₇ : ℝ) (N : ℕ) : ℝ :=
  crossingEnvelope (lowCrossingQuantile stdP (convField ρ (refFine Kn)) xi p₀ R)
    (1 - xi * annularQ Kn xi - η₇) N

/-- **Lemma 9.1 at cell scale for the convolution field.** -/
theorem t092ii_cell_level_tail (Kn : NoiseKernel d) (ρ : Mollifier d)
    {R_K : ℝ} (hRK0 : 0 ≤ R_K) (hK : ∀ v, R_K ≤ ‖v‖ → Kn.1 v = 0)
    {Rρ : ℝ} (hRρ0 : 0 ≤ Rρ) (hRρ : ∀ v, Rρ ≤ ‖v‖ → ρ.1 v = 0)
    {xi : ℝ} (hxi : 0 < xi) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {theta : ℝ≥0∞} (htheta : theta ≤ 1) (hcount : (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹)
    (hsmall : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + (R_K + Rρ))⌉₊ + 1) ^ d))
    {r₀ r₁ η : ℝ} (hr₁ : 0 < r₁) (hη : 0 ≤ η)
    {delta alpha η₇ c : ℝ} (hdelta : 0 < delta) (hα : 0 ≤ alpha)
    (hγ : 0 < 1 + xi * alpha - xi * annularQ Kn xi - delta) (hη₇ : 0 < η₇)
    (hη₇δ : η₇ ≤ delta / 3) (hc : 0 < c) (hcξ : c ≤ xi) :
    ∃ (Mdep : ℕ → Coord → ℕ) (C0 : ℝ), 1 ≤ C0 ∧
      (∀ N, Measurable (t092iiRefZ Kn Mdep (r₁ + η) N)) ∧
      (∀ q : ℝ, 0 < q → ∃ Dq : ℝ, 0 ≤ Dq ∧ ∀ N : ℕ,
        Integrable (fun y => Real.exp (q * t092iiRefZ Kn Mdep (r₁ + η) N y)) stdP ∧
        (∫ y, Real.exp (q * t092iiRefZ Kn Mdep (r₁ + η) N y) ∂stdP) ≤ Dq) ∧
      ∀ (K Mb n m : ℕ), m ≤ K → K ≤ n → ∀ {ι : Type} [Countable ι] (zc : ι → Space d),
      ∀ᵐ p ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
        ∀ (i : ι) (c₀ : Space d) (Sb : ℝ) (j : Fin d) (c' G Lref : ℝ)
          (K' : PolygonalTrace (Space d)),
        c₀ ∈ Osc.box (0 : Space d) Sb → K'.trace ⊆ Osc.box (0 : Space d) Sb → 0 ≤ Lref →
        (∀ u ∈ cbox (0 : Space d) (r₁ + η),
          |coarseMollification ρ (n : ℝ≥0)
              (coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (splitEquiv.symm (p.1, 0)))
              (zc i + (dyadicScale (K : ℝ≥0)).1 • u) - c'| ≤ G) →
        IsPreconnected K'.trace →
        K'.trace ⊆ blockHomothety (zc i) (dyadicScale (K : ℝ≥0)).1 ''
            ((fun x => zc i + x) '' s08Band (r₀ - η) (r₁ + η)) →
        Ioo (zc i j - (dyadicScale (K : ℝ≥0)).1 * r₁) (zc i j + (dyadicScale (K : ℝ≥0)).1 * r₁) ⊆
          (fun x : Space d => x j) '' K'.trace →
        K'.mass (fun x => ENNReal.ofReal (Real.exp (xi *
            coordField (cellSplitBasis d K Mb) (convKernelMap Kn ρ n) (copyOldPoint p) x))) ≤
          ENNReal.ofReal (dyadicScale (K : ℝ≥0)).1 *
            (ENNReal.ofReal (Real.exp (xi * (c' + G))) * ENNReal.ofReal Lref) →
        ∃ s : ℝ → Space d,
          (∀ t ∈ Ioo (zc i j - (dyadicScale (K : ℝ≥0)).1 * r₁)
              (zc i j + (dyadicScale (K : ℝ≥0)).1 * r₁), s t ∈ K'.trace ∧ s t j = t) ∧
          ∀ v : ℝ, 0 ≤ v →
            volume.real {t | t ∈ Ioo (zc i j - (dyadicScale (K : ℝ≥0)).1 * r₁)
                (zc i j + (dyadicScale (K : ℝ≥0)).1 * r₁) ∧
                v < s06_barrier (fun k x => t092iiOldH Kn K Mb k x p) m n c₀ alpha (s t)} ≤
              volume.real (Ioo (zc i j - (dyadicScale (K : ℝ≥0)).1 * r₁)
                (zc i j + (dyadicScale (K : ℝ≥0)).1 * r₁)) *
                min 1 (crossingBarrierAmplitude C0 c
                    (Real.exp (2 * xi * G) * Lref / t092iiEnv Kn ρ xi p₀ R η₇ (n - K))
                    (t092iiRefZ Kn Mdep (r₁ + η) (n - K) (cellPoint K Mb (zc i) p)) *
                  Real.exp (c * (2 * depthSupMax (t092iiOldH Kn K Mb) 0 Sb n K p)) *
                  Real.exp (-c * v)) := by
  -- the reference theorem with the unit shell geometry `a₁ = 0, κ = r₁/8, a₂ = r₁/2`
  have hA : cbox (0 : Space d) (r₁ / 2 - r₁ / 8) ⊆ obox (0 : Space d) ((⌈r₁⌉₊ + 1 : ℕ) : ℝ) := by
    intro y hy i
    have h1 := hy i
    have h2 : r₁ ≤ (⌈r₁⌉₊ : ℝ) := Nat.le_ceil _
    push_cast
    linarith
  have hT : ∀ (k : ℕ) (x : Space d), ({x} : Set (Space d)) ⊆
      cbox x (0 * (1 + (k : ℝ)) ^ (0 : ℝ) * rscale k) := by
    intro k x
    rw [singleton_subset_iff]
    intro i
    simp
  obtain ⟨Mdep, C0, hC0, -, -, -, hZm, hZmom, htail⟩ := t092ii_ref_level_tail Kn ρ hRK0 hK hRρ0 hRρ
    hxi hR hp₀ hp₁ htheta hcount hsmall (Mo := ⌈r₁⌉₊ + 1) (by omega) (a₁ := 0) (κ := r₁ / 8)
    (a₂ := r₁ / 2) le_rfl (by positivity) (by linarith) hA (cbox (0 : Space d) (r₁ + η))
    (RK := r₁ + η) (by linarith) subset_rfl (Rt := 0) (At := 0) le_rfl le_rfl
    (fun _ x => {x}) hT (annularQ Kn xi) hdelta hα hγ (by linarith : r₁ / 2 < r₁) hc hcξ (r₁ + η)
    (by linarith) η₇ hη₇ hη₇δ
  refine ⟨Mdep, C0, hC0, hZm, hZmom, ?_⟩
  intro K Mb n m hmK hKn ι _ zc
  have hsharp := fun i : ι => t092ii_ae_cell_sharp Kn K Mb (zc i)
  have hdens := fun i : ι => ae_cell_ref_eq_copyDiff Kn ρ (Mb := Mb) hKn (zc i)
  filter_upwards [ae_all_iff.2 hsharp, ae_all_iff.2 hdens] with p hps hpd
  intro i c₀ Sb j c' G Lref K' hc₀ hKb hL hosc hpre hband hcov hmass
  set ε : ℝ := (dyadicScale (K : ℝ≥0)).1 with hεdef
  have hε : 0 < ε := (dyadicScale (K : ℝ≥0)).2
  set z := zc i with hz
  set y := cellPoint K Mb z p with hy
  set A := t092iiRefTrace K' z hε with hAdef
  -- the reference core lies in the reference band
  have hAband : ∀ u ∈ A.trace, u ∈ s08Band (d := d) (r₀ - η) (r₁ + η) := by
    intro u hu
    rw [hAdef, t092iiRefTrace_trace] at hu
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨_, ⟨b, hb, rfl⟩, rfl⟩ := hband hx
    have e : blockHomothety z ε (z + b) = z + ε • b := by
      ext k
      rw [blockHomothety_apply]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    show blockHomothety (0 : Space d) ε⁻¹ (-z + blockHomothety z ε (z + b)) ∈ _
    rw [e, t092ii_refCoord_of z b hε]
    exact hb
  have hAbox : A.trace ⊆ cbox (0 : Space d) (r₁ + η) := by
    intro u hu k
    have := (hAband u hu).1 k
    simp only [PiLp.zero_apply, sub_zero]
    exact this.le
  have hAosc : A.trace ⊆ Osc.box (0 : Space d) (r₁ + η) := by
    intro u hu k
    exact hAbox hu k
  have hpreA := t092iiRefTrace_isPreconnected K' z hε hpre
  have hcovA : Ioo (0 - r₁) (0 + r₁) ⊆ (fun x : Space d => x j) '' A.trace := by
    rw [zero_sub, zero_add]
    exact t092iiRefTrace_cover K' z hε j hcov
  -- mass of the reference core
  have hmassA : A.mass (fun u => ENNReal.ofReal (Real.exp (xi *
      convField ρ (refFine Kn) (n - K) y u))) ≤
      ENNReal.ofReal (Real.exp (2 * xi * G) * Lref) := by
    have hcmp : ∀ x ∈ K'.trace, ENNReal.ofReal (Real.exp (xi * convField ρ (refFine Kn) (n - K) y
        (blockHomothety (0 : Space d) ε⁻¹ (-z + x)))) ≤
        ENNReal.ofReal (Real.exp (-(xi * (c' - G)))) *
          ENNReal.ofReal (Real.exp (xi *
            coordField (cellSplitBasis d K Mb) (convKernelMap Kn ρ n) (copyOldPoint p) x)) := by
      intro x hx
      set u := blockHomothety (0 : Space d) ε⁻¹ (-z + x) with hu
      have hxu : z + ε • u = x := t092ii_refCoord_inv z x hε
      have huA : u ∈ A.trace := by
        rw [hAdef, t092iiRefTrace_trace]
        exact ⟨x, hx, rfl⟩
      have hosc' := hosc u (hAbox huA)
      rw [hxu] at hosc'
      have hX := hpd i u
      change srcX ρ (refFine Kn) (n - K) y u = _ at hX
      have hX' : convField ρ (refFine Kn) (n - K) y u = copyDiff Kn ρ K Mb n p x := by
        rw [← hxu]
        exact hX
      unfold copyDiff at hX'
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      rw [hX']
      have := (abs_le.mp hosc').1
      nlinarith
    refine (t092iiRefTrace_mass_le K' z hε _ _ ENNReal.ofReal_ne_top hcmp).trans ?_
    calc ENNReal.ofReal ε⁻¹ * (ENNReal.ofReal (Real.exp (-(xi * (c' - G)))) *
          K'.mass (fun x => ENNReal.ofReal (Real.exp (xi *
            coordField (cellSplitBasis d K Mb) (convKernelMap Kn ρ n) (copyOldPoint p) x))))
        ≤ ENNReal.ofReal ε⁻¹ * (ENNReal.ofReal (Real.exp (-(xi * (c' - G)))) *
          (ENNReal.ofReal ε * (ENNReal.ofReal (Real.exp (xi * (c' + G))) *
            ENNReal.ofReal Lref))) := by gcongr
      _ = ENNReal.ofReal (ε⁻¹ * (Real.exp (-(xi * (c' - G))) *
            (ε * (Real.exp (xi * (c' + G)) * Lref)))) := by
          rw [ENNReal.ofReal_mul (inv_pos.mpr hε).le, ENNReal.ofReal_mul (Real.exp_pos _).le,
            ENNReal.ofReal_mul hε.le, ENNReal.ofReal_mul (Real.exp_pos _).le]
      _ = ENNReal.ofReal (Real.exp (2 * xi * G) * Lref) := by
          congr 1
          have e : Real.exp (-(xi * (c' - G))) * Real.exp (xi * (c' + G)) =
              Real.exp (2 * xi * G) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [← e, show ε⁻¹ * (Real.exp (-(xi * (c' - G))) *
              (ε * (Real.exp (xi * (c' + G)) * Lref))) = (ε⁻¹ * ε) *
              (Real.exp (-(xi * (c' - G))) * Real.exp (xi * (c' + G)) * Lref) by ring,
            inv_mul_cancel₀ hε.ne', one_mul]
  -- the reference level tail
  obtain ⟨sA, hsA, htailA⟩ := htail (n - K) y (Real.exp (2 * xi * G) * Lref) A j 0
    (by positivity) hpreA hAbox hAosc hmassA hcovA
  rw [zero_sub, zero_add] at hsA htailA
  -- the coarse bound
  set B1 : ℝ := 2 * depthSupMax (t092iiOldH Kn K Mb) 0 Sb n K p with hB1
  have hHc : ∀ k (q : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)),
      Continuous fun x => t092iiOldH Kn K Mb k x q :=
    fun k q => (coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn k) (copyOldPoint q)).continuous
  have hminK : min K n = K := min_eq_left hKn
  have hBle : ∀ x ∈ K'.trace, ∀ k ≤ K,
      |t092iiOldH Kn K Mb k x p| + |t092iiOldH Kn K Mb m c₀ p| ≤ B1 := by
    intro x hx k hk
    have h1 := t092ii_abs_le_depthSupMax hHc 0 Sb n K p (k := k) (by rw [hminK]; exact hk) (hKb hx)
    have h2 := t092ii_abs_le_depthSupMax hHc 0 Sb n K p (k := m) (by rw [hminK]; exact hmK) hc₀
    rw [hB1]
    linarith
  have hB0 : 0 ≤ B1 := by
    obtain ⟨x, hx⟩ : (K'.trace).Nonempty := by
      have hεr := mul_pos hε hr₁
      obtain ⟨x, hx, -⟩ := hcov (show z j ∈ Ioo (z j - ε * r₁) (z j + ε * r₁) from
        ⟨by linarith, by linarith⟩)
      exact ⟨x, hx⟩
    exact le_trans (by positivity) (hBle x hx K le_rfl)
  -- pointwise barrier bound along the reference section
  set FB : ℝ → ℝ := fun τ => finiteBarrier (n - K)
    (fun j' t => coordField (coordBasis d) (sharpKernelMap Kn j') y (sA t) -
      alpha * j' * Real.log 2) τ with hFB
  have hpt : ∀ τ ∈ Ioo (-r₁) r₁,
      s06_barrier (fun k x => t092iiOldH Kn K Mb k x p) m n c₀ alpha (z + ε • sA τ) ≤
        B1 + FB τ := by
    intro τ hτ
    obtain ⟨hmem, -⟩ := hsA τ hτ
    rw [hAdef, t092iiRefTrace_trace] at hmem
    obtain ⟨x, hx, hxe⟩ := hmem
    have hxz : z + ε • sA τ = x := by rw [← hxe]; exact t092ii_refCoord_inv z x hε
    refine t092ii_barrier_le (fun k x => t092iiOldH Kn K Mb k x p) hmK hKn c₀ hα _
      (hxz ▸ hBle x hx) _ τ ?_
    intro j'
    have e := hps i j' (sA τ)
    simp only [t092iiOldH]
    rw [← e]
  -- the cell-coordinate tail along the reference section
  set Aref : ℝ := crossingBarrierAmplitude C0 c
    (Real.exp (2 * xi * G) * Lref / t092iiEnv Kn ρ xi p₀ R η₇ (n - K))
    (t092iiRefZ Kn Mdep (r₁ + η) (n - K) y) with hAref
  have hAref1 : 1 ≤ Aref := by
    apply one_le_crossingBarrierAmplitude (by linarith) hc.le
    · have hc' : ∀ n, 0 < lowCrossingQuantile stdP (convField ρ (refFine Kn)) xi p₀ R n :=
        fun n => lowCrossingQuantile_pos (Nat.pos_of_ne_zero (NeZero.ne d)) stdP _
          (measurable_convField (refFine_spec Kn) ρ) xi hp₀ hp₁ hR n
      exact div_nonneg (by positivity) (crossingEnvelope_pos hc' _ _).le
    · exact t092iiRefZ_nonneg Kn Mdep (r₁ + η) (n - K) y
  have htailA' : ∀ v : ℝ, 0 ≤ v →
      volume.real {τ | τ ∈ Ioo (-r₁) r₁ ∧
        v < s06_barrier (fun k x => t092iiOldH Kn K Mb k x p) m n c₀ alpha (z + ε • sA τ)} ≤
        volume.real (Ioo (-r₁) r₁) *
          min 1 (Aref * Real.exp (c * B1) * Real.exp (-c * v)) := by
    intro v hv
    have hJfin : volume (Ioo (-r₁) r₁) ≠ ⊤ := measure_Ioo_lt_top.ne
    by_cases hvB : B1 ≤ v
    · have hsub : {τ | τ ∈ Ioo (-r₁) r₁ ∧
          v < s06_barrier (fun k x => t092iiOldH Kn K Mb k x p) m n c₀ alpha (z + ε • sA τ)} ⊆
          {τ | τ ∈ Ioo (-r₁) r₁ ∧ v - B1 < FB τ} := by
        rintro τ ⟨hτ, hlt⟩
        refine ⟨hτ, ?_⟩
        have := hpt τ hτ
        linarith
      have hfin : volume {τ | τ ∈ Ioo (-r₁) r₁ ∧ v - B1 < FB τ} ≠ ⊤ :=
        ne_top_of_le_ne_top hJfin (measure_mono fun τ hτ => hτ.1)
      refine (measureReal_mono hsub hfin).trans ((htailA (v - B1) (by linarith)).trans ?_)
      apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
      apply min_le_min le_rfl (le_of_eq _)
      have e2 : Real.exp (-c * (v - B1)) = Real.exp (c * B1) * Real.exp (-c * v) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [e2]
      ring
    · push_neg at hvB
      have hone : 1 ≤ Aref * Real.exp (c * B1) * Real.exp (-c * v) := by
        rw [mul_assoc, ← Real.exp_add]
        have : 1 ≤ Real.exp (c * B1 + -c * v) := Real.one_le_exp_iff.mpr (by nlinarith)
        nlinarith
      rw [min_eq_left hone, mul_one]
      exact measureReal_mono (fun τ hτ => hτ.1) hJfin
  -- back to cell coordinates
  exact t092ii_section_transfer K' z hε j hr₁ _ (fun τ hτ => hsA τ hτ) htailA'

end PositiveQMetric

#print axioms PositiveQMetric.t092ii_cell_level_tail
