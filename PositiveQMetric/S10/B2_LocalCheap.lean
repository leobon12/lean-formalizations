import PositiveQMetric.S10.B2_LocalArms

/-!
# SV-10.4's localized cheap arms: the deterministic construction

Packet PR-SV-10-B2 (round 2, redirected). On the good events of Lemma 5.4 for the `4d` slabs
`{±(x_k - c_k) ∈ [δ/4, 3δ/8]}` about `c = 0` and `c = e₁` (meshes at depth `m + k₀`) and of the
cell-oscillation tail of §5 (depth `m`, `k₀ + 1` increments), every cheap path from
`obox(0, δ/8)` to `obox(e₁, δ/8)` in the reference cube has two arms carried by one datum of
the localized menu `s10b2Menu δ σ N m`, with the averaged barrier at depth `m` at most `ε_T m`.

* `s10b2SlabA`, `s10b2SlabB`: the slabs;
* `s10b2_continuous_barrier`, `s10b2_avg_shift`: the barrier at depth `m` against depth `m+k₀`,
  averaged along a measurable section;
* `s10b2_one_arm`: one arm per slab from Lemma 5.4's good event (`s10b2_slab_arm`);
* `s10b2_build_T`: the menu datum carrying two arms;
* `s10b2_cheap_det`: the first-exit case analysis, the full deterministic statement.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-! ### Slabs -/

/-- The lower end of slab `l = (side, k, sign)`: `c_k + δ/4` (sign `true`) or `c_k - 3δ/8`
(sign `false`), `c = 0` (side `false`) or `c = e₁` (side `true`). -/
def s10b2SlabA (δ : ℝ) (l : S10b2Slab d) : ℝ :=
  (if l.1 then HigherDimLFPP.e₁ d l.2.1 else 0) + (if l.2.2 then δ / 4 else -(3 * δ / 8))

/-- The upper end of slab `l`. -/
def s10b2SlabB (δ : ℝ) (l : S10b2Slab d) : ℝ := s10b2SlabA δ l + δ / 8

theorem s10b2_e₁_zero (hd : 0 < d) : HigherDimLFPP.e₁ d ⟨0, hd⟩ = 1 := by
  simp [HigherDimLFPP.e₁]

/-! ### The barrier at depth `m` against depth `m + k` along a section -/

theorem s10b2_continuous_barrier (alpha : ℝ) (m n : ℕ) {Hf : ℕ → Space d → ℝ}
    (hc : ∀ k, Continuous (Hf k)) (z : Space d) :
    Continuous (fun x => barrier alpha m n Hf z x) := by
  unfold barrier
  exact Continuous.finset_sup'_apply _ (fun j _ =>
    continuous_const.max (((hc (m + j)).sub continuous_const).sub continuous_const))

/-- **Averaged barrier shift.** Along a measurable section inside `B(c, ρ)`, if the first `k+1`
increments about `c` are at most `O` on `B(c, ρ)`, the average of the depth-`m` barrier is at
most the average of the depth-`(m+k)` barrier plus `O`. -/
theorem s10b2_avg_shift {alpha : ℝ} (halpha : 0 ≤ alpha) {m k n : ℕ} (hmn : m + k ≤ n)
    {Hf : ℕ → Space d → ℝ} (hc : ∀ j, Continuous (Hf j)) {c : Space d} {ρr O : ℝ}
    (hρr : 0 < ρr) (hO0 : 0 ≤ O)
    (hosc : ∀ j ≤ k, ∀ x ∈ Metric.ball c ρr, |Hf (m + j) x - Hf m c| ≤ O)
    {lo hi : ℝ} (hlh : lo < hi) {sec : ℝ → Space d} (hsec : Measurable sec)
    (hin : ∀ t ∈ Icc lo hi, sec t ∈ Metric.ball c ρr) :
    (hi - lo)⁻¹ * ∫ t in Icc lo hi, barrier alpha m n Hf c (sec t) ≤
      (∫ t in Icc lo hi, barrier alpha (m + k) n Hf c (sec t)) / (hi - lo) + O := by
  have hbd : ∀ m' : ℕ, IntegrableOn (fun t => barrier alpha m' n Hf c (sec t)) (Icc lo hi) := by
    intro m'
    have hcont := s10b2_continuous_barrier alpha m' n hc c
    obtain ⟨B, hB⟩ := (isCompact_closedBall c ρr).exists_bound_of_continuousOn hcont.continuousOn
    refine Measure.integrableOn_of_bounded (M := B) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (hcont.measurable.comp hsec).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht => ?_)
    exact hB _ (Metric.ball_subset_closedBall (hin t ht))
  have hpt : ∀ t ∈ Icc lo hi, barrier alpha m n Hf c (sec t) ≤
      barrier alpha (m + k) n Hf c (sec t) + O := fun t ht =>
    s10b2_barrier_le_shift halpha hmn Hf c (sec t) hO0
      (fun j hj => hosc j hj _ (hin t ht)) (hosc k le_rfl c (Metric.mem_ball_self hρr))
  have hmono := setIntegral_mono_on (hbd m) ((hbd (m + k)).add (integrableOn_const
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))) measurableSet_Icc hpt
  simp only [Pi.add_apply] at hmono
  rw [integral_add (hbd (m + k)) (integrableOn_const
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)), setIntegral_const,
    Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at hmono
  have hpos : 0 < hi - lo := by linarith
  have hinv : 0 < (hi - lo)⁻¹ := inv_pos.mpr hpos
  set I1 := ∫ t in Icc lo hi, barrier alpha m n Hf c (sec t) with hI1
  set I2 := ∫ t in Icc lo hi, barrier alpha (m + k) n Hf c (sec t) with hI2
  have h1 : (hi - lo)⁻¹ * I1 ≤ (hi - lo)⁻¹ * (I2 + (hi - lo) * O) :=
    mul_le_mul_of_nonneg_left hmono hinv.le
  have heq : (hi - lo)⁻¹ * (I2 + (hi - lo) * O) = I2 / (hi - lo) + O := by
    field_simp
  linarith

/-! ### One arm per slab -/

theorem s10b2_rev_rel {γ : ℝ → Space d} (rev : Bool) :
    ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
      ∃ u' v' : ℝ, 0 ≤ u' ∧ u' < v' ∧ v' ≤ 1 ∧
        (fun τ => γ (if rev then 0 + 1 - τ else τ)) '' Icc u v = γ '' Icc u' v' := by
  intro u v hu huv hv
  cases rev
  · exact ⟨u, v, hu, huv, hv, by simp⟩
  · refine ⟨1 - v, 1 - u, by linarith, by linarith, by linarith, ?_⟩
    simp only [if_true]
    rw [show (fun τ => γ (0 + 1 - τ)) = γ ∘ (fun τ => 0 + 1 - τ) from rfl, image_comp]
    congr 1
    ext τ
    simp only [mem_image, mem_Icc]
    constructor
    · rintro ⟨τ0, ⟨h1, h2⟩, rfl⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; exact ⟨1 - τ, ⟨by linarith, by linarith⟩, by ring⟩

/-- **One arm in one slab.** On Lemma 5.4's good event for slab `l` (mesh depth `m'`), a cheap
path `γ` whose (possibly reversed) restriction to `[s,t]` crosses the slab increasingly and stays
in `cbox(c₀, ρ₀)` has an arm (arm data on `γ`) at a mesh center within `cbox(c₀, ρ₀ + r_{m'}/4)`. -/
theorem s10b2_one_arm {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → C(Space d, ℝ)} {Hf : ℕ → Space d → Ω → ℝ} {xi Qa p₀ : ℝ} {R : ℕ}
    {alpha L eps δ : ℝ} {σ : S10b2Slab d → ℕ → ℝ} {N : S10b2Slab d → ℕ → ℕ}
    {zeta : S10b2Slab d → ℝ} {eta : ℝ} {m' n : ℕ} {ω : Ω} (l : S10b2Slab d)
    (hgood : S05Lemma54Good P X Hf xi Qa p₀ R 2 l.2.1 (s10b2SlabA δ l) (s10b2SlabB δ l) alpha L
      eps (σ l) (N l) (zeta l) eta m' n ω)
    {γ : ℝ → Space d} {x y : Space d} (hγpc : HigherDimLQGMetric.IsPiecewiseC1Path γ x y)
    (hγmap : MapsTo γ (Icc 0 1) (cbox (0 : Space d) 2))
    (hcost : weightedLength xi (X n ω) γ ≤
      ENNReal.ofReal (L * crossingEnvelope (lowCrossingQuantile P X xi p₀ R)
        (1 - xi * Qa - eta) n))
    (rev : Bool) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (h0 : γ (if rev then 0 + 1 - s else s) l.2.1 ≤ s10b2SlabA δ l)
    (h1 : s10b2SlabB δ l ≤ γ (if rev then 0 + 1 - t else t) l.2.1)
    {c₀ : Space d} {ρ₀ : ℝ}
    (hreg : ∀ τ ∈ Icc s t, γ (if rev then 0 + 1 - τ else τ) ∈ cbox c₀ ρ₀) :
    ∃ z ∈ boxF (0 : Zd d) (N l m'), latPt (σ l m') z ∈ cbox c₀ (ρ₀ + rscale m' / 4) ∧
      ∃ (u v : ℝ) (j' : Fin d) (g : ℤ),
        S06ArmData Hf alpha eps m' n ω γ (latPt (σ l m') z) u v j' g := by
  set Pp : ℝ → Space d := fun τ => γ (if rev then 0 + 1 - τ else τ) with hPp
  have hγc : ContinuousOn γ (Icc 0 1) := hγpc.continuousOn
  have hrefl : ∀ τ ∈ Icc (0 : ℝ) 1, (if rev then 0 + 1 - τ else τ) ∈ Icc (0 : ℝ) 1 := by
    intro τ hτ
    cases rev
    · simpa using hτ
    · simp only [if_true]; constructor <;> linarith [hτ.1, hτ.2]
  have hPc : ContinuousOn Pp (Icc 0 1) := by
    cases rev
    · simpa [hPp] using hγc
    · simp only [hPp, if_true]
      exact hγc.comp (by fun_prop) fun τ hτ => by simpa using hrefl τ hτ
  have hsub : Icc s t ⊆ Icc 0 1 := Icc_subset_Icc hs ht
  have hPmap : MapsTo Pp (Icc s t) (cbox (0 : Space d) 2) := fun τ hτ =>
    hγmap (hrefl τ (hsub hτ))
  have hPcost : HigherDimLQGMetric.curveLengthWith (weightedDistanceIn xi (X n ω) univ) Pp s t ≤
      ENNReal.ofReal (L * crossingEnvelope (lowCrossingQuantile P X xi p₀ R)
        (1 - xi * Qa - eta) n) :=
    (s06_curveLength_le_lfpp (xi := xi) (φ := X n ω) hγpc rev hs hst ht).trans hcost
  obtain ⟨z, hz, u, v, hsu, huv, hvt, hball, hdist, j', g, hw1, hw2, hcov, hbar⟩ :=
    s10b2_slab_arm hgood hst (hPc.mono hsub) hPmap h0 h1 hPcost
  obtain ⟨u', v', hdat⟩ := s06_armData_of_slabArm (H := Hf) (ω := ω) (alpha := alpha)
    (eps := eps) (m := m') (n := n) (s10b2_rev_rel rev) (hs.trans hsu) huv (hvt.trans ht) hball
    hw1 hw2 hcov hbar
  refine ⟨z, hz, fun k => ?_, u', v', j', g, hdat⟩
  have hreg' : |Pp u k - c₀ k| ≤ ρ₀ := hreg u ⟨hsu, huv.le.trans hvt⟩ k
  have hk : |(Pp u - latPt (σ l m') z) k| ≤ ‖Pp u - latPt (σ l m') z‖ :=
    HigherDimLFPP.DGZ.abs_apply_le_norm _ k
  rw [PiLp.sub_apply] at hk
  have e : latPt (σ l m') z k - c₀ k = (Pp u k - c₀ k) - (Pp u k - latPt (σ l m') z k) := by
    ring
  rw [e]
  calc _ ≤ |Pp u k - c₀ k| + |Pp u k - latPt (σ l m') z k| := abs_sub _ _
    _ ≤ ρ₀ + rscale m' / 4 := add_le_add hreg' (hk.trans hdist)

/-! ### The menu datum -/

theorem s10b2_rscale_anti {m k : ℕ} : rscale (m + k) ≤ rscale m := by
  unfold rscale
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

theorem s10b2_cbox_mono {c : Space d} {r r' : ℝ} (h : r ≤ r') : cbox c r ⊆ cbox c r' :=
  fun _ hx k => (hx k).trans h

/-- **The menu datum carrying two arms** (mesh depth `m + k₀`, barrier depth `m`). -/
theorem s10b2_build_T (hd : 0 < d) {Ω : Type} {Hc : ℕ → Ω → C(Space d, ℝ)}
    {σ : S10b2Slab d → ℕ → ℝ} {N : S10b2Slab d → ℕ → ℕ} {alpha eps epsT δ O : ℝ} {m n : ℕ}
    {ω : Ω} (halpha : 0 ≤ alpha) (hmn : m + s10b2K0 d ≤ n) (hO0 : 0 ≤ O)
    (hbud : eps * ((m + s10b2K0 d : ℕ) : ℝ) + O ≤ epsT * m)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hr12 : 12 * rscale (m + s10b2K0 d) < 1 / 2)
    {γ : ℝ → Space d} (k0 k1 : Fin d) (s0 s1 : Bool) {z0 z1 : Zd d}
    (hz0 : z0 ∈ boxF (0 : Zd d) (N (false, k0, s0) (m + s10b2K0 d)))
    (hz1 : z1 ∈ boxF (0 : Zd d) (N (true, k1, s1) (m + s10b2K0 d)))
    (hc0 : latPt (σ (false, k0, s0) (m + s10b2K0 d)) z0 ∈ cbox (0 : Space d) (δ / 2))
    (hc1 : latPt (σ (true, k1, s1) (m + s10b2K0 d)) z1 ∈ cbox (HigherDimLFPP.e₁ d) (δ / 2))
    (hosc0 : ∀ j ≤ s10b2K0 d, ∀ x ∈ Metric.ball (latPt (σ (false, k0, s0) (m + s10b2K0 d)) z0)
        (2 * rscale m),
      |Hc (m + j) ω x - Hc m ω (latPt (σ (false, k0, s0) (m + s10b2K0 d)) z0)| ≤ O)
    (hosc1 : ∀ j ≤ s10b2K0 d, ∀ x ∈ Metric.ball (latPt (σ (true, k1, s1) (m + s10b2K0 d)) z1)
        (2 * rscale m),
      |Hc (m + j) ω x - Hc m ω (latPt (σ (true, k1, s1) (m + s10b2K0 d)) z1)| ≤ O)
    {u0 u0' u1 u1' : ℝ} {j0 j1 : Fin d} {g0 g1 : ℤ}
    (h0 : S06ArmData (fun k x ω => Hc k ω x) alpha eps (m + s10b2K0 d) n ω γ
      (latPt (σ (false, k0, s0) (m + s10b2K0 d)) z0) u0 u0' j0 g0)
    (h1 : S06ArmData (fun k x ω => Hc k ω x) alpha eps (m + s10b2K0 d) n ω γ
      (latPt (σ (true, k1, s1) (m + s10b2K0 d)) z1) u1 u1' j1 g1) :
    ∃ T ∈ s10b2Menu δ σ N m, ∀ i : Fin 2, ∃ u u' : ℝ, 0 ≤ u ∧ u < u' ∧ u' ≤ 1 ∧
      MapsTo γ (Icc u u') (T.target i) ∧
      Icc (T.left i) (T.right i) ⊆ T.coord i '' (γ '' Icc u u') ∧
      ∀ σ' : ℝ → Space d, Measurable σ' →
        (∀ t ∈ Icc (T.left i) (T.right i), σ' t ∈ γ '' Icc u u' ∧ T.coord i (σ' t) = t) →
        (T.right i - T.left i)⁻¹ * ∫ t in Icc (T.left i) (T.right i),
          s06_barrier (fun k => Hc k ω) m n (T.center i) alpha (σ' t) ≤ epsT * m := by
  classical
  set m' := m + s10b2K0 d with hm'
  set c0 := latPt (σ (false, k0, s0) m') z0 with hc0def
  set c1 := latPt (σ (true, k1, s1) m') z1 with hc1def
  set st := s06GridStep d m' with hstdef
  have hst : 0 < st := s06_gridStep_pos hd
  have hstr : st ≤ rscale m' := s06_gridStep_le hd
  have hr := rscale_pos m'
  have hrm : rscale m' ≤ rscale m := s10b2_rscale_anti
  have hw00 := h0.2.2.2.2.1
  have hw01 := h0.2.2.2.2.2.1
  have hw10 := h1.2.2.2.2.1
  have hw11 := h1.2.2.2.2.2.1
  let e : S10b2Data d := ((k0, s0), (k1, s1), z0, z1, (j0, j1),
    (g0 - ⌊c0 j0 / st⌋, g1 - ⌊c1 j1 / st⌋))
  have he : e ∈ s10b2DataSet N m := by
    unfold s10b2DataSet
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_product.mpr
          ⟨s06_offset_mem hd hw00 hw01, s06_offset_mem hd hw10 hw11⟩⟩⟩⟩⟩⟩
    · exact s06_boxF_mono (Finset.le_sup (f := fun l => N l m') (Finset.mem_univ _)) hz0
    · exact s06_boxF_mono (Finset.le_sup (f := fun l => N l m') (Finset.mem_univ _)) hz1
  have hgeom : s10b2GeomOf δ σ m e = s10b2MkGeom d δ (rscale m') ![c0, c1] ![j0, j1]
      ![(g0 : ℝ) * st, (g1 : ℝ) * st] ![((g0 : ℝ) + 1) * st, ((g1 : ℝ) + 1) * st] := by
    simp only [s10b2GeomOf, s06GridIndex, s10b2Center0, s10b2Center1, e, ← hc0def, ← hc1def,
      ← hstdef, ← hm', add_sub_cancel]
  have hcond : 0 < d ∧ 0 < rscale m' ∧ 12 * rscale m' < 1 / 2 ∧ 0 < δ ∧ δ < 1 / 2 ∧
      (![c0, c1] : Fin 2 → Space d) 0 ∈ cbox (0 : Space d) (δ / 2) ∧
      (![c0, c1] : Fin 2 → Space d) 1 ∈ cbox (HigherDimLFPP.e₁ d) (δ / 2) ∧
      (∀ i, (![(g0 : ℝ) * st, (g1 : ℝ) * st] : Fin 2 → ℝ) i <
        (![((g0 : ℝ) + 1) * st, ((g1 : ℝ) + 1) * st] : Fin 2 → ℝ) i) ∧
      (∀ i, |(![(g0 : ℝ) * st, (g1 : ℝ) * st] : Fin 2 → ℝ) i -
        (![c0, c1] : Fin 2 → Space d) i ((![j0, j1] : Fin 2 → Fin d) i)| ≤ 3 * rscale m') ∧
      (∀ i, |(![((g0 : ℝ) + 1) * st, ((g1 : ℝ) + 1) * st] : Fin 2 → ℝ) i -
        (![c0, c1] : Fin 2 → Space d) i ((![j0, j1] : Fin 2 → Fin d) i)| ≤ 3 * rscale m') := by
    refine ⟨hd, hr, hr12, hδ0, hδ1, by simpa using hc0, by simpa using hc1, fun i => ?_,
      fun i => ?_, fun i => ?_⟩
    · fin_cases i <;> simp <;> linarith
    · fin_cases i <;> simp <;> rw [abs_le] <;> constructor <;> linarith
    · fin_cases i <;> simp <;> rw [abs_le] <;> constructor <;> nlinarith
  obtain ⟨T, hT⟩ := s10b2MkGeom_isSome hcond
  have hTmem : T ∈ s10b2Menu δ σ N m := by
    unfold s10b2Menu
    exact Finset.mem_biUnion.mpr ⟨e, he, by rw [Option.mem_toFinset, hgeom, hT]; rfl⟩
  obtain ⟨-, hcen, hhalf, hcoord, hleft, hright, -⟩ := s10b2MkGeom_spec hT
  refine ⟨T, hTmem, fun i => ?_⟩
  have key : ∀ (c : Space d) (u u' : ℝ) (j' : Fin d) (g : ℤ),
      S06ArmData (fun k x ω => Hc k ω x) alpha eps m' n ω γ c u u' j' g →
      (∀ j ≤ s10b2K0 d, ∀ x ∈ Metric.ball c (2 * rscale m), |Hc (m + j) ω x - Hc m ω c| ≤ O) →
      T.center i = c → T.coordinate i = j' →
      T.left i = (g : ℝ) * st → T.right i = ((g : ℝ) + 1) * st →
      ∃ u u' : ℝ, 0 ≤ u ∧ u < u' ∧ u' ≤ 1 ∧
        MapsTo γ (Icc u u') (T.target i) ∧
        Icc (T.left i) (T.right i) ⊆ T.coord i '' (γ '' Icc u u') ∧
        ∀ σ' : ℝ → Space d, Measurable σ' →
          (∀ t ∈ Icc (T.left i) (T.right i), σ' t ∈ γ '' Icc u u' ∧ T.coord i (σ' t) = t) →
          (T.right i - T.left i)⁻¹ * ∫ t in Icc (T.left i) (T.right i),
            s06_barrier (fun k => Hc k ω) m n (T.center i) alpha (σ' t) ≤ epsT * m := by
    intro c u u' j' g hdat hosc hc hj hl hrr
    obtain ⟨hu0, huu, hu1, hball, -, -, hcov, hbar⟩ := hdat
    refine ⟨u, u', hu0, huu, hu1, fun t ht k => ?_, ?_, ?_⟩
    · have hb := hball ht
      rw [Metric.mem_ball, dist_eq_norm] at hb
      have := HigherDimLFPP.DGZ.abs_apply_le_norm (γ t - c) k
      rw [PiLp.sub_apply] at this
      change |γ t k - T.center i k| ≤ T.halfSide i
      rw [hc, hhalf i]
      linarith
    · intro y hy
      rw [hl, hrr] at hy
      obtain ⟨τ, hτ, hτy⟩ := hcov y hy
      refine ⟨γ τ, ⟨τ, hτ, rfl⟩, ?_⟩
      change γ τ (T.coordinate i) = y
      rw [hj]; exact hτy
    · intro σ' hσ' hsec
      have hsec' : ∀ τ ∈ Icc ((g : ℝ) * st) (((g : ℝ) + 1) * st),
          σ' τ ∈ γ '' Icc u u' ∧ σ' τ j' = τ := fun τ hτ => by
        have := hsec τ (by rw [hl, hrr]; exact hτ)
        refine ⟨this.1, ?_⟩
        have h2 := this.2
        change σ' τ (T.coordinate i) = τ at h2
        rwa [hj] at h2
      have hm'b := hbar σ' hσ'.aemeasurable hsec'
      have hin : ∀ t ∈ Icc ((g : ℝ) * st) (((g : ℝ) + 1) * st),
          σ' t ∈ Metric.ball c (2 * rscale m) := by
        intro t ht
        obtain ⟨τ, hτ, hτeq⟩ := (hsec' t ht).1
        have := hball hτ
        rw [← hτeq]
        exact Metric.ball_subset_ball (by linarith) this
      have hsh := s10b2_avg_shift halpha hmn (Hf := fun k x => Hc k ω x)
        (fun j => (Hc j ω).continuous) (c := c) (by have := rscale_pos m; positivity) hO0 hosc
        (lo := (g : ℝ) * st) (hi := ((g : ℝ) + 1) * st) (by nlinarith) hσ' hin
      have hfin : (((g : ℝ) + 1) * st - (g : ℝ) * st)⁻¹ *
          ∫ t in Icc ((g : ℝ) * st) (((g : ℝ) + 1) * st),
            barrier alpha m n (fun k x => Hc k ω x) c (σ' t) ≤ epsT * m := by
        have : (∫ τ in Icc ((g : ℝ) * st) (((g : ℝ) + 1) * st),
            barrier alpha m' n (fun k x => Hc k ω x) c (σ' τ)) /
              (((g : ℝ) + 1) * st - (g : ℝ) * st) ≤ eps * m' := hm'b
        linarith
      rw [hl, hrr, hc]
      simpa only [s06_barrier_eq_S05] using hfin
  fin_cases i
  · exact key c0 u0 u0' j0 g0 h0 hosc0 (by rw [hcen]; rfl) (by rw [hcoord]; rfl)
      (by rw [hleft]; rfl) (by rw [hright]; rfl)
  · exact key c1 u1 u1' j1 g1 h1 hosc1 (by rw [hcen]; rfl) (by rw [hcoord]; rfl)
      (by rw [hleft]; rfl) (by rw [hright]; rfl)

/-! ### The first-exit case analysis -/

set_option maxHeartbeats 1000000 in
/-- **SV-10.4's cheap arms, deterministic part.** On the good events of Lemma 5.4 for the `4d`
slabs (mesh depth `m + k₀`) and of the oscillation bound `O` (depth `m`, `k₀ + 1` increments,
radius `2·2^{-m}` about every mesh center), every path from `obox(0,δ/8)` to `obox(e₁,δ/8)` in
the reference cube of cost `≤ L C_n` has two arms carried by a datum of `s10b2Menu δ σ N m`, with
averaged depth-`m` barrier `≤ ε_T m`. -/
theorem s10b2_cheap_det (hd : 0 < d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X Hc : ℕ → Ω → C(Space d, ℝ)} {xi Qa p₀ : ℝ} {R : ℕ}
    {alpha L eps epsT δ O : ℝ} {σ : S10b2Slab d → ℕ → ℝ} {N : S10b2Slab d → ℕ → ℕ}
    {zeta : S10b2Slab d → ℝ} {eta : ℝ} {m n : ℕ} {ω : Ω}
    (halpha : 0 ≤ alpha) (hmn : m + s10b2K0 d ≤ n) (hO0 : 0 ≤ O)
    (hbud : eps * ((m + s10b2K0 d : ℕ) : ℝ) + O ≤ epsT * m)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hrδ : rscale (m + s10b2K0 d) ≤ δ / 2)
    (hr12 : 12 * rscale (m + s10b2K0 d) < 1 / 2)
    (hgood : ∀ l : S10b2Slab d, S05Lemma54Good P X (fun k x ω => Hc k ω x) xi Qa p₀ R 2 l.2.1
      (s10b2SlabA δ l) (s10b2SlabB δ l) alpha L eps (σ l) (N l) (zeta l) eta (m + s10b2K0 d) n ω)
    (hosc : ∀ l : S10b2Slab d, ∀ z ∈ boxF (0 : Zd d) (N l (m + s10b2K0 d)), ∀ j ≤ s10b2K0 d,
      ∀ x ∈ Metric.ball (latPt (σ l (m + s10b2K0 d)) z) (2 * rscale m),
        |Hc (m + j) ω x - Hc m ω (latPt (σ l (m + s10b2K0 d)) z)| ≤ O)
    (γ : ℝ → Space d) (x y : Space d) (hCr : s10b2Crosses δ γ)
    (hγpc : HigherDimLQGMetric.IsPiecewiseC1Path γ x y)
    (hγU : MapsTo γ (Icc 0 1) (HigherDimLFPP.cube d))
    (hcost : weightedLength xi (X n ω) γ ≤
      ENNReal.ofReal (L * crossingEnvelope (lowCrossingQuantile P X xi p₀ R)
        (1 - xi * Qa - eta) n)) :
    ∃ T ∈ s10b2Menu δ σ N m, ∀ i : Fin 2, ∃ u u' : ℝ, 0 ≤ u ∧ u < u' ∧ u' ≤ 1 ∧
      MapsTo γ (Icc u u') (T.target i) ∧
      Icc (T.left i) (T.right i) ⊆ T.coord i '' (γ '' Icc u u') ∧
      ∀ σ' : ℝ → Space d, Measurable σ' →
        (∀ t ∈ Icc (T.left i) (T.right i), σ' t ∈ γ '' Icc u u' ∧ T.coord i (σ' t) = t) →
        (T.right i - T.left i)⁻¹ * ∫ t in Icc (T.left i) (T.right i),
          s06_barrier (fun k => Hc k ω) m n (T.center i) alpha (σ' t) ≤ epsT * m := by
  set m' := m + s10b2K0 d with hm'
  have hγmap : MapsTo γ (Icc 0 1) (cbox (0 : Space d) 2) := fun τ hτ => by
    have h := hγU hτ
    rw [HigherDimLFPP.DGZ.cube_eq_obox] at h
    exact HigherDimLFPP.DGZ.obox_subset_cbox _ _ h
  have hγc : ContinuousOn γ (Icc 0 1) := hγpc.continuousOn
  have he0 := s10b2_e₁_zero hd
  obtain ⟨hC0, hC1⟩ := hCr
  have hδ8 : 0 < δ / 8 := by positivity
  have hcb : ∀ c : Space d, 3 * δ / 8 + rscale m' / 4 ≤ δ / 2 := fun _ => by linarith
  -- the arm near `0`
  have side0 : ∃ (k0 : Fin d) (s0 : Bool) (z0 : Zd d),
      z0 ∈ boxF (0 : Zd d) (N (false, k0, s0) m') ∧
      latPt (σ (false, k0, s0) m') z0 ∈ cbox (0 : Space d) (δ / 2) ∧
      ∃ (u v : ℝ) (j' : Fin d) (g : ℤ), S06ArmData (fun k x ω => Hc k ω x) alpha eps m' n ω γ
        (latPt (σ (false, k0, s0) m') z0) u v j' g := by
    have hA0 : γ 0 ∈ obox (0 : Space d) (3 * δ / 8) := fun k => by
      have := hC0 k; linarith
    have hA1 : γ 1 ∉ obox (0 : Space d) (3 * δ / 8) := by
      intro h
      have h1 := h ⟨0, hd⟩
      have h2 := hC1 ⟨0, hd⟩
      rw [he0] at h2
      simp only [PiLp.zero_apply, sub_zero] at h1
      rw [abs_lt] at h1 h2
      linarith
    obtain ⟨t₀, ht₀, hbox, k, hk⟩ := s10b2_first_exit hγc hA0 hA1
    simp only [PiLp.zero_apply, sub_zero] at hk
    have hk0 := hC0 k
    simp only [PiLp.zero_apply, sub_zero] at hk0
    rw [abs_lt] at hk0
    rcases (abs_eq (by positivity : (0 : ℝ) ≤ 3 * δ / 8)).mp hk with hpos | hneg
    · obtain ⟨z, hz, hcz, u, v, j', g, hdat⟩ := s10b2_one_arm (σ := σ) (N := N) (zeta := zeta)
        (false, k, true) (hgood (false, k, true)) hγpc hγmap hcost false le_rfl ht₀.1 ht₀.2
        (by simp [s10b2SlabA]; linarith) (by simp [s10b2SlabB, s10b2SlabA]; linarith)
        (c₀ := 0) (ρ₀ := 3 * δ / 8) (fun τ hτ => by simpa using hbox τ hτ)
      exact ⟨k, true, z, hz, s10b2_cbox_mono (hcb 0) hcz, u, v, j', g, hdat⟩
    · obtain ⟨z, hz, hcz, u, v, j', g, hdat⟩ := s10b2_one_arm (σ := σ) (N := N) (zeta := zeta)
        (false, k, false) (hgood (false, k, false)) hγpc hγmap hcost true
        (s := 1 - t₀) (t := 1) (by linarith [ht₀.2]) (by linarith [ht₀.1]) le_rfl
        (by simp only [s10b2SlabA, if_true, ite_false, Bool.false_eq_true]
            rw [show (0 : ℝ) + 1 - (1 - t₀) = t₀ by ring]; linarith)
        (by simp only [s10b2SlabB, s10b2SlabA, if_true, ite_false, Bool.false_eq_true]
            rw [show (0 : ℝ) + 1 - 1 = 0 by ring]; linarith)
        (c₀ := 0) (ρ₀ := 3 * δ / 8) (fun τ hτ => by
          simp only [if_true]
          exact hbox _ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
      exact ⟨k, false, z, hz, s10b2_cbox_mono (hcb 0) hcz, u, v, j', g, hdat⟩
  -- the arm near `e₁`, from the reversed path
  have side1 : ∃ (k1 : Fin d) (s1 : Bool) (z1 : Zd d),
      z1 ∈ boxF (0 : Zd d) (N (true, k1, s1) m') ∧
      latPt (σ (true, k1, s1) m') z1 ∈ cbox (HigherDimLFPP.e₁ d) (δ / 2) ∧
      ∃ (u v : ℝ) (j' : Fin d) (g : ℤ), S06ArmData (fun k x ω => Hc k ω x) alpha eps m' n ω γ
        (latPt (σ (true, k1, s1) m') z1) u v j' g := by
    set γ' : ℝ → Space d := fun τ => γ (0 + 1 - τ) with hγ'
    have hγ'c : ContinuousOn γ' (Icc 0 1) :=
      hγc.comp (by fun_prop) fun τ hτ => ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hB0 : γ' 0 ∈ obox (HigherDimLFPP.e₁ d) (3 * δ / 8) := fun k => by
      have := hC1 k
      simp only [hγ', show (0 : ℝ) + 1 - 0 = 1 by ring]
      linarith
    have hB1 : γ' 1 ∉ obox (HigherDimLFPP.e₁ d) (3 * δ / 8) := by
      intro h
      have h1 := h ⟨0, hd⟩
      have h2 := hC0 ⟨0, hd⟩
      simp only [hγ', show (0 : ℝ) + 1 - 1 = 0 by ring] at h1
      rw [he0] at h1
      simp only [PiLp.zero_apply, sub_zero] at h2
      rw [abs_lt] at h1 h2
      linarith
    obtain ⟨t₁, ht₁, hbox, k, hk⟩ := s10b2_first_exit hγ'c hB0 hB1
    have hk1 := hC1 k
    rw [abs_lt] at hk1
    rcases (abs_eq (by positivity : (0 : ℝ) ≤ 3 * δ / 8)).mp hk with hpos | hneg
    · obtain ⟨z, hz, hcz, u, v, j', g, hdat⟩ := s10b2_one_arm (σ := σ) (N := N) (zeta := zeta)
        (true, k, true) (hgood (true, k, true)) hγpc hγmap hcost true le_rfl ht₁.1 ht₁.2
        (by simp only [s10b2SlabA, if_true]
            rw [show (0 : ℝ) + 1 - 0 = 1 by ring]; linarith)
        (by simp only [s10b2SlabB, s10b2SlabA, if_true]
            have : γ (0 + 1 - t₁) k = γ' t₁ k := rfl
            rw [this]; linarith)
        (c₀ := HigherDimLFPP.e₁ d) (ρ₀ := 3 * δ / 8) (fun τ hτ => by
          simp only [if_true]; exact hbox τ hτ)
      exact ⟨k, true, z, hz, s10b2_cbox_mono (hcb 0) hcz, u, v, j', g, hdat⟩
    · obtain ⟨z, hz, hcz, u, v, j', g, hdat⟩ := s10b2_one_arm (σ := σ) (N := N) (zeta := zeta)
        (true, k, false) (hgood (true, k, false)) hγpc hγmap hcost false
        (s := 1 - t₁) (t := 1) (by linarith [ht₁.2]) (by linarith [ht₁.1]) le_rfl
        (by simp only [s10b2SlabA, if_true, ite_false, Bool.false_eq_true]
            have : γ (1 - t₁) k = γ' t₁ k := by simp [hγ']
            rw [this]; linarith)
        (by simp only [s10b2SlabB, s10b2SlabA, if_true, ite_false, Bool.false_eq_true]
            linarith)
        (c₀ := HigherDimLFPP.e₁ d) (ρ₀ := 3 * δ / 8) (fun τ hτ => by
          simp only [ite_false, Bool.false_eq_true]
          have h := hbox (1 - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
          simp only [hγ', show (0 : ℝ) + 1 - (1 - τ) = τ by ring] at h
          exact h)
      exact ⟨k, false, z, hz, s10b2_cbox_mono (hcb 0) hcz, u, v, j', g, hdat⟩
  obtain ⟨k0, s0, z0, hz0, hc0, u0, v0, j0, g0, hdat0⟩ := side0
  obtain ⟨k1, s1, z1, hz1, hc1, u1, v1, j1, g1, hdat1⟩ := side1
  exact s10b2_build_T hd halpha hmn hO0 hbud hδ0 hδ1 hr12 k0 k1 s0 s1 hz0 hz1 hc0 hc1
    (hosc _ z0 hz0) (hosc _ z1 hz1) hdat0 hdat1

end PositiveQMetric

#print axioms PositiveQMetric.s10b2_avg_shift
#print axioms PositiveQMetric.s10b2_one_arm
#print axioms PositiveQMetric.s10b2_build_T
#print axioms PositiveQMetric.s10b2_cheap_det
