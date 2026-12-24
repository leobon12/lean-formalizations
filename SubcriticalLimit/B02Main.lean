import SubcriticalLimit.B02Det
import SubcriticalLimit.A16Main
import SubcriticalLimit.Proofs.CriticalTopology

/-!
# The middle of an edge (compare Lemma 9.1)

Near `c` the middle part of every unit edge has a cost which is bounded for all rational parameters at the same time.

`N` and `A₁` do not depend on `r`. The event `Ev k n N` (`r = 1/(k+1)`, `a = c/(2(n+1))`): for all `ζ ∈ ℚ ∩ [c-a,c)`, all unit edges and all `j < N`, the infimum of the internal cost for `X` between the two boxes of radius `r` is at most `N`.
It is measurable, it increases in `n`; almost surely, for all large `N` and all `k` it occurs for some `n` (`ae_ev`: `middle` for `h`, and the Weyl law from `h` to `X`, whose factor is absorbed by `N`).
So first `N` (with `A₁ = N(N+1)`) and then, for given `r`, `n` are chosen by continuity of the probability.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge SubcriticalLimit.Skel
open AllChargeCovariance (IsStrongMetric)
open HigherDimLFPP.DGZ (latPt cbox obox)
open HigherDimLFPP.Perc (Zd LAdj)
open scoped ENNReal

namespace SubcriticalLimit.B02

variable {d : ℕ}

/-- the infimum of the internal costs in `cbox 0 2` between the boxes of radius `r` around `p` and `q` -/
def icost (r : ℝ) (p q : Space d) (M : LSCMetric (Space d)) : ℝ≥0∞ := ⨅ z : cbox p r × cbox q r, intDist M.toExtMetric (cbox 0 2) z.1 z.2

theorem measurable_icost (r : ℝ) (p q : Space d) : Measurable (icost r p q) := by
  have h1 : CompactSpace (cbox p r) := isCompact_iff_compactSpace.1 (Skel.isCompact_cbox p r)
  have h2 : CompactSpace (cbox q r) := isCompact_iff_compactSpace.1 (Skel.isCompact_cbox q r)
  exact (Appendix.lowerSemicontinuous_iInf_compact_parameter (f := fun s : LSCMetric (Space d) × (cbox p r × cbox q r) => intDist s.1.toExtMetric (cbox 0 2) s.2.1 s.2.2)
    ((Proofs.lsc_internal_joint (Skel.isCompact_cbox (0 : Space d) 2)).comp (g := fun s : LSCMetric (Space d) × (cbox p r × cbox q r) => (s.1, ((s.2.1 : Space d), (s.2.2 : Space d))))
      (by fun_prop))).measurable

theorem icost_le {r : ℝ} {p q x y : Space d} (hx : x ∈ cbox p r) (hy : y ∈ cbox q r) (M : LSCMetric (Space d)) :
    icost r p q M ≤ intDist M.toExtMetric (cbox 0 2) x y := iInf_le (fun z : cbox p r × cbox q r => intDist M.toExtMetric (cbox 0 2) z.1 z.2) (⟨x, hx⟩, ⟨y, hy⟩)

theorem exists_of_icost_lt {r : ℝ} {p q : Space d} {M : LSCMetric (Space d)} {b : ℝ≥0∞} (h : icost r p q M < b) :
    ∃ x y : Space d, x ∈ cbox p r ∧ y ∈ cbox q r ∧ intDist M.toExtMetric (cbox 0 2) x y < b := by
  obtain ⟨⟨x, y⟩, hz⟩ := iInf_lt_iff.1 h
  exact ⟨x, y, x.2, y.2, hz⟩

/-- continuity of the probability from below, for complements -/
theorem exists_small {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) (hm : Monotone E) {p : ℝ≥0∞}
    (h : P (⋃ n, E n)ᶜ < p) : ∃ n, P (E n)ᶜ < p := by
  have h1 := tendsto_measure_iInter_atTop (μ := P) (fun n => (hE n).compl.nullMeasurableSet) (fun i j hij => compl_subset_compl.2 (hm hij)) ⟨0, measure_ne_top _ _⟩
  rw [← compl_iUnion] at h1
  exact (h1.eventually (gt_mem_nhds h)).exists

/-! ### The parameters near `c` -/

/-- the numbers `a_n = c/(2(n+1))` -/
def aseq (d n : ℕ) : ℝ := zetaC d / 2 / (n + 1)

theorem aseq_pos (hc : 0 < zetaC d) (n : ℕ) : 0 < aseq d n := by unfold aseq; positivity

theorem aseq_anti (hc : 0 < zetaC d) {n n' : ℕ} (h : n ≤ n') : aseq d n' ≤ aseq d n := by
  have : (n : ℝ) ≤ n' := Nat.cast_le.2 h
  unfold aseq; gcongr

theorem aseq_le (hc : 0 < zetaC d) (n : ℕ) : aseq d n ≤ zetaC d / 2 := (aseq_anti hc n.zero_le).trans_eq (by simp [aseq])

theorem ratIn_mono {a a' : ℝ} (h : a ≤ a') : ratIn d a ⊆ ratIn d a' := fun _ hζ => ⟨hζ.1, by linarith [hζ.2.1], hζ.2.2⟩

theorem ratIn_countable (a : ℝ) : (ratIn d a).Countable := (countable_range _).mono inter_subset_left

/-- a property of all rational `ζ < c` near `c` holds on some `ℚ ∩ [c - a_n, c)` -/
theorem exists_ratIn (hc : 0 < zetaC d) {p : ℝ → Prop} (h : ∀ᶠ ζ in ratF d, p ζ) : ∃ n : ℕ, ∀ ζ ∈ ratIn d (aseq d n), p ζ := by
  obtain ⟨δ, hδ, h1⟩ := Metric.mem_nhdsWithin_iff.1 h
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < δ / (zetaC d / 2) by positivity)
  refine ⟨n, fun ζ hζ => h1 ⟨?_, hζ.1, hζ.2.2⟩⟩
  have h2 : aseq d n < δ := by
    rw [lt_div_iff₀ (by positivity)] at hn
    calc aseq d n = 1 / ((n : ℝ) + 1) * (zetaC d / 2) := by unfold aseq; ring
      _ < δ := hn
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hζ.2.1, hζ.2.2]

variable [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : ℝ → Distribution d → LSCMetric (Space d)}

omit [NeZero d] in
/-- the family of all rational parameters in `[c/2, c)` -/
theorem isFam_ratIn (hc : 0 < zetaC d) (hD : EpiFam D) {a : ℝ} (ha : a ≤ zetaC d / 2) : IsFam (ratIn d a) D := by
  have h : ratIn d a ⊆ Ioc 0 (zetaC d) := fun ζ hζ => ⟨by linarith [hζ.2.1], hζ.2.2.le⟩
  exact ⟨ratIn_countable a, h, fun ζ hζ => hD.strong ζ (h hζ)⟩

/-! ### The events -/

/-- all middle pieces of the unit edges cost at most `N`, for `r = 1/(k+1)` and `ζ ∈ ℚ ∩ [c - a_n, c)` -/
def Ev (S : Setup K P) (D : ℝ → Distribution d → LSCMetric (Space d)) (k n N : ℕ) : Set Ω :=
  {ω | ∀ ζ ∈ ratIn d (aseq d n), ∀ u : Zd d, LAdj 0 u → ∀ j < N, icost (1 / ((k : ℝ) + 1)) (((j : ℝ) / N) • latPt 1 u) ((((j + 1 : ℕ) : ℝ) / N) • latPt 1 u) (D ζ (S.Hfine ω)) ≤ N}

theorem measurableSet_Ev (hc : 0 < zetaC d) (S : Setup K P) (hD : EpiFam D) (k n N : ℕ) : MeasurableSet (Ev S D k n N) := by
  have hX : Measurable S.Hfine := by
    have h := measurable_Xf S 0
    rwa [show Xf S 0 = S.Hfine from funext (Xf_zero S)] at h
  simp only [Ev, ofPred_forall]
  exact MeasurableSet.biInter (ratIn_countable _) fun ζ hζ => MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le ((measurable_icost _ _ _).comp (((isFam_ratIn hc hD (aseq_le hc n)).measurable hζ).comp hX)) measurable_const

theorem Ev_mono (hc : 0 < zetaC d) (S : Setup K P) (k N : ℕ) : Monotone fun n => Ev S D k n N := fun _ _ h _ hω ζ hζ => hω ζ (ratIn_mono (aseq_anti hc h) hζ)

/-- **Almost surely**, for all large `N` and every `r = 1/(k+1)` the event occurs near `c`. -/
theorem ae_ev (hd : 3 ≤ d) (S : Setup K P) (hD : EpiFam D) : ∀ᵐ ω ∂P, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ k : ℕ, ∃ n : ℕ, ω ∈ Ev S D k n N := by
  have := S.isProbabilityMeasure
  have hc : 0 < zetaC d := ST.zetaC_pos (by omega)
  have hn := S.isNormalizedLGF_h hd
  have hhalf : ∀ᶠ ζ in ratF d, ζ ∈ ratIn d (zetaC d / 2) := by
    have h1 : ∀ᶠ ζ in ratF d, zetaC d / 2 < ζ := nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith))
    filter_upwards [h1, self_mem_nhdsWithin] with ζ h2 h3 using ⟨h3.1, by linarith, h3.2⟩
  filter_upwards [ae_field_of_law hd hD.conv P S.h hn, Proofs.critical_topology hd (hD.strong _ ⟨hc, le_rfl⟩) P S.h hn, A16.ae_weyl hd S (isFam_ratIn hc hD le_rfl)] with ω h1 h2 hW
  obtain ⟨F, hF⟩ := Cn2.N3 h2
  obtain ⟨N₀, hN₀⟩ := middle h1 (hhalf.mono fun ζ hζ => (hW ζ hζ).2.1) hF
  obtain ⟨B, hB0, hB⟩ := A16.exists_bound (-S.G ω) 2
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (Real.exp (zetaC d * B))
  refine ⟨max N₀ N₁, fun N hN k => exists_ratIn hc ?_⟩
  filter_upwards [hN₀ N (le_of_max_le_left hN) (1 / ((k : ℝ) + 1)) (by positivity), hhalf] with ζ h3 hζ u hu j hj
  obtain ⟨x, y, hx, hy, hxy⟩ := h3 u hu j hj
  obtain ⟨-, h4, -, h5⟩ := hW ζ hζ
  have hζ0 : 0 ≤ ζ := by linarith [hζ.2.1]
  refine (icost_le hx hy _).trans ?_
  rw [h5]
  refine (Proofs.intDist_weylMet_le h4 (by fun_prop) (fun x => Real.exp_pos _) (Real.exp_pos (zetaC d * B))
    (fun x hx => Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left (hB x hx) hζ0).trans (mul_le_mul_of_nonneg_right hζ.2.2.le hB0))) _ _).trans ?_
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (hN₁.trans (Nat.cast_le.2 (le_of_max_le_right hN)))) hxy.le).trans ?_
  rw [mul_one, ENNReal.ofReal_natCast]

/-- **`StB02`, middle of an edge.** -/
theorem main (hd : 3 ≤ d) : StB02 d := by
  intro K Ω _ P S D hD ε hε
  have := S.isProbabilityMeasure
  have hc : 0 < zetaC d := ST.zetaC_pos (by omega)
  -- the choice of `N`
  let H : ℕ → Set Ω := fun m => ⋂ N ∈ Ici m, ⋂ k : ℕ, ⋃ n : ℕ, Ev S D k n (N + 1)
  have hHm : ∀ m, MeasurableSet (H m) := fun m => MeasurableSet.biInter (to_countable _) fun N _ => MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n => measurableSet_Ev hc S hD k n _
  have hHmono : Monotone H := fun m m' h => biInter_subset_biInter_left (Ici_subset_Ici.2 h)
  have hH0 : P (⋃ m, H m)ᶜ < ENNReal.ofReal ε := by
    have h1 : ∀ᵐ ω ∂P, ω ∈ ⋃ m, H m := by
      filter_upwards [ae_ev hd S hD] with ω ⟨N₀, hN₀⟩
      exact mem_iUnion.2 ⟨N₀, mem_iInter₂.2 fun N hN => mem_iInter.2 fun k => mem_iUnion.2 (hN₀ (N + 1) (le_trans hN N.le_succ) k)⟩
    rw [show P (⋃ m, H m)ᶜ = 0 from ae_iff.1 h1]
    exact ENNReal.ofReal_pos.2 hε
  obtain ⟨m, hm⟩ := exists_small hHm hHmono hH0
  have hN : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.2 m.succ_pos
  refine ⟨((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1), m + 1, by positivity, m.succ_pos, fun r hr => ?_⟩
  -- the choice of `a`, for given `r`
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
  have h2 : P (⋃ n, Ev S D k n (m + 1))ᶜ < ENNReal.ofReal ε :=
    (measure_mono (compl_subset_compl.2 fun ω hω => mem_iInter.1 (mem_iInter₂.1 hω m self_mem_Ici) k)).trans_lt hm
  obtain ⟨n, hn⟩ := exists_small (fun n => measurableSet_Ev hc S hD k n _) (Ev_mono hc S k _) h2
  refine ⟨aseq d n, aseq_pos hc n, aseq_le hc n, Ev S D k n (m + 1), measurableSet_Ev hc S hD k n _, hn.le, fun ω hω ζ hζ u hu j hj => ?_⟩
  have h3 : ((m + 1 : ℕ) : ℝ≥0∞) < ENNReal.ofReal (((m + 1 : ℕ) : ℝ) + 1) := by
    rw [← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_one _)
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_of_icost_lt ((hω ζ hζ u hu j hj).trans_lt h3)
  refine ⟨x, y, fun i => (hx i).trans hk.le, fun i => (hy i).trans hk.le, hxy.le.trans_eq ?_⟩
  rw [mul_div_cancel_left₀ _ hN.ne']

end SubcriticalLimit.B02
