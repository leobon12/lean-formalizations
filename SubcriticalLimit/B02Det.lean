import SubcriticalLimit.SkelT2
import SubcriticalLimit.SkelMeas
import NonposCharge.Proofs.S16CrsBar
import NonposCharge.Proofs.S11BindContact
import NonposCharge.Proofs.S09LocB
import PositiveQMetric.S18.AssemblyMeasurable

/-!
# `StB02`, deterministic part

`M ζ → M₀` in the epigraph topology along a countably generated filter, `M₀` a finite continuous metric, the `M ζ` locally regular (length metrics whose curves are Euclidean continuous).
* `exit_bound`: there is `β > 0` such that, near the limit, `M ζ (x,y) > β` for all `x, y ∈ cbox 0 2` with `|x-y|_∞ ≥ 1/4`.
* `recovery`: if `M₀(p,q) < η`, then near the limit there are points near `p`, `q` with `M ζ`-distance `< η`.
* `intDist_lt_of_lt`: a distance `< β` from a point of `cbox 0 (3/2)` is an internal distance of `cbox 0 2`.
* `middle`: for all large `N` and all `r > 0`, near the limit, the pieces of all unit edges have internal cost `< 1` between points `r`-near to the endpoints.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology Set
open PositiveQMetric NonposCharge LQGMetric.MetricGeometry
open HigherDimLQGMetric (ContMetric)
open HigherDimLFPP.DGZ (latPt cbox obox)
open HigherDimLFPP.Perc (Zd LAdj)
open scoped ENNReal

namespace SubcriticalLimit.B02

variable {d : ℕ}

theorem cbox_mem_nhds (p : Space d) {r : ℝ} (hr : 0 < r) : cbox p r ∈ 𝓝 p :=
  mem_of_superset ((HigherDimLFPP.DGZ.isOpen_obox p r).mem_nhds fun i => by simpa using hr) (HigherDimLFPP.DGZ.obox_subset_cbox p r)

/-- A curve that is shorter than the exit cost stays in the box, so the distance is internal. -/
theorem intDist_lt_of_lt {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {β c : ℝ≥0∞} (hcβ : c ≤ β)
    (hβ : ∀ x ∈ cbox (0 : Space d) 2, ∀ y ∈ cbox (0 : Space d) 2, y ∉ obox x (1 / 4) → β < D (x, y))
    {x y : Space d} (hx : x ∈ cbox (0 : Space d) (3 / 2)) (h : D (x, y) < c) : intDist D (cbox 0 2) x y < c := by
  rw [← hD.isLength x y, internalEDist] at h
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.1 h
  set Q : ℝ → Space d := D.val ∘ γ.1.extend with hQd
  have hQ : D.IsCurve Q 0 1 := ⟨zero_le_one, γ.1.continuous_extend.continuousOn⟩
  have hγ' : D.len Q 0 1 < c := hγ
  have hQ0 : Q 0 = x := by simp [hQd]
  have hQ1 : Q 1 = y := by simp [hQd]
  have hx2 : x ∈ cbox (0 : Space d) 2 := fun i => (hx i).trans (by norm_num)
  have hmaps : MapsTo Q (Icc 0 1) (cbox 0 2) := by
    intro s hs
    by_contra hout
    obtain ⟨t, ht, -, h1, h2⟩ := Proofs.Bind.exists_exit hs.1 ((Proofs.isCurve_continuousOn hD hQ).mono (Icc_subset_Icc le_rfl hs.2)) (x := (0 : Space d)) (ϱ := 2)
      (by rwa [hQ0]) fun h => hout (HigherDimLFPP.DGZ.obox_subset_cbox _ _ h)
    have h3 : Q t ∉ obox x (1 / 4) := fun h => h2 fun i => by
      have h4 := h i
      have h5 := hx i
      have h6 := abs_sub_le (Q t i) (x i) ((0 : Space d) i)
      linarith
    have h7 : D (Q 0, Q t) ≤ D.len Q 0 t := D.le_len Q ht.1
    have h8 : D.len Q 0 t ≤ D.len Q 0 1 := curveLength_mono (D.pt ∘ Q) le_rfl (ht.2.trans hs.2)
    rw [hQ0] at h7
    exact absurd ((hβ x hx2 _ h1 h3).trans_le (h7.trans h8)) (not_lt.2 (hγ'.le.trans hcβ))
  have h9 := Proofs.intDist_le_len hQ hmaps
  rw [hQ0, hQ1] at h9
  exact h9.trans_lt hγ'

/-- **Uniform exit cost** near the limit. -/
theorem exit_bound {ι : Type*} {l : Filter ι} {M : ι → LSCMetric (Space d)} {M₀ : LSCMetric (Space d)} (hM : Tendsto M l (𝓝 M₀)) :
    ∃ β : ℝ≥0∞, 0 < β ∧ ∀ᶠ ζ in l, ∀ x ∈ cbox (0 : Space d) 2, ∀ y ∈ cbox (0 : Space d) 2, y ∉ obox x (1 / 4) → β < M ζ (x, y) := by
  have hlsc := s18_lowerSemicontinuous_eval d
  set C : Set (Space d × Space d) := (cbox (0 : Space d) 2 ×ˢ cbox (0 : Space d) 2) ∩ {q | q.2 ∉ obox q.1 (1 / 4)} with hC
  have hcl : IsClosed {q : Space d × Space d | q.2 ∉ obox q.1 (1 / 4)} := by
    have h1 : IsOpen {q : Space d × Space d | q.2 ∈ obox q.1 (1 / 4)} := by
      have e : {q : Space d × Space d | q.2 ∈ obox q.1 (1 / 4)} = ⋂ i, {q | |q.2 i - q.1 i| < 1 / 4} := by ext q; simp [obox]
      rw [e]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
    exact h1.isClosed_compl
  have hCc : IsCompact C := ((Skel.isCompact_cbox _ _).prod (Skel.isCompact_cbox _ _)).inter_right hcl
  obtain ⟨β, hβ, h⟩ : ∃ β : ℝ≥0∞, 0 < β ∧ ∀ q ∈ C, β < M₀ q := by
    rcases C.eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, by simp [h0]⟩
    obtain ⟨z, hz, hmin⟩ := (M₀.lowerSemicontinuous.lowerSemicontinuousOn C).exists_isMinOn h0 hCc
    have hz0 : 0 < M₀ z := pos_iff_ne_zero.2 fun h => by
      have h1 := (M₀.toExtMetric.eq_zero_iff z.1 z.2).1 h
      exact hz.2 fun i => by simp [← h1]
    obtain ⟨β, h1, h2⟩ := exists_between hz0
    exact ⟨β, h1, fun q hq => h2.trans_le (hmin hq)⟩
  refine ⟨β, hβ, ?_⟩
  have h1 : ∀ᶠ N in 𝓝 M₀, ∀ q ∈ C, β < N q := hCc.eventually_forall_of_forall_eventually fun q hq => hlsc (M₀, q) β (h q hq)
  exact (hM.eventually h1).mono fun ζ hζ x hx y hy hxy => hζ (x, y) ⟨⟨hx, hy⟩, hxy⟩

/-- **Recovery points** near `p`, `q`, along a filter. -/
theorem recovery {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {M : ι → LSCMetric (Space d)} {M₀ : LSCMetric (Space d)} (hM : Tendsto M l (𝓝 M₀))
    {p q : Space d} {η : ℝ≥0∞} (h : M₀ (p, q) < η) {r : ℝ} (hr : 0 < r) : ∀ᶠ ζ in l, ∃ x y : Space d, x ∈ cbox p r ∧ y ∈ cbox q r ∧ M ζ (x, y) < η := by
  by_contra hc
  obtain ⟨u, hu, hn⟩ := exists_seq_forall_of_frequently (not_eventually.1 hc)
  obtain ⟨-, hR⟩ := (LSCMetric.tendsto_iff_epigraphCriterion _ _).1 (hM.comp hu)
  obtain ⟨s, hs, hsD⟩ := hR (p, q)
  obtain ⟨n, h1, h2, h3⟩ := ((hs.fst_nhds.eventually (cbox_mem_nhds p hr)).and ((hs.snd_nhds.eventually (cbox_mem_nhds q hr)).and (hsD.eventually (gt_mem_nhds h)))).exists
  exact hn n ⟨(s n).1, (s n).2, h1, h2, h3⟩

/-! ### The points of the edges -/

theorem abs_latPt_le {u : Zd d} (hu : LAdj 0 u) (i : Fin d) : |latPt 1 u i| ≤ 1 := by
  have h2 : |(0 : Zd d) i - u i| ≤ 1 := (Finset.single_le_sum (f := fun i => |(0 : Zd d) i - u i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans hu.le
  rw [Pi.zero_apply, zero_sub, abs_neg] at h2
  have h3 : |(u i : ℝ)| ≤ 1 := by exact_mod_cast h2
  rwa [HigherDimLFPP.DGZ.latPt_apply, one_mul]

theorem finite_adj : {u : Zd d | LAdj 0 u}.Finite := by
  refine (Set.Finite.pi' fun _ : Fin d => finite_Icc (-1 : ℤ) 1).subset fun v hv i => ?_
  have h1 : |(0 : Zd d) i - v i| ≤ 1 := (Finset.single_le_sum (f := fun i => |(0 : Zd d) i - v i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans hv.le
  rw [Pi.zero_apply, zero_sub, abs_neg, abs_le] at h1
  exact h1

theorem smul_mem_cbox {u : Zd d} (hu : LAdj 0 u) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t • latPt 1 u ∈ cbox (0 : Space d) 1 := fun i => by
  have h1 : (t • latPt 1 u) i - (0 : Space d) i = t * latPt 1 u i := by simp
  rw [h1, abs_mul, abs_of_nonneg ht.1]
  exact (mul_le_mul ht.2 (abs_latPt_le hu i) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Consecutive points are near for the continuous metric, if `N` is large. -/
theorem exists_mesh {M₀ : LSCMetric (Space d)} {F : ContMetric d} (hF : ∀ x y : Space d, M₀ (x, y) = ENNReal.ofReal (F.1 (x, y))) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ u : Zd d, LAdj 0 u → ∀ j < N, M₀ (((j : ℝ) / N) • latPt 1 u, (((j + 1 : ℕ) : ℝ) / N) • latPt 1 u) < η := by
  -- `t ↦ M₀` is uniformly small near the diagonal
  have hcont : Continuous fun q : Space d × Space d => M₀ q := by
    have h1 : (fun q : Space d × Space d => M₀ q) = fun q => ENNReal.ofReal (F.1 q) := funext fun q => hF q.1 q.2
    rw [h1]; exact ENNReal.continuous_ofReal.comp F.1.continuous
  obtain ⟨δ, hδ, h⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ cbox (0 : Space d) 1, ∀ z : Space d, ‖z‖ < δ → M₀ (x, x + z) < η := by
    have h1 : ∀ᶠ z in 𝓝 (0 : Space d), ∀ x ∈ cbox (0 : Space d) 1, M₀ (x, x + z) < η := by
      refine (Skel.isCompact_cbox (0 : Space d) 1).eventually_forall_of_forall_eventually fun x _ => ?_
      have h2 : Continuous fun q : Space d × Space d => M₀ (q.2, q.2 + q.1) := hcont.comp (by fun_prop)
      refine h2.continuousAt.eventually (gt_mem_nhds ?_)
      simpa [show M₀ (x, x) = 0 from M₀.toExtMetric.self x] using hη
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨δ, hδ, fun x hx z hz => h2 (by simpa using hz) x hx⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (√(d : ℝ) * 1 / δ)
  refine ⟨N₀, fun N hN u hu j hj => ?_⟩
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have h1 : ((((j + 1 : ℕ) : ℝ) / N) • latPt 1 u : Space d) = ((j : ℝ) / N) • latPt 1 u + (1 / (N : ℝ)) • latPt 1 u := by
    rw [← add_smul, ← add_div, Nat.cast_succ]
  rw [h1]
  refine h _ (smul_mem_cbox hu ⟨by positivity, (div_le_one hN').2 (Nat.cast_le.2 hj.le)⟩) _ ?_
  have h2 : ‖latPt 1 u - (0 : Space d)‖ ≤ √(d : ℝ) * 1 := HigherDimLFPP.Osc.norm_sub_le_of_mem_box zero_le_one fun i => by simpa using abs_latPt_le hu i
  rw [sub_zero] at h2
  rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_lt_iff₀ hN']
  have h3 : √(d : ℝ) * 1 < N * δ := (div_lt_iff₀ hδ).1 (hN₀.trans_le (Nat.cast_le.2 hN))
  exact h2.trans_lt h3

/-- **The middle of the edges**, deterministic: `N₀` does not depend on `r`. -/
theorem middle {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {M : ι → LSCMetric (Space d)} {M₀ : LSCMetric (Space d)} (hM : Tendsto M l (𝓝 M₀))
    (hreg : ∀ᶠ ζ in l, IsLocallyRegular (M ζ).toExtMetric) {F : ContMetric d} (hF : ∀ x y : Space d, M₀ (x, y) = ENNReal.ofReal (F.1 (x, y))) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ r : ℝ, 0 < r → ∀ᶠ ζ in l, ∀ u : Zd d, LAdj 0 u → ∀ j < N, ∃ x y : Space d,
      x ∈ cbox (((j : ℝ) / N) • latPt 1 u) r ∧ y ∈ cbox ((((j + 1 : ℕ) : ℝ) / N) • latPt 1 u) r ∧ intDist (M ζ).toExtMetric (cbox 0 2) x y < 1 := by
  obtain ⟨β, hβ, hexit⟩ := exit_bound hM
  obtain ⟨N₀, hN₀⟩ := exists_mesh hF (lt_min hβ one_pos)
  refine ⟨N₀, fun N hN r hr => ?_⟩
  have h1 : ∀ᶠ ζ in l, ∀ u ∈ {u : Zd d | LAdj 0 u}, ∀ j ∈ Iio N, ∃ x y : Space d,
      x ∈ cbox (((j : ℝ) / N) • latPt 1 u) (min r (1 / 2)) ∧ y ∈ cbox ((((j + 1 : ℕ) : ℝ) / N) • latPt 1 u) (min r (1 / 2)) ∧ M ζ (x, y) < min β 1 :=
    (eventually_all_finite finite_adj).2 fun u hu => (eventually_all_finite (finite_Iio N)).2 fun j hj => recovery hM (hN₀ N hN u hu j hj) (lt_min hr (by norm_num))
  filter_upwards [h1, hexit, hreg] with ζ h2 h3 h4 u hu j hj
  obtain ⟨x, y, hx, hy, hxy⟩ := h2 u hu j hj
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hx' : x ∈ cbox (0 : Space d) (3 / 2) := fun i => by
    have h5 := smul_mem_cbox hu (t := (j : ℝ) / N) ⟨by positivity, (div_le_one hN').2 (Nat.cast_le.2 hj.le)⟩ i
    have h6 := (hx i).trans (min_le_right _ _)
    have h7 := abs_sub_le (x i) ((((j : ℝ) / N) • latPt 1 u : Space d) i) ((0 : Space d) i)
    linarith
  exact ⟨x, y, fun i => (hx i).trans (min_le_left _ _), fun i => (hy i).trans (min_le_left _ _),
    (intDist_lt_of_lt h4 (min_le_left _ _) h3 hx' hxy).trans_le (min_le_right _ _)⟩

end SubcriticalLimit.B02
