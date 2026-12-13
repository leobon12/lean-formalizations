import CriticalCase.MK.Crit.Good
import CriticalCase.MK.Crit.Tree
import CriticalCase.MK.Crit.OscTilt
import CriticalCase.MK.Cube.Interfaces
import CriticalCase.Chaos.Barrier
import CriticalCase.Chaos.Version
import MinkowskiContent.Killed.Reflection

/-!
# KTH-2: the critical shrinking (MK §6.2, l. 760–860)

Early start (plan rule D-6, CR16): the headline `CriticalCase.MK.Crit.shrinkAt_crit` (`planning/drafts/PLAN-MK/SigsB.lean`)
is proved here as the CONDITIONAL theorem `shrinkAt_crit_of`, whose only extra hypotheses are the plan headlines of BAR
(`hBAR`), KTH-1 (`hKTH1`) and OT (`hOT`), copied verbatim as `Prop`-valued binders. GS enters through its proved conditional
lemma `lintegral_oscTilt_killed_le_of` (fed with `hOT`); KC-A is not used. Plug-in, once KTH-1 lands:
`shrinkAt_crit hd hγ hγd hξ hD hW := shrinkAt_crit_of CriticalCase.Chaos.prob_barrier_compl_le
lintegral_treeHtInfM_rpow_le CriticalCase.MK.Gauss.lintegral_exp_sup_killed_le hd hγ hγd hξ hD hW`.

Route (Y-units, every subdivision factor `m ≥ 2`):
* **corner chaining** (`s6.2-skeletons-to-cubes`, `#corner-chaining`): every point of a level-`n` cube is reached from its
  corner by an `m`-adic chain of nested cubes (`exists_chain`); consecutive corners lie in one partition skeleton, so
  `D^{3C}(corner, x) ≤ Σ_j L_{v_j}` (`internal_cornerPt_le`) and `diam(C; D^{3C}) ≤ 2 T_∞` on the barrier, where every
  cube is good (`cubeDiam_le_treeHtInfM`);
* **monotone** (`#monotone`): `M_{n+1}(b) ≤ M_n(b)` pathwise (`antitone_maxHt`);
* **conditional height** (`#conditional-height`): KTH-1's comparison (6.7) at the vertex, the random barrier rounded up to an
  integer, and independence of `𝓕_{t_n}` and the fine noise (`lintegral_vertex_le`);
* **critical tilt sum** (`#critical-tilt-sum`): `e^{−γY} = e^{−γb} e^{−dt} e^{γX − γ²t/2}` and `m^{dn} e^{−d t_n} = 1`, then
  GS's band-field bound at `f ≡ 1` (`lintegral_maxHt_rpow_le`);
* **survival bound** (`#survival-bound`) by the reflection principle (`realWienerLaw_survSet_le`, `survival_bound`);
* **heights to zero** (`#heights-to-zero`, `ae_tendsto_maxHt`) and the unit-cube shrinking for every corner and every
  `m ≥ 2` (`s6.2-shrinking`, `s6.2-m-adic`: `ae_tendsto_iSup_cubeDiam_of`), on `⋃_b E_b` from BAR;
* **cube carrier** (`s6.2-m-adic#cube-carrier`, SIMPLER than the source's scaling bridge): deterministic, from the dyadic
  roots at integer corners via `MinkowskiContent.Scale.shrink_of_roots` (`tendsto_iSup_desc_of_roots`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.MK.Crit

open MinkowskiContent HigherDimLQGMetric
open MinkowskiContent.Endgame (cube tripleCube openCube)
open MinkowskiContent.Filtration (height alive)
open MinkowskiContent.Field (fieldX filt fineSigma wnScale fineShift)
open ConformalDimension.Chaos (bandField)

variable {d : ℕ}

namespace Shrink

/-! ## Survival bound -/

theorem setLIntegral_Ioi_comp_sub (g : ℝ → ℝ≥0∞) (y : ℝ) :
    ∫⁻ z in Ioi 0, g (z - y) = ∫⁻ u in Ioi (-y), g u := by
  calc ∫⁻ z in Ioi 0, g (z - y) = ∫⁻ z, (Ioi (-y)).indicator g (z - y) := by
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun z => ?_
        by_cases hz : 0 < z
        · have h1 : z ∈ Ioi (0 : ℝ) := hz
          have h2 : z - y ∈ Ioi (-y) := by simp only [mem_Ioi]; linarith
          rw [indicator_of_mem h1, indicator_of_mem h2]
        · have h1 : z ∉ Ioi (0 : ℝ) := hz
          have h2 : z - y ∉ Ioi (-y) := by simp only [mem_Ioi, not_lt] at hz ⊢; linarith
          rw [indicator_of_notMem h1, indicator_of_notMem h2]
    _ = ∫⁻ u, (Ioi (-y)).indicator g u := lintegral_sub_right_eq_self _ y
    _ = _ := lintegral_indicator measurableSet_Ioi _

theorem setLIntegral_Ioi_comp_add (g : ℝ → ℝ≥0∞) (y : ℝ) :
    ∫⁻ z in Ioi 0, g (z + y) = ∫⁻ u in Ioi y, g u := by
  have h := setLIntegral_Ioi_comp_sub g (-y)
  simp only [sub_neg_eq_add, neg_neg] at h
  exact h

/-- `∫_0^∞ p⁺_t(y, z) dz ≤ 2y (2πt)^{-1/2}` (`t > 0`, `y ≥ 0`): the killed mass is the heat mass of `(−y, y]`. -/
theorem setLIntegral_killedDens_le {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) :
    ∫⁻ z in Ioi 0, ENNReal.ofReal (Killed.killedDens t y z) ≤
      ENNReal.ofReal (2 * y * (√(2 * Real.pi * t))⁻¹) := by
  set φ : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (Killed.heatDens t u) with hφ
  have hA : ∫⁻ z in Ioi 0, φ (z - y) =
      (∫⁻ z in Ioi 0, ENNReal.ofReal (Killed.killedDens t y z)) + ∫⁻ z in Ioi 0, φ (z + y) := by
    refine Eq.trans ?_ (lintegral_add_left (Killed.measurable_killedDens t y).ennreal_ofReal _)
    refine setLIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
    simp only [hφ]
    rw [← ENNReal.ofReal_add (Killed.killedDens_nonneg t hy (le_of_lt hz)) (Killed.heatDens_nonneg _ _)]
    congr 1
    simp only [Killed.killedDens]
    ring
  rw [setLIntegral_Ioi_comp_sub, setLIntegral_Ioi_comp_add] at hA
  have hU : Ioi (-y) = Ioc (-y) y ∪ Ioi y := (Ioc_union_Ioi_eq_Ioi (by linarith)).symm
  rw [hU, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)] at hA
  have hB : ∫⁻ u in Ioi y, φ u ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (setLIntegral_le_lintegral _ _)
    have h := (Killed.integrable_heatDens_sub ht 0).lintegral_lt_top
    simp only [sub_zero] at h
    exact h.ne
  have hK : ∫⁻ z in Ioi 0, ENNReal.ofReal (Killed.killedDens t y z) = ∫⁻ u in Ioc (-y) y, φ u :=
    ((ENNReal.add_left_inj hB).1 hA).symm
  rw [hK]
  have hc : ∀ u, φ u ≤ ENNReal.ofReal (√(2 * Real.pi * t))⁻¹ := fun u => by
    refine ENNReal.ofReal_le_ofReal ?_
    unfold Killed.heatDens
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [Real.exp_le_one_iff]
    have : 0 ≤ u ^ 2 / (2 * t) := by positivity
    rw [neg_div]; linarith
  calc ∫⁻ u in Ioc (-y) y, φ u ≤ ∫⁻ _u in Ioc (-y) y, ENNReal.ofReal (√(2 * Real.pi * t))⁻¹ :=
        lintegral_mono fun u => hc u
    _ = ENNReal.ofReal (√(2 * Real.pi * t))⁻¹ * volume (Ioc (-y) y) := setLIntegral_const _ _
    _ = ENNReal.ofReal (2 * y * (√(2 * Real.pi * t))⁻¹) := by
        rw [Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-- **Survival bound** (reflection principle, graph node `MK:s6.2-shrinking#survival-bound` in Y-units): the Wiener
probability that `y + w` stays positive on `[0, t]` is at most `2y (2πt)^{-1/2}`. -/
theorem realWienerLaw_survSet_le {y : ℝ} (hy : 0 ≤ y) {t : ℝ≥0} (ht : 0 < t) :
    BouRabeeGwynne.realWienerLaw (Killed.survSet y 0 t) ≤
      ENNReal.ofReal (2 * y * (√(2 * Real.pi * t))⁻¹) := by
  rcases hy.eq_or_lt with h0 | hpos
  · rw [Killed.realWienerLaw_survSet_of_nonpos h0.symm.le]
    exact zero_le
  · have h := Killed.setLIntegral_survSet_eq hpos ht (f := fun _ => 1) measurable_const
    rw [setLIntegral_one] at h
    simp only [one_mul] at h
    rw [h]
    exact setLIntegral_killedDens_le (by exact_mod_cast ht) hpos.le

/-! ## Deterministic chain bounds -/

/-- The child step: a point of a level-`N` cube lies in one of its `m^d` children. -/
theorem exists_child_mem {m : ℕ} (hm : 0 < m) (a : Fin d → ℝ) (N : ℕ) (p : Fin d → ℕ) {x : Rd d}
    (hx : x ∈ cube (Scale.subCorner a 1 m N p) (1 / (m : ℝ) ^ N)) :
    ∃ e : Fin d → Fin m, x ∈ cube (Scale.subCorner a 1 m (N + 1) (fun i => m * p i + e i))
      (1 / (m : ℝ) ^ (N + 1)) := by
  have hmN : (0 : ℝ) < 1 / (m : ℝ) ^ N := by positivity
  obtain ⟨k', hk', hxk⟩ := Scale.exists_mem_subcube hmN hm 1 hx
  have hk'm : ∀ i, k' i < m := fun i => by simpa using Scale.mem_gen.1 hk' i
  refine ⟨fun i => ⟨k' i, hk'm i⟩, ?_⟩
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hc : Scale.subCorner (Scale.subCorner a 1 m N p) (1 / (m : ℝ) ^ N) m 1 k' =
      Scale.subCorner a 1 m (N + 1) (fun i => m * p i + ((⟨k' i, hk'm i⟩ : Fin m) : ℕ)) := by
    funext i
    simp only [Scale.subCorner, Nat.cast_add, Nat.cast_mul, pow_succ]
    field_simp
    ring
  have hs : 1 / (m : ℝ) ^ N / (m : ℝ) ^ 1 = 1 / (m : ℝ) ^ (N + 1) := by
    rw [pow_one, pow_succ, div_div]
  rw [hc, hs] at hxk
  exact hxk

/-- The `m`-adic digit chain of a point of the cube of `(n, k)`. -/
theorem exists_chain {m : ℕ} (hm : 0 < m) (a : Fin d → ℝ) (n : ℕ) (k : Fin d → ℕ) {x : Rd d}
    (hx : x ∈ cube (Scale.subCorner a 1 m n k) (1 / (m : ℝ) ^ n)) :
    ∃ κ : ℕ → Fin d → ℕ, κ 0 = k ∧ (∀ j, ∃ e : Fin d → Fin m, κ (j + 1) = fun i => m * κ j i + e i) ∧
      ∀ j, x ∈ cube (Scale.subCorner a 1 m (n + j) (κ j)) (1 / (m : ℝ) ^ (n + j)) := by
  classical
  have hstep : ∀ (N : ℕ) (p : Fin d → ℕ), ∃ e : Fin d → Fin m,
      x ∈ cube (Scale.subCorner a 1 m N p) (1 / (m : ℝ) ^ N) →
        x ∈ cube (Scale.subCorner a 1 m (N + 1) (fun i => m * p i + e i)) (1 / (m : ℝ) ^ (N + 1)) := by
    intro N p
    by_cases h : x ∈ cube (Scale.subCorner a 1 m N p) (1 / (m : ℝ) ^ N)
    · obtain ⟨e, he⟩ := exists_child_mem hm a N p h
      exact ⟨e, fun _ => he⟩
    · exact ⟨fun _ => ⟨0, hm⟩, fun h' => absurd h' h⟩
  choose E hE using hstep
  let κ : ℕ → Fin d → ℕ := fun j => Nat.rec k (fun j p => fun i => m * p i + E (n + j) p i) j
  have hκ0 : κ 0 = k := rfl
  have hκs : ∀ j, κ (j + 1) = fun i => m * κ j i + E (n + j) (κ j) i := fun j => rfl
  refine ⟨κ, hκ0, fun j => ⟨E (n + j) (κ j), hκs j⟩, fun j => ?_⟩
  induction j with
  | zero => simpa [hκ0] using hx
  | succ j ih =>
    rw [hκs j, ← add_assoc]
    exact hE (n + j) (κ j) ih

theorem chain_mem_gen {m : ℕ} {n : ℕ} {k : Fin d → ℕ} (hk : k ∈ Scale.gen d m n) {κ : ℕ → Fin d → ℕ}
    (hκ0 : κ 0 = k) (hκ : ∀ j, ∃ e : Fin d → Fin m, κ (j + 1) = fun i => m * κ j i + e i) :
    ∀ j, κ j ∈ Scale.gen d m (n + j) := by
  intro j
  induction j with
  | zero => rw [hκ0]; exact hk
  | succ j ih =>
    obtain ⟨e, he⟩ := hκ j
    rw [he, Scale.mem_gen]
    intro i
    have h1 := Scale.mem_gen.1 ih i
    have h2 := (e i).2
    calc m * κ j i + e i < m * κ j i + m := by omega
      _ = m * (κ j i + 1) := by ring
      _ ≤ m * m ^ (n + j) := Nat.mul_le_mul_left _ h1
      _ = m ^ (n + (j + 1)) := by ring

/-- The corner identity of a child: `c(N+1, m p + e) = c(c(N, p), 1/m^N; 1, e)`. -/
theorem subCorner_child {m : ℕ} (hm : 0 < m) (a : Fin d → ℝ) (N : ℕ) (p : Fin d → ℕ) (e : Fin d → Fin m) :
    Scale.subCorner a 1 m (N + 1) (fun i => m * p i + e i) =
      Scale.subCorner (Scale.subCorner a 1 m N p) (1 / (m : ℝ) ^ N) m 1 (fun i => e i) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  funext i
  simp only [Scale.subCorner, Nat.cast_add, Nat.cast_mul, pow_succ]
  field_simp
  ring

theorem side_child (m N : ℕ) : 1 / (m : ℝ) ^ N / (m : ℝ) ^ 1 = 1 / (m : ℝ) ^ (N + 1) := by
  rw [pow_one, pow_succ, div_div]

theorem fin_mem_gen_one {m : ℕ} (e : Fin d → Fin m) : (fun i => (e i : ℕ)) ∈ Scale.gen d m 1 :=
  Scale.mem_gen.2 fun i => by simp

/-- The corner of a cube lies on its frontier (`d ≥ 1`, any side). -/
theorem cornerPt_mem_frontier [NeZero d] (b : Fin d → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Scale.cornerPt b ∈ frontier (cube b t) := by
  rw [(Scale.isCompact_cube b t).isClosed.frontier_eq, Toll.interior_cube]
  refine ⟨Scale.cornerPt_mem ht, fun h => ?_⟩
  have h0 := (h 0).1
  exact lt_irrefl _ h0

/-- Both the corner of a cube and the corner of each child lie in its partition skeleton. -/
theorem corner_mem_skeleton [NeZero d] {m : ℕ} (hm : 0 < m) (c : Fin d → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Scale.cornerPt c ∈ Scale.skeleton m c s := by
  have h0 : (0 : Fin d → ℕ) ∈ Scale.gen d m 1 := Scale.mem_gen.2 fun i => by simpa using hm
  have hc : Scale.subCorner c s m 1 0 = c := by funext i; simp [Scale.subCorner]
  have := cornerPt_mem_frontier (d := d) (Scale.subCorner c s m 1 0)
    (div_nonneg hs (pow_nonneg (Nat.cast_nonneg m) 1))
  have h := Toll.frontier_child_subset_skeleton h0 this
  rwa [hc] at h

theorem childCorner_mem_skeleton [NeZero d] {m : ℕ} (c : Fin d → ℝ) {s : ℝ} (hs : 0 ≤ s) (e : Fin d → Fin m) :
    Scale.cornerPt (Scale.subCorner c s m 1 (fun i => e i)) ∈ Scale.skeleton m c s :=
  Toll.frontier_child_subset_skeleton (fin_mem_gen_one e)
    (cornerPt_mem_frontier _ (div_nonneg hs (pow_nonneg (Nat.cast_nonneg m) 1)))

/-- Points of a cube of side `r` are within `√d · r` of its corner. -/
theorem dist_cornerPt_le {b : Fin d → ℝ} {r : ℝ} (hr : 0 ≤ r) {x : Rd d} (hx : x ∈ cube b r) :
    dist (Scale.cornerPt b) x ≤ Real.sqrt d * r := by
  rw [EuclideanSpace.dist_eq]
  have hle : ∀ i, dist (Scale.cornerPt b i) (x i) ^ 2 ≤ r ^ 2 := fun i => by
    obtain ⟨h1, h2⟩ := hx i
    rw [Real.dist_eq, sq_abs]
    have : Scale.cornerPt b i = b i := rfl
    rw [this]
    nlinarith
  calc Real.sqrt (∑ i, dist (Scale.cornerPt b i) (x i) ^ 2) ≤ Real.sqrt (∑ _i : Fin d, r ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => hle i)
    _ = Real.sqrt d * r := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg d),
          Real.sqrt_sq hr]


/-- **Corner chaining** (graph node `MK:s6.2-skeletons-to-cubes#corner-chaining`, `m`-adic): if every skeleton chain
sum below the vertex `(n, k)` of `cube a 1` is at most `T`, then every point `x` of the cube `C_v` of `(n, k)` is within
internal distance `T` of the corner of `C_v`, inside `3C_v` (MK l. 787–793). -/
theorem internal_cornerPt_le [NeZero d] {D : ContMetric d} (hD : D.IsLength) {m : ℕ} (hm : 2 ≤ m)
    (a : Fin d → ℝ) (n : ℕ) (k : Fin d → ℕ) {T : ℝ≥0∞}
    (hT : ∀ κ : ℕ → Fin d → ℕ, κ 0 = k → (∀ j, ∃ e : Fin d → Fin m, κ (j + 1) = fun i => m * κ j i + e i) →
      ∀ N, ∑ j ∈ Finset.range (N + 1), skelLenM D m a (n + j) (κ j) ≤ T)
    {x : Rd d} (hx : x ∈ cube (Scale.subCorner a 1 m n k) (1 / (m : ℝ) ^ n)) :
    D.internal (tripleCube (Scale.subCorner a 1 m n k) (1 / (m : ℝ) ^ n))
      (Scale.cornerPt (Scale.subCorner a 1 m n k)) x ≤ T := by
  have hm0 : 0 < m := by omega
  obtain ⟨κ, hκ0, hκ, hxκ⟩ := exists_chain hm0 a n k hx
  set U := tripleCube (Scale.subCorner a 1 m n k) (1 / (m : ℝ) ^ n) with hU
  set c : ℕ → Fin d → ℝ := fun j => Scale.subCorner a 1 m (n + j) (κ j) with hc
  set s : ℕ → ℝ := fun j => 1 / (m : ℝ) ^ (n + j) with hs
  have hs0 : ∀ j, 0 < s j := fun j => by simp only [hs]; positivity
  have hc0 : c 0 = Scale.subCorner a 1 m n k := by simp only [hc, hκ0, add_zero]
  have hs0' : s 0 = 1 / (m : ℝ) ^ n := by simp only [hs, add_zero]
  have hchild : ∀ j, ∃ e : Fin d → Fin m,
      c (j + 1) = Scale.subCorner (c j) (s j) m 1 (fun i => e i) ∧ s (j + 1) = s j / (m : ℝ) ^ 1 := by
    intro j
    obtain ⟨e, he⟩ := hκ j
    refine ⟨e, ?_, ?_⟩
    · simp only [hc, hs, he]
      rw [← add_assoc, subCorner_child hm0]
    · simp only [hs]
      rw [side_child, add_assoc]
  have hnest : ∀ j, tripleCube (c j) (s j) ⊆ U := by
    intro j
    induction j with
    | zero => rw [hc0, hs0']
    | succ j ih =>
      obtain ⟨e, he1, he2⟩ := hchild j
      rw [he1, he2]
      exact (Scale.tripleCube_subcube_subset (hs0 j).le hm0 (fin_mem_gen_one e)).trans ih
  have hskel : ∀ j, (Scale.skeleton m (c j) (s j) ∩ Scale.skeleton m (c (j + 1)) (s (j + 1))).Nonempty := by
    intro j
    obtain ⟨e, he1, _⟩ := hchild j
    refine ⟨Scale.cornerPt (c (j + 1)), ?_, corner_mem_skeleton hm0 _ (hs0 _).le⟩
    rw [he1]
    exact childCorner_mem_skeleton _ (hs0 j).le e
  have hchain : ∀ N, D.internal U (Scale.cornerPt (c 0)) (Scale.cornerPt (c N)) ≤ T := by
    intro N
    refine (Scale.internal_le_sum_diamIn_chain D U (fun j => Scale.skeleton m (c j) (s j)) N
      (corner_mem_skeleton hm0 _ (hs0 0).le) (corner_mem_skeleton hm0 _ (hs0 N).le)
      (fun j _ => hskel j)).trans ?_
    refine le_trans (Finset.sum_le_sum fun j _ => Scale.diamIn_anti_domain D (hnest j) _) ?_
    exact hT κ hκ0 hκ N
  -- the corners converge to `x`
  have hsl : Tendsto s atTop (𝓝 0) := by
    have hm1 : (1 : ℝ) < m := by exact_mod_cast hm
    have h1 : Tendsto (fun j : ℕ => (1 / (m : ℝ) ^ n) * ((m : ℝ)⁻¹) ^ j) atTop (𝓝 ((1 / (m : ℝ) ^ n) * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 (by linarith)) (inv_lt_one_of_one_lt₀ hm1)).const_mul _
    rw [mul_zero] at h1
    refine h1.congr fun j => ?_
    simp only [hs, pow_add, inv_pow]
    field_simp
  have hconv : Tendsto (fun N => Scale.cornerPt (c N)) atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h2 : Tendsto (fun N => Real.sqrt d * s N) atTop (𝓝 0) := by
      simpa using hsl.const_mul (Real.sqrt d)
    exact squeeze_zero (fun N => dist_nonneg) (fun N => dist_cornerPt_le (hs0 N).le (hxκ N)) h2
  have hxU : x ∈ U := Scale.cube_subset_tripleCube (by positivity) hx
  have hpU : Scale.cornerPt (c 0) ∈ U := by
    rw [hc0]; exact Scale.cube_subset_tripleCube (by positivity) (Scale.cornerPt_mem (by positivity))
  have hUo : IsOpen U := Scale.isOpen_tripleCube _ _
  have hcont : ContinuousAt (fun z => D.internal U (Scale.cornerPt (c 0)) z) x := by
    have h := (D.continuousOn_internal hD hUo).continuousAt
      ((hUo.prod hUo).mem_nhds (mk_mem_prod hpU hxU))
    exact h.comp (f := fun z => (Scale.cornerPt (c 0), z)) (by fun_prop)
  have hlim := hcont.tendsto.comp hconv
  rw [← hc0]
  exact le_of_tendsto' hlim fun N => hchain N

/-- The internal diameter of `C_v` in `3C_v` is at most `2T` (MK l. 787–793). -/
theorem cubeDiam_le_two_mul [NeZero d] {D : ContMetric d} (hD : D.IsLength) {m : ℕ} (hm : 2 ≤ m)
    (a : Fin d → ℝ) (n : ℕ) (k : Fin d → ℕ) {T : ℝ≥0∞}
    (hT : ∀ κ : ℕ → Fin d → ℕ, κ 0 = k → (∀ j, ∃ e : Fin d → Fin m, κ (j + 1) = fun i => m * κ j i + e i) →
      ∀ N, ∑ j ∈ Finset.range (N + 1), skelLenM D m a (n + j) (κ j) ≤ T) :
    Scale.cubeDiam D (Scale.subCorner a 1 m n k) (1 / (m : ℝ) ^ n) ≤ 2 * T := by
  refine iSup₂_le fun u hu => iSup₂_le fun v hv => ?_
  set U := tripleCube (Scale.subCorner a 1 m n k) (1 / (m : ℝ) ^ n)
  set p := Scale.cornerPt (Scale.subCorner a 1 m n k)
  calc D.internal U u v ≤ D.internal U u p + D.internal U p v := D.internal_triangle U u p v
    _ = D.internal U p u + D.internal U p v := by rw [D.internal_comm U u p]
    _ ≤ T + T := add_le_add (internal_cornerPt_le hD hm a n k hT hu) (internal_cornerPt_le hD hm a n k hT hv)
    _ = 2 * T := (two_mul T).symm

/-! ## Chains in the killed tree -/

section TreeChain

variable [NeZero d] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ) (γ b : ℝ)
  (D : DistRd d → ContMetric d) (m : ℕ) (a : Fin d → ℝ)

/-- A chain sum of skeleton lengths along good vertices is at most the killed tree height. -/
theorem sum_chain_le_treeHtM (ω : Ω) : ∀ (N n : ℕ) (κ : ℕ → Fin d → ℕ),
    (∀ j, ∃ e : Fin d → Fin m, κ (j + 1) = fun i => m * κ j i + e i) →
    (∀ j ≤ N, ω ∈ goodM P W γ b m a (n + j) (κ j)) →
    ∑ j ∈ Finset.range (N + 1), skelLenM (D (fieldX P W ω)) m a (n + j) (κ j) ≤
      treeHtM P W γ b D m a N n (κ 0) ω := by
  intro N
  induction N with
  | zero =>
    intro n κ _ hg
    have hg0 := hg 0 le_rfl
    rw [add_zero] at hg0
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, add_zero]
    show _ ≤ (goodM P W γ b m a n (κ 0)).indicator (fun ω => skelLenM (D (fieldX P W ω)) m a n (κ 0)) ω
    rw [indicator_of_mem hg0]
  | succ N ih =>
    intro n κ hκ hg
    have hg0 := hg 0 (Nat.zero_le _)
    rw [add_zero] at hg0
    obtain ⟨e, he⟩ := hκ 0
    have h1 := ih (n + 1) (fun j => κ (j + 1)) (fun j => hκ (j + 1)) (fun j hj => by
      have := hg (j + 1) (by omega)
      rwa [show n + (j + 1) = n + 1 + j by ring] at this)
    rw [Finset.sum_range_succ']
    have hsum : ∑ j ∈ Finset.range (N + 1), skelLenM (D (fieldX P W ω)) m a (n + (j + 1)) (κ (j + 1)) =
        ∑ j ∈ Finset.range (N + 1), skelLenM (D (fieldX P W ω)) m a (n + 1 + j) (κ (j + 1)) :=
      Finset.sum_congr rfl fun j _ => by rw [show n + (j + 1) = n + 1 + j by ring]
    rw [hsum, add_zero]
    show _ ≤ (goodM P W γ b m a n (κ 0)).indicator (fun ω => skelLenM (D (fieldX P W ω)) m a n (κ 0) +
      ⨆ e : Fin d → Fin m, treeHtM P W γ b D m a N (n + 1) (fun i => m * κ 0 i + e i) ω) ω
    rw [indicator_of_mem hg0, add_comm]
    refine add_le_add le_rfl (h1.trans ?_)
    exact le_iSup_of_le e (by rw [← he])

/-- Bad vertices carry height zero. -/
theorem treeHtM_eq_zero_of_notMem {ω : Ω} {n : ℕ} {k : Fin d → ℕ} (h : ω ∉ goodM P W γ b m a n k) (N : ℕ) :
    treeHtM P W γ b D m a N n k ω = 0 := by
  cases N with
  | zero => exact indicator_of_notMem h _
  | succ N => exact indicator_of_notMem h _

/-- A child subtree is dominated by its parent's tree one level deeper. -/
theorem treeHtM_child_le (hm : 0 < m) (N n : ℕ) (k : Fin d → ℕ) (e : Fin d → Fin m) (ω : Ω) :
    treeHtM P W γ b D m a N (n + 1) (fun i => m * k i + e i) ω ≤ treeHtM P W γ b D m a (N + 1) n k ω := by
  by_cases h : ω ∈ goodM P W γ b m a n k
  · show _ ≤ (goodM P W γ b m a n k).indicator (fun ω => skelLenM (D (fieldX P W ω)) m a n k +
      ⨆ e : Fin d → Fin m, treeHtM P W γ b D m a N (n + 1) (fun i => m * k i + e i) ω) ω
    rw [indicator_of_mem h]
    exact le_add_left (le_iSup_of_le e le_rfl)
  · rw [treeHtM_eq_zero_of_notMem P W γ b D m a (fun h' => h (goodM_succ_subset hm a n k e h'))]
    exact zero_le

theorem treeHtInfM_child_le (hm : 0 < m) (n : ℕ) (k : Fin d → ℕ) (e : Fin d → Fin m) (ω : Ω) :
    treeHtInfM P W γ b D m a (n + 1) (fun i => m * k i + e i) ω ≤ treeHtInfM P W γ b D m a n k ω :=
  iSup_le fun N => (treeHtM_child_le P W γ b D m a hm N n k e ω).trans
    (le_iSup (fun N => treeHtM P W γ b D m a N n k ω) (N + 1))

omit [NeZero d] in
/-- On the barrier event of `cube a 1` every vertex is good (MK l. 787, "on `E_a` every cube is good"). -/
theorem goodM_of_mem_barrier (hm : 1 ≤ m) {ω : Ω}
    (hω : ω ∈ MinkowskiContent.Chaos.barrier P W γ b (cube a 1)) {n : ℕ} {k : Fin d → ℕ}
    (hk : k ∈ Scale.gen d m n) : ω ∈ goodM P W γ b m a n k := by
  intro j hj1 hjn z hz t ht
  refine hω z (Scale.subcube_subset zero_le_one (div_mem_gen hm hjn hk) hz) t ?_
  have hlog : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  have hj : (0 : ℝ) ≤ (j : ℝ) - 1 := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    linarith
  exact le_trans (mul_nonneg hj hlog) ht.1

/-- **Skeletons to cubes at every vertex** (graph nodes `MK:s6.2-skeletons-to-cubes`,
`MK:s6.2-shrinking#corner-chaining-levels`): on the barrier event of `cube a 1` and for a length metric, the internal
diameter of every level-`n` cube is at most twice its killed subtree height. -/
theorem cubeDiam_le_treeHtInfM (hm : 2 ≤ m) {ω : Ω} (hL : (D (fieldX P W ω)).IsLength)
    (hω : ω ∈ MinkowskiContent.Chaos.barrier P W γ b (cube a 1)) {n : ℕ} {k : Fin d → ℕ}
    (hk : k ∈ Scale.gen d m n) :
    Scale.cubeDiam (D (fieldX P W ω)) (Scale.subCorner a 1 m n k) (1 / (m : ℝ) ^ n) ≤
      2 * treeHtInfM P W γ b D m a n k ω := by
  refine cubeDiam_le_two_mul hL hm a n k fun κ hκ0 hκ N => ?_
  have hgen := chain_mem_gen hk hκ0 hκ
  refine le_trans ?_ (le_iSup (fun N => treeHtM P W γ b D m a N n k ω) N)
  rw [← hκ0]
  exact sum_chain_le_treeHtM P W γ b D m a ω N n κ hκ fun j _ =>
    goodM_of_mem_barrier P W γ b m a (by omega) hω (hgen j)

end TreeChain

/-! ## The maximal killed subtree height `M_n` -/

/-- `M_n(b)`: the largest normalized killed subtree height at a level-`n` vertex of `cube a 1` (zero at bad vertices;
MK l. 796–797, Y-units: normalization `e^{-ξb}`). -/
def maxHt [NeZero d] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ) (γ ξ b : ℝ)
    (D : DistRd d → ContMetric d) (m : ℕ) (a : Fin d → ℝ) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ k ∈ Scale.gen d m n, ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtInfM P W γ b D m a n k ω

section MaxHt

variable [NeZero d] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ) (γ ξ b : ℝ)
  (D : DistRd d → ContMetric d) (m : ℕ) (a : Fin d → ℝ)

/-- **Monotonicity** `M_{n+1} ≤ M_n` (graph node `MK:s6.2-shrinking#monotone`, pathwise). -/
theorem maxHt_succ_le (hm : 0 < m) (n : ℕ) (ω : Ω) :
    maxHt P W γ ξ b D m a (n + 1) ω ≤ maxHt P W γ ξ b D m a n ω := by
  refine iSup₂_le fun k' hk' => ?_
  set k : Fin d → ℕ := fun i => k' i / m with hkdef
  set e : Fin d → Fin m := fun i => ⟨k' i % m, Nat.mod_lt _ hm⟩ with hedef
  have hk'eq : k' = fun i => m * k i + e i := funext fun i => (Nat.div_add_mod (k' i) m).symm
  have hk : k ∈ Scale.gen d m n := Scale.mem_gen.2 fun i => by
    have := Scale.mem_gen.1 hk' i
    rw [hkdef, Nat.div_lt_iff_lt_mul hm, ← pow_succ]
    exact this
  rw [hk'eq]
  exact le_iSup₂_of_le (f := fun k (_ : k ∈ Scale.gen d m n) =>
      ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtInfM P W γ b D m a n k ω) k hk
    (by gcongr; exact treeHtInfM_child_le P W γ b D m a hm n k e ω)

theorem antitone_maxHt (hm : 0 < m) (ω : Ω) : Antitone fun n => maxHt P W γ ξ b D m a n ω :=
  antitone_nat_of_succ_le fun n => maxHt_succ_le P W γ ξ b D m a hm n ω

/-- On the barrier: `max_v diam(C_v; D^{3C_v}) ≤ 2 e^{ξb} M_n(b)` (MK l. 806–810). -/
theorem iSup_cubeDiam_le_maxHt (hm : 2 ≤ m) {ω : Ω} (hL : (D (fieldX P W ω)).IsLength)
    (hω : ω ∈ MinkowskiContent.Chaos.barrier P W γ b (cube a 1)) (n : ℕ) :
    ⨆ k ∈ Scale.gen d m n, Scale.cubeDiam (D (fieldX P W ω)) (Scale.subCorner a 1 m n k) (1 / (m : ℝ) ^ n) ≤
      2 * ENNReal.ofReal (Real.exp (ξ * b)) * maxHt P W γ ξ b D m a n ω := by
  refine iSup₂_le fun k hk => (cubeDiam_le_treeHtInfM P W γ b D m a hm hL hω hk).trans ?_
  rw [mul_assoc]
  gcongr
  have h1 : treeHtInfM P W γ b D m a n k ω =
      ENNReal.ofReal (Real.exp (ξ * b)) * (ENNReal.ofReal (Real.exp (-(ξ * b))) *
        treeHtInfM P W γ b D m a n k ω) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      ENNReal.ofReal_one, one_mul]
  rw [h1]
  gcongr
  exact le_iSup₂_of_le (f := fun k (_ : k ∈ Scale.gen d m n) =>
      ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtInfM P W γ b D m a n k ω) k hk le_rfl

end MaxHt

/-! ## Moments to almost sure convergence -/

/-- An antitone sequence of `[0, ∞]`-valued functions whose `q`-th moments tend to zero tends to zero almost surely
(graph node `MK:s6.2-shrinking#heights-to-zero`, the abstract step). -/
theorem ae_tendsto_zero_of_antitone {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ → Ω → ℝ≥0∞} {q : ℝ}
    (hq : 0 < q) (hM : ∀ n, AEMeasurable (M n) P) (hanti : ∀ ω, Antitone fun n => M n ω)
    (hmom : Tendsto (fun n => ∫⁻ ω, M n ω ^ q ∂P) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => M n ω) atTop (𝓝 0) := by
  have hε : ∀ j : ℕ, P {ω | ((j : ℝ≥0∞) + 1)⁻¹ < ⨅ n, M n ω} = 0 := by
    intro j
    set ε : ℝ≥0∞ := ((j : ℝ≥0∞) + 1)⁻¹ with hεdef
    have hε0 : ε ≠ 0 := by simp [hεdef]
    have hεt : ε ≠ ⊤ := by simp [hεdef]
    have hεq0 : ε ^ q ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hε0) hεt).ne'
    have hεqt : ε ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq.le hεt
    have hbd : ∀ n, P {ω | ε < ⨅ n, M n ω} ≤ (∫⁻ ω, M n ω ^ q ∂P) / ε ^ q := by
      intro n
      refine le_trans (measure_mono fun ω hω => ?_) (meas_ge_le_lintegral_div ((hM n).pow_const q) hεq0 hεqt)
      have h1 : ε ≤ M n ω := le_trans hω.le (iInf_le _ n)
      exact ENNReal.rpow_le_rpow h1 hq.le
    have hlim : Tendsto (fun n => (∫⁻ ω, M n ω ^ q ∂P) / ε ^ q) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.div_const hmom (Or.inr hεq0)
      simpa using this
    exact le_antisymm (ge_of_tendsto' hlim hbd) zero_le
  have hall : ∀ᵐ ω ∂P, ∀ j : ℕ, ⨅ n, M n ω ≤ ((j : ℝ≥0∞) + 1)⁻¹ := by
    rw [ae_all_iff]
    intro j
    refine measure_mono_null (fun ω hω => ?_) (hε j)
    have h : ¬ (⨅ n, M n ω ≤ ((j : ℝ≥0∞) + 1)⁻¹) := hω
    exact not_le.1 h
  filter_upwards [hall] with ω hω
  have h0 : ⨅ n, M n ω = 0 := by
    have hlim : Tendsto (fun j : ℕ => ((j : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def] using this
    exact le_antisymm (ge_of_tendsto' hlim hω) zero_le
  rw [← h0]
  exact tendsto_atTop_iInf (hanti ω)


section Vertex

variable [NeZero d] {ξ γ : ℝ} {D : DistRd d → ContMetric d}

omit [NeZero d] in
/-- The CH-VER identity at every vertex (CH-VER is proved: `CriticalCase.Chaos.ae_bandField_wnScale`). -/
theorem ae_FBAt_chver {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W)
    {m : ℕ} (hm : 1 ≤ m) (a : Fin d → ℝ) (n : ℕ) (k : Fin d → ℕ) : ∀ᵐ ω ∂P, FBAt P W m a n k ω :=
  CriticalCase.Chaos.ae_bandField_wnScale hW
    (mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast hm))) _

/-- `treeHtInfM` is a.e. measurable. -/
theorem aemeasurable_treeHtInfM (hD : IsStrongExpMetric d ξ γ D) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) (b : ℝ) {m : ℕ} (hm : 0 < m) (a : Fin d → ℝ) (n : ℕ)
    (k : Fin d → ℕ) : AEMeasurable (treeHtInfM P W γ b D m a n k) P :=
  AEMeasurable.iSup fun N => aemeasurable_treeHtM hD hW γ b hm a N n k

/-- Fine-noise Borel version of the rescaled infinite-depth tree `T'_β` at the vertex `(n, k)`. -/
theorem exists_fine_version_treeHtInfM (hD : IsStrongExpMetric d ξ γ D) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) {m : ℕ} (hm : 1 ≤ m) (a : Fin d → ℝ) (n : ℕ)
    (k : Fin d → ℕ) (hFB : ∀ᵐ ω ∂P, FBAt P W m a n k ω) (β : ℝ) :
    ∃ ZB : Ω → ℝ≥0∞, Measurable[fineSigma P W ((n : ℝ) * Real.log m)] ZB ∧
      treeHtInfM P (vertexWN W m a n k) γ β D m 0 0 0 =ᵐ[P] ZB := by
  have hm0 : 0 < m := hm
  have ht : 0 ≤ (n : ℝ) * Real.log m := mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast hm))
  have hW' : IsWhiteNoise P (vertexWN W m a n k) := Field.isWhiteNoise_wnScale hW _ _
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_skelB hm0 (0 : Fin d → ℝ)
  have hFS := Field.measurable_fineShift_fineSigma hW ht (WithLp.toLp 2 (Scale.subCorner a 1 m n k))
  have hLB : ∀ n' k', Measurable[fineSigma P W ((n : ℝ) * Real.log m)]
      (fun ω => Φ n' k' (D (fineShift P W ((n : ℝ) * Real.log m) (WithLp.toLp 2 (Scale.subCorner a 1 m n k)) ω))) :=
    fun n' k' => (hΦ n' k').comp (hD.measurable.comp hFS)
  have hTB := measurable_treeG (m := m) (fun n' k' => measurableSet_goodM_vertexWN hW hm a n k hFB γ β n' k') hLB
  refine ⟨fun ω => ⨆ N, treeG m (goodM P (vertexWN W m a n k) γ β m 0) (fun n' k' ω => Φ n' k'
      (D (fineShift P W ((n : ℝ) * Real.log m) (WithLp.toLp 2 (Scale.subCorner a 1 m n k)) ω))) N 0 0 ω,
    Measurable.iSup fun N => hTB N 0 0, ?_⟩
  filter_upwards [Field.ae_fineShift_eq hW ht (WithLp.toLp 2 (Scale.subCorner a 1 m n k)),
    Field.ae_isLength_fieldX hD hW'] with ω hfs hlen
  refine iSup_congr fun N => ?_
  rw [treeHtM_eq_treeG]
  refine treeG_congr (fun _ _ => Iff.rfl) (fun n' k' => ?_) N 0 0
  show skelLenM (D (fieldX P (vertexWN W m a n k) ω)) m 0 n' k' = _
  rw [← hfs]
  exact hΦe n' k' _ (hfs ▸ hlen)

/-- The real inequality on the piece `⌈y + O⌉ = j`: `e^{qξ(O−y)} e^{qξj} K e^{−γj} ≤ K e^{qξ} e^{−γy} e^{2qξO}`. -/
theorem vertex_real_bound {q ξ γ K y O j : ℝ} (hq : 0 < q) (hξ : 0 < ξ) (hγ : 0 < γ) (hK : 0 ≤ K) (hO : 0 ≤ O)
    (hj1 : y + O ≤ j) (hj2 : j ≤ y + O + 1) :
    Real.exp (q * ξ * (O - y)) * (Real.exp (q * ξ * j) * K * Real.exp (-(γ * j))) ≤
      K * Real.exp (q * ξ) * (Real.exp (-(γ * y)) * Real.exp (2 * q * ξ * O)) := by
  have e1 : Real.exp (q * ξ * (O - y)) * (Real.exp (q * ξ * j) * K * Real.exp (-(γ * j))) =
      K * Real.exp (q * ξ * (O - y) + q * ξ * j + -(γ * j)) := by
    rw [Real.exp_add, Real.exp_add]; ring
  have e2 : K * Real.exp (q * ξ) * (Real.exp (-(γ * y)) * Real.exp (2 * q * ξ * O)) =
      K * Real.exp (q * ξ + -(γ * y) + 2 * q * ξ * O) := by
    rw [Real.exp_add, Real.exp_add]; ring
  rw [e1, e2]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK
  have hqξ : 0 ≤ q * ξ := (mul_pos hq hξ).le
  nlinarith [mul_le_mul_of_nonneg_left hj2 hqξ, mul_le_mul_of_nonneg_left hj1 hγ.le, mul_nonneg hγ.le hO]

/-- **Conditional subtree height at a vertex** (graph nodes `MK:s6.2-shrinking#conditional-height` and, after the
integration, the per-vertex part of `#critical-tilt-sum`): for a non-root vertex `(n, k)` of `cube a 1`, the `q`-th moment
of its normalized infinite-depth killed subtree height is at most `K e^{qξ} E[1_{alive} e^{−γ y} e^{2qξ O}]`, where
`y = Y^b_{t_n}(c_{n,k})` and `O` is the coarse oscillation; `K` is the constant of KTH-1's infinite-depth (6.6), used
for the independent rescaled copy at the integer barrier `⌈y + O⌉`. -/
theorem lintegral_vertex_le (hD : IsStrongExpMetric d ξ γ D) (hξ : 0 < ξ) (hγ : 0 < γ) {m : ℕ} (hm : 2 ≤ m)
    {q K : ℝ} (hq : 0 < q) (hK : 0 ≤ K)
    (hKT : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ),
      IsWhiteNoise P W → ∀ (a : Fin d → ℝ) (b : ℝ), 0 ≤ b →
        ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtInfM P W γ b D m a 0 0 ω) ^ q ∂P ≤
          ENNReal.ofReal (K * Real.exp (-(γ * b))))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) (b : ℝ)
    (a : Fin d → ℝ) {n : ℕ} (hn : 1 ≤ n) (k : Fin d → ℕ) :
    ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtInfM P W γ b D m a n k ω) ^ q ∂P ≤
      ENNReal.ofReal (K * Real.exp (q * ξ)) *
        ∫⁻ ω in alive P W γ b ((n : ℝ) * Real.log m) (WithLp.toLp 2 (Scale.subCorner a 1 m n k)),
          ENNReal.ofReal (Real.exp (-(γ * height P W γ b ((n : ℝ) * Real.log m)
            (WithLp.toLp 2 (Scale.subCorner a 1 m n k)) ω))) *
          oscExp P W (2 * q * ξ) (treeOscBox d) ((n : ℝ) * Real.log m) (WithLp.toLp 2 (Scale.subCorner a 1 m n k)) ω ∂P := by
  have hm0 : 0 < m := by omega
  have hm1 : 1 ≤ m := by omega
  have hm1' : 1 < m := by omega
  set t : ℝ := (n : ℝ) * Real.log m with htdef
  have ht : 0 ≤ t := mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast hm1))
  set z : Rd d := WithLp.toLp 2 (Scale.subCorner a 1 m n k) with hz
  set W' := vertexWN W m a n k with hW'def
  have hW' : IsWhiteNoise P W' := Field.isWhiteNoise_wnScale hW _ _
  set y : Ω → ℝ := fun ω => height P W γ b t z ω with hy
  set O : Ω → ℝ := fun ω => oscMax P W t z ω with hO
  set G := goodM P W γ b m a n k with hG
  set J : Ω → ℕ := fun ω => ⌈y ω + O ω⌉₊ with hJ
  set c₀ : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(ξ * b))) with hc₀
  set F : ℕ → Ω → ℝ≥0∞ := fun j => G.indicator
    (fun ω => {ω | J ω = j}.indicator (fun ω => ENNReal.ofReal (Real.exp (q * ξ * (O ω - y ω)))) ω) with hF
  set T' : ℕ → Ω → ℝ≥0∞ := fun j => treeHtInfM P W' γ j D m 0 0 0 with hT'
  have hFB := ae_FBAt_chver hW hm1 a n k
  -- measurability of the coarse factors
  have hymeas : Measurable[filt P W t] y := Filtration.measurable_height_filt hW γ b le_rfl z
  have hOmeas : Measurable[filt P W t] O :=
    measurable_oscMax_of (m' := filt P W t) fun x => Field.measurable_bandField_filt hW le_rfl x
  have hGmeas : MeasurableSet[filt P W t] G := measurableSet_goodM_filt hW a n k hm1
  have hJmeas : Measurable[filt P W t] J := Nat.measurable_ceil.comp (hymeas.add hOmeas)
  have hFmeas : ∀ j, Measurable[filt P W t] (F j) := fun j =>
    (Measurable.indicator (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (hOmeas.sub hymeas)))) (hJmeas (measurableSet_singleton j))).indicator hGmeas
  have hFmeas' : ∀ j, Measurable (F j) := fun j => (hFmeas j).mono (Field.filt_le t) le_rfl
  -- Step 1: the pathwise bound by the pieces
  have hpath : ∀ᵐ ω ∂P, (c₀ * treeHtInfM P W γ b D m a n k ω) ^ q ≤ ∑' j, F j ω * T' j ω ^ q := by
    filter_upwards [ae_treeHtM_le_rescaled hD hξ.le hW hm1 b a n k hFB] with ω hω
    by_cases hg : ω ∈ G
    · have hy0 : 0 < y ω := goodM_subset_alive hm1' a hn k hg t ⟨ht, le_rfl⟩
      have hO0 : 0 ≤ O ω := oscMax_nonneg P W t z ω
      have hJle : y ω + O ω ≤ (J ω : ℝ) := Nat.le_ceil _
      have hT : treeHtInfM P W γ b D m a n k ω ≤
          ENNReal.ofReal (Real.exp (ξ * (b - y ω + O ω))) * treeHtInfM P W' γ (J ω) D m 0 0 0 ω := by
        unfold treeHtInfM
        rw [ENNReal.mul_iSup]
        refine iSup_mono fun N => (hω.1 N).trans ?_
        gcongr
        exact treeHtM_mono_barrier P W' γ hJle D m 0 N 0 0 ω
      have h1 : c₀ * treeHtInfM P W γ b D m a n k ω ≤
          ENNReal.ofReal (Real.exp (ξ * (O ω - y ω))) * T' (J ω) ω := by
        calc c₀ * treeHtInfM P W γ b D m a n k ω
            ≤ c₀ * (ENNReal.ofReal (Real.exp (ξ * (b - y ω + O ω))) * T' (J ω) ω) := by gcongr
          _ = _ := by
            rw [← mul_assoc, hc₀, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            congr 3
            ring
      refine (ENNReal.rpow_le_rpow h1 hq.le).trans ?_
      refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (J ω))
      have hFJ : F (J ω) ω = ENNReal.ofReal (Real.exp (q * ξ * (O ω - y ω))) := by
        simp only [hF]
        rw [indicator_of_mem hg, indicator_of_mem (show ω ∈ {ω' | J ω' = J ω} from rfl)]
      rw [hFJ, ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq.le,
        ← Real.exp_mul]
      congr 3
      ring
    · have h0 : treeHtInfM P W γ b D m a n k ω = 0 := by
        rw [treeHtInfM]
        exact ENNReal.iSup_eq_zero.2 fun N => treeHtM_eq_zero_of_notMem P W γ b D m a hg N
      rw [h0, mul_zero, ENNReal.zero_rpow_of_pos hq]
      exact zero_le
  -- Step 2: integrate piece by piece (independence of `𝓕_t` and the fine noise)
  have hT'meas : ∀ j, AEMeasurable (T' j) P := fun j => aemeasurable_treeHtInfM hD hW' j hm0 0 0 0
  have hmom : ∀ j : ℕ, ∫⁻ ω, T' j ω ^ q ∂P ≤
      ENNReal.ofReal (Real.exp (q * ξ * j) * K * Real.exp (-(γ * j))) := by
    intro j
    have hb := hKT P W' hW' 0 j (Nat.cast_nonneg j)
    calc ∫⁻ ω, T' j ω ^ q ∂P = ∫⁻ ω, ENNReal.ofReal (Real.exp (q * ξ * j)) *
          (ENNReal.ofReal (Real.exp (-(ξ * j))) * T' j ω) ^ q ∂P := by
          refine lintegral_congr fun ω => ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← mul_assoc,
            ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← Real.exp_mul, ← Real.exp_add]
          have : q * ξ * (j : ℝ) + -(ξ * j) * q = 0 := by ring
          rw [this, Real.exp_zero, ENNReal.ofReal_one, one_mul]
      _ = ENNReal.ofReal (Real.exp (q * ξ * j)) *
          ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(ξ * j))) * T' j ω) ^ q ∂P :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.exp (q * ξ * j)) * ENNReal.ofReal (K * Real.exp (-(γ * j))) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc]
  have hpt : ∀ ω, ∑' j, F j ω * ENNReal.ofReal (Real.exp (q * ξ * j) * K * Real.exp (-(γ * j))) ≤
      (alive P W γ b t z).indicator (fun ω => ENNReal.ofReal (K * Real.exp (q * ξ)) *
        (ENNReal.ofReal (Real.exp (-(γ * y ω))) * oscExp P W (2 * q * ξ) (treeOscBox d) t z ω)) ω := by
    intro ω
    by_cases hg : ω ∈ G
    · have hal : ω ∈ alive P W γ b t z := goodM_subset_alive hm1' a hn k hg
      have hy0 : 0 < y ω := hal t ⟨ht, le_rfl⟩
      have hO0 : 0 ≤ O ω := oscMax_nonneg P W t z ω
      have hJ1 : y ω + O ω ≤ (J ω : ℝ) := Nat.le_ceil _
      have hJ2 : (J ω : ℝ) ≤ y ω + O ω + 1 := (Nat.ceil_lt_add_one (by linarith)).le
      have hsingle : ∑' j, F j ω * ENNReal.ofReal (Real.exp (q * ξ * j) * K * Real.exp (-(γ * j))) =
          F (J ω) ω * ENNReal.ofReal (Real.exp (q * ξ * (J ω)) * K * Real.exp (-(γ * (J ω)))) := by
        refine tsum_eq_single (J ω) fun j hj => ?_
        have : F j ω = 0 := by
          simp only [hF]
          rw [indicator_of_mem hg, indicator_of_notMem (show ω ∉ {ω' | J ω' = j} from fun h => hj h.symm)]
        rw [this, zero_mul]
      have hFJ : F (J ω) ω = ENNReal.ofReal (Real.exp (q * ξ * (O ω - y ω))) := by
        simp only [hF]
        rw [indicator_of_mem hg, indicator_of_mem (show ω ∈ {ω' | J ω' = J ω} from rfl)]
      rw [hsingle, hFJ, indicator_of_mem hal, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      calc ENNReal.ofReal (Real.exp (q * ξ * (O ω - y ω)) *
            (Real.exp (q * ξ * (J ω)) * K * Real.exp (-(γ * (J ω)))))
          ≤ ENNReal.ofReal (K * Real.exp (q * ξ) * (Real.exp (-(γ * y ω)) * Real.exp (2 * q * ξ * O ω))) :=
            ENNReal.ofReal_le_ofReal (vertex_real_bound hq hξ hγ hK hO0 hJ1 hJ2)
        _ = ENNReal.ofReal (K * Real.exp (q * ξ)) * (ENNReal.ofReal (Real.exp (-(γ * y ω))) *
            ENNReal.ofReal (Real.exp (2 * q * ξ * O ω))) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Real.exp_pos _).le]
        _ ≤ _ := by
            gcongr
            exact ofReal_exp_mul_oscMax_le P W (2 * q * ξ) t z ω
    · have h0 : ∀ j, F j ω = 0 := fun j => by simp only [hF]; rw [indicator_of_notMem hg]
      simp only [h0, zero_mul, tsum_zero]
      exact zero_le
  calc ∫⁻ ω, (c₀ * treeHtInfM P W γ b D m a n k ω) ^ q ∂P ≤ ∫⁻ ω, ∑' j, F j ω * T' j ω ^ q ∂P :=
        lintegral_mono_ae hpath
    _ = ∑' j, ∫⁻ ω, F j ω * T' j ω ^ q ∂P :=
        lintegral_tsum fun j => (hFmeas' j).aemeasurable.mul ((hT'meas j).pow_const q)
    _ = ∑' j, (∫⁻ ω, F j ω ∂P) * ∫⁻ ω, T' j ω ^ q ∂P := by
        congr 1
        funext j
        obtain ⟨ZB, hZB, hZ⟩ := exists_fine_version_treeHtInfM hD hW hm1 a n k hFB (j : ℝ)
        exact lintegral_mul_fine_eq hW t (hFmeas j) (hZB.pow_const q) (hZ.mono fun ω h => by
          show T' j ω ^ q = ZB ω ^ q
          simp only [hT']
          rw [h])
    _ ≤ ∑' j, (∫⁻ ω, F j ω ∂P) * ENNReal.ofReal (Real.exp (q * ξ * j) * K * Real.exp (-(γ * j))) :=
        ENNReal.tsum_le_tsum fun j => by gcongr; exact hmom j
    _ = ∫⁻ ω, ∑' j, F j ω * ENNReal.ofReal (Real.exp (q * ξ * j) * K * Real.exp (-(γ * j))) ∂P := by
        rw [lintegral_tsum fun j => ((hFmeas' j).mul_const _).aemeasurable]
        congr 1
        funext j
        rw [lintegral_mul_const _ (hFmeas' j)]
    _ ≤ ∫⁻ ω, (alive P W γ b t z).indicator (fun ω => ENNReal.ofReal (K * Real.exp (q * ξ)) *
          (ENNReal.ofReal (Real.exp (-(γ * y ω))) * oscExp P W (2 * q * ξ) (treeOscBox d) t z ω)) ω ∂P :=
        lintegral_mono hpt
    _ ≤ ∫⁻ ω in alive P W γ b t z, ENNReal.ofReal (K * Real.exp (q * ξ)) *
          (ENNReal.ofReal (Real.exp (-(γ * y ω))) * oscExp P W (2 * q * ξ) (treeOscBox d) t z ω) ∂P :=
        lintegral_indicator_le _ _
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end Vertex


/-! ## The critical tilt and the level-`n` sum -/

/-- **The critical tilt identity** (MK l. 802, Y-units): `e^{−γY_t} = e^{−γb} e^{−dt} e^{γX_t − γ²t/2}` when
`γ² = 2d`. -/
theorem exp_neg_height_eq {γ : ℝ} (hγd : γ ^ 2 = 2 * d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : WN d → Ω → ℝ) (b t : ℝ) (x : Rd d) (ω : Ω) :
    Real.exp (-(γ * height P W γ b t x ω)) =
      Real.exp (-(γ * b)) * Real.exp (-(d * t)) * Real.exp (γ * bandField P W t x ω - γ ^ 2 * t / 2) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [Filtration.height]
  linear_combination (-t / 2) * hγd

/-- `m^{dn} e^{−d t_n} = 1` at `t_n = n log m` (MK l. 838–839). -/
theorem card_mul_exp_neg_eq_one {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (((m ^ n) ^ d : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(d * ((n : ℝ) * Real.log m)))) = 1 := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h : (((m ^ n) ^ d : ℕ) : ℝ) = Real.exp (d * ((n : ℝ) * Real.log m)) := by
    rw [show (d : ℝ) * ((n : ℝ) * Real.log m) = ((n * d : ℕ) : ℝ) * Real.log m by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log hm']
    push_cast
    ring
  rw [h, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]

/-- GS's band-field bound `eq6.3#apply-6.2` at `f ≡ 1` (SIMPLER: the shrinking needs no `f`). -/
theorem gs_one {γ : ℝ} {V₀ : Set (Rd d)} {l A C : ℝ}
    (hGS : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ),
      IsWhiteNoise P W → ∀ (b t : ℝ) (x : Rd d) (f : ℝ → ℝ), 0 ≤ t → Measurable f → (∀ y, 0 < f y) →
        (∀ y z, |Real.log (f y) - Real.log (f z)| ≤ 0 * |y - z|) →
        ∫⁻ ω in alive P W γ b t x, ENNReal.ofReal (Real.exp (γ * bandField P W t x ω - γ ^ 2 * t / 2) *
            f (height P W γ b t x ω)) * oscExp P W l V₀ t x ω ∂P ≤
          ENNReal.ofReal C * ∫⁻ w in Killed.survSet (b + A) 0 t.toNNReal,
            ENNReal.ofReal (f (b + w t.toNNReal)) ∂BouRabeeGwynne.realWienerLaw)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) (b t : ℝ)
    (x : Rd d) (ht : 0 ≤ t) :
    ∫⁻ ω in alive P W γ b t x, ENNReal.ofReal (Real.exp (γ * bandField P W t x ω - γ ^ 2 * t / 2)) *
        oscExp P W l V₀ t x ω ∂P ≤
      ENNReal.ofReal C * BouRabeeGwynne.realWienerLaw (Killed.survSet (b + A) 0 t.toNNReal) := by
  have h := hGS P W hW b t x (fun _ => 1) ht measurable_const (fun _ => one_pos) (fun _ _ => by simp)
  simp only [mul_one, ENNReal.ofReal_one, setLIntegral_one] at h
  exact h

section Level

variable [NeZero d] {ξ γ : ℝ} {D : DistRd d → ContMetric d}

/-- `M_n(b)` is a.e. measurable. -/
theorem aemeasurable_maxHt (hD : IsStrongExpMetric d ξ γ D) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) (b : ℝ) {m : ℕ} (hm : 0 < m) (a : Fin d → ℝ) (n : ℕ) :
    AEMeasurable (maxHt P W γ ξ b D m a n) P := by
  unfold maxHt
  exact AEMeasurable.iSup fun k => AEMeasurable.iSup fun _ =>
    (aemeasurable_treeHtInfM hD hW b hm a n k).const_mul _

/-- **The critical tilt sum** (graph node `MK:s6.2-shrinking#critical-tilt-sum`, MK l. 801–804, Y-units):
`E[M_n(b)^q] ≤ K e^{qξ} e^{−γb} C · P_{b+A}(τ₀ > n log m)`; the `m^{dn}` vertices cancel `e^{−d t_n}`. -/
theorem lintegral_maxHt_rpow_le (hD : IsStrongExpMetric d ξ γ D) (hξ : 0 < ξ) (hγ : 0 < γ)
    (hγd : γ ^ 2 = 2 * d) {m : ℕ} (hm : 2 ≤ m) {q K : ℝ} (hq : 0 < q) (hK : 0 ≤ K)
    (hKT : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ),
      IsWhiteNoise P W → ∀ (a : Fin d → ℝ) (b : ℝ), 0 ≤ b →
        ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtInfM P W γ b D m a 0 0 ω) ^ q ∂P ≤
          ENNReal.ofReal (K * Real.exp (-(γ * b))))
    {A C : ℝ}
    (hGS1 : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
      ∀ (b t : ℝ) (x : Rd d), 0 ≤ t →
        ∫⁻ ω in alive P W γ b t x, ENNReal.ofReal (Real.exp (γ * bandField P W t x ω - γ ^ 2 * t / 2)) *
            oscExp P W (2 * q * ξ) (treeOscBox d) t x ω ∂P ≤
          ENNReal.ofReal C * BouRabeeGwynne.realWienerLaw (Killed.survSet (b + A) 0 t.toNNReal))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) (b : ℝ)
    (a : Fin d → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∫⁻ ω, maxHt P W γ ξ b D m a n ω ^ q ∂P ≤
      ENNReal.ofReal (K * Real.exp (q * ξ)) * ENNReal.ofReal (Real.exp (-(γ * b))) * ENNReal.ofReal C *
        BouRabeeGwynne.realWienerLaw (Killed.survSet (b + A) 0 ((n : ℝ) * Real.log m).toNNReal) := by
  have hm0 : 0 < m := by omega
  have ht : 0 ≤ (n : ℝ) * Real.log m :=
    mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast hm0))
  set f : (Fin d → ℕ) → Ω → ℝ≥0∞ := fun k ω =>
    ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtInfM P W γ b D m a n k ω with hf
  have hpt : ∀ ω, maxHt P W γ ξ b D m a n ω ^ q ≤ ∑ k ∈ Scale.gen d m n, f k ω ^ q := by
    intro ω
    calc maxHt P W γ ξ b D m a n ω ^ q = (⨆ k : Scale.gen d m n, f k ω) ^ q := by
          congr 1
          exact iSup_subtype'
      _ ≤ ∑' k : Scale.gen d m n, f k ω ^ q := Moments.iSup_rpow_le_tsum (fun k : Scale.gen d m n => f k ω) hq
      _ = ∑ k ∈ Scale.gen d m n, f k ω ^ q := Finset.tsum_subtype (Scale.gen d m n) (fun k => f k ω ^ q)
  have hterm : ∀ k ∈ Scale.gen d m n, ∫⁻ ω, f k ω ^ q ∂P ≤
      (ENNReal.ofReal (K * Real.exp (q * ξ)) * ENNReal.ofReal (Real.exp (-(γ * b))) * ENNReal.ofReal C *
        BouRabeeGwynne.realWienerLaw (Killed.survSet (b + A) 0 ((n : ℝ) * Real.log m).toNNReal)) *
        ENNReal.ofReal (Real.exp (-(d * ((n : ℝ) * Real.log m)))) := by
    intro k _
    have hv := lintegral_vertex_le hD hξ hγ hm hq hK hKT hW b a hn k
    refine hv.trans ?_
    have hrw : ∫⁻ ω in alive P W γ b ((n : ℝ) * Real.log m) (WithLp.toLp 2 (Scale.subCorner a 1 m n k)),
        ENNReal.ofReal (Real.exp (-(γ * height P W γ b ((n : ℝ) * Real.log m)
          (WithLp.toLp 2 (Scale.subCorner a 1 m n k)) ω))) *
        oscExp P W (2 * q * ξ) (treeOscBox d) ((n : ℝ) * Real.log m) (WithLp.toLp 2 (Scale.subCorner a 1 m n k)) ω ∂P =
        ENNReal.ofReal (Real.exp (-(γ * b))) * ENNReal.ofReal (Real.exp (-(d * ((n : ℝ) * Real.log m)))) *
          ∫⁻ ω in alive P W γ b ((n : ℝ) * Real.log m) (WithLp.toLp 2 (Scale.subCorner a 1 m n k)),
            ENNReal.ofReal (Real.exp (γ * bandField P W ((n : ℝ) * Real.log m)
              (WithLp.toLp 2 (Scale.subCorner a 1 m n k)) ω - γ ^ 2 * ((n : ℝ) * Real.log m) / 2)) *
            oscExp P W (2 * q * ξ) (treeOscBox d) ((n : ℝ) * Real.log m)
              (WithLp.toLp 2 (Scale.subCorner a 1 m n k)) ω ∂P := by
      rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
      refine lintegral_congr fun ω => ?_
      rw [exp_neg_height_eq hγd, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      ring
    rw [hrw]
    calc ENNReal.ofReal (K * Real.exp (q * ξ)) * (ENNReal.ofReal (Real.exp (-(γ * b))) *
          ENNReal.ofReal (Real.exp (-(d * ((n : ℝ) * Real.log m)))) *
          ∫⁻ ω in alive P W γ b ((n : ℝ) * Real.log m) (WithLp.toLp 2 (Scale.subCorner a 1 m n k)),
            ENNReal.ofReal (Real.exp (γ * bandField P W ((n : ℝ) * Real.log m)
              (WithLp.toLp 2 (Scale.subCorner a 1 m n k)) ω - γ ^ 2 * ((n : ℝ) * Real.log m) / 2)) *
            oscExp P W (2 * q * ξ) (treeOscBox d) ((n : ℝ) * Real.log m)
              (WithLp.toLp 2 (Scale.subCorner a 1 m n k)) ω ∂P)
        ≤ ENNReal.ofReal (K * Real.exp (q * ξ)) * (ENNReal.ofReal (Real.exp (-(γ * b))) *
          ENNReal.ofReal (Real.exp (-(d * ((n : ℝ) * Real.log m)))) *
          (ENNReal.ofReal C * BouRabeeGwynne.realWienerLaw
            (Killed.survSet (b + A) 0 ((n : ℝ) * Real.log m).toNNReal))) := by
          gcongr
          exact hGS1 P W hW b _ _ ht
      _ = _ := by ring
  calc ∫⁻ ω, maxHt P W γ ξ b D m a n ω ^ q ∂P ≤ ∫⁻ ω, ∑ k ∈ Scale.gen d m n, f k ω ^ q ∂P := lintegral_mono hpt
    _ = ∑ k ∈ Scale.gen d m n, ∫⁻ ω, f k ω ^ q ∂P :=
        lintegral_finsetSum' _ fun k _ => ((aemeasurable_treeHtInfM hD hW b hm0 a n k).const_mul _).pow_const q
    _ ≤ ∑ k ∈ Scale.gen d m n, (ENNReal.ofReal (K * Real.exp (q * ξ)) * ENNReal.ofReal (Real.exp (-(γ * b))) *
          ENNReal.ofReal C *
          BouRabeeGwynne.realWienerLaw (Killed.survSet (b + A) 0 ((n : ℝ) * Real.log m).toNNReal)) *
          ENNReal.ofReal (Real.exp (-(d * ((n : ℝ) * Real.log m)))) := Finset.sum_le_sum hterm
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Scale.card_gen, mul_comm _ (ENNReal.ofReal _), ← mul_assoc,
          card_mul_exp_neg_eq_one hm0, one_mul]

end Level

/-! ## The survival bound -/

/-- **The survival bound** in node form (graph node `MK:s6.2-shrinking#survival-bound`, MK l. 804–805):
`P_{b+A}(τ₀ > n log m) ≤ C min{1, (b+1) n^{−1/2}}` for all `b ≥ 0`, `n ≥ 1`, with `C` depending only on `A`, `m`
(Y-units: rate-one Brownian motion). -/
theorem survival_bound {A : ℝ} (hA : 0 ≤ A) {m : ℕ} (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 0 ≤ b → ∀ n : ℕ, 1 ≤ n →
      BouRabeeGwynne.realWienerLaw (Killed.survSet (b + A) 0 ((n : ℝ) * Real.log m).toNNReal) ≤
        ENNReal.ofReal (C * min 1 ((b + 1) / Real.sqrt n)) := by
  have hlog : 0 < Real.log m := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  set c : ℝ := 2 * max 1 A / Real.sqrt (2 * Real.pi * Real.log m) with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨max 1 c, by positivity, fun b hb n hn => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have htpos : (0 : ℝ≥0) < ((n : ℝ) * Real.log m).toNNReal := Real.toNNReal_pos.2 (mul_pos hn' hlog)
  have hcoe : ((((n : ℝ) * Real.log m).toNNReal : ℝ≥0) : ℝ) = n * Real.log m :=
    Real.coe_toNNReal _ (mul_pos hn' hlog).le
  have h1 := realWienerLaw_survSet_le (by linarith : 0 ≤ b + A) htpos
  rw [hcoe] at h1
  rcases le_total 1 ((b + 1) / Real.sqrt n) with hle | hle
  · rw [min_eq_left hle, mul_one]
    calc _ ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  · rw [min_eq_right hle]
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
    have hsl : 0 < Real.sqrt (2 * Real.pi * Real.log m) := Real.sqrt_pos.2 (by positivity)
    have hs : Real.sqrt (2 * Real.pi * (n * Real.log m)) = Real.sqrt (2 * Real.pi * Real.log m) * Real.sqrt n := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      ring
    rw [hs]
    have hbA : b + A ≤ max 1 A * (b + 1) := by
      nlinarith [le_max_left 1 A, le_max_right 1 A, mul_nonneg (sub_nonneg.2 (le_max_left 1 A)) hb]
    calc 2 * (b + A) * (Real.sqrt (2 * Real.pi * Real.log m) * Real.sqrt n)⁻¹
        ≤ 2 * (max 1 A * (b + 1)) * (Real.sqrt (2 * Real.pi * Real.log m) * Real.sqrt n)⁻¹ := by
          gcongr
      _ = c * ((b + 1) / Real.sqrt n) := by
          rw [hc]
          field_simp
      _ ≤ max 1 c * ((b + 1) / Real.sqrt n) := by
          gcongr
          exact le_max_right _ _

/-- The survival probability at time `n log m` tends to zero. -/
theorem tendsto_survival {y : ℝ} (hy : 0 ≤ y) {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun n : ℕ => BouRabeeGwynne.realWienerLaw (Killed.survSet y 0 ((n : ℝ) * Real.log m).toNNReal))
      atTop (𝓝 0) := by
  have hlog : 0 < Real.log m := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hg : Tendsto (fun n : ℕ => 2 * y * (Real.sqrt (2 * Real.pi * ((n : ℝ) * Real.log m)))⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 2 * Real.pi * ((n : ℝ) * Real.log m)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_mul_const hlog).const_mul_atTop (by positivity)
    have h3 := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h1)).const_mul (2 * y)
    rw [mul_zero] at h3
    exact h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by rw [← ENNReal.ofReal_zero]; exact ENNReal.tendsto_ofReal hg) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have htpos : (0 : ℝ≥0) < ((n : ℝ) * Real.log m).toNNReal := Real.toNNReal_pos.2 (mul_pos hn' hlog)
  have h1 := realWienerLaw_survSet_le hy htpos
  rwa [Real.coe_toNNReal _ (mul_pos hn' hlog).le] at h1

section Heights

variable [NeZero d] {ξ γ : ℝ} {D : DistRd d → ContMetric d}

/-- The moments `E[M_n(b)^q]` tend to zero. -/
theorem tendsto_lintegral_maxHt_rpow (hD : IsStrongExpMetric d ξ γ D) (hξ : 0 < ξ) (hγ : 0 < γ)
    (hγd : γ ^ 2 = 2 * d) {m : ℕ} (hm : 2 ≤ m) {q K : ℝ} (hq : 0 < q) (hK : 0 ≤ K)
    (hKT : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ),
      IsWhiteNoise P W → ∀ (a : Fin d → ℝ) (b : ℝ), 0 ≤ b →
        ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtInfM P W γ b D m a 0 0 ω) ^ q ∂P ≤
          ENNReal.ofReal (K * Real.exp (-(γ * b))))
    {A C : ℝ} (hA : 0 ≤ A)
    (hGS1 : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
      ∀ (b t : ℝ) (x : Rd d), 0 ≤ t →
        ∫⁻ ω in alive P W γ b t x, ENNReal.ofReal (Real.exp (γ * bandField P W t x ω - γ ^ 2 * t / 2)) *
            oscExp P W (2 * q * ξ) (treeOscBox d) t x ω ∂P ≤
          ENNReal.ofReal C * BouRabeeGwynne.realWienerLaw (Killed.survSet (b + A) 0 t.toNNReal))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) {b : ℝ}
    (hb : 0 ≤ b) (a : Fin d → ℝ) :
    Tendsto (fun n => ∫⁻ ω, maxHt P W γ ξ b D m a n ω ^ q ∂P) atTop (𝓝 0) := by
  have hE : ENNReal.ofReal (K * Real.exp (q * ξ)) * ENNReal.ofReal (Real.exp (-(γ * b))) * ENNReal.ofReal C ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hlim := ENNReal.Tendsto.const_mul (tendsto_survival (by linarith : 0 ≤ b + A) hm) (Or.inr hE)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact lintegral_maxHt_rpow_le hD hξ hγ hγd hm hq hK hKT hGS1 hW b a hn

/-- **Heights to zero** (graph node `MK:s6.2-shrinking#heights-to-zero`, MK l. 805–806): `M_n(b) ↓ 0` almost
surely. -/
theorem ae_tendsto_maxHt (hD : IsStrongExpMetric d ξ γ D) (hξ : 0 < ξ) (hγ : 0 < γ)
    (hγd : γ ^ 2 = 2 * d) {m : ℕ} (hm : 2 ≤ m) {q K : ℝ} (hq : 0 < q) (hK : 0 ≤ K)
    (hKT : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ),
      IsWhiteNoise P W → ∀ (a : Fin d → ℝ) (b : ℝ), 0 ≤ b →
        ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtInfM P W γ b D m a 0 0 ω) ^ q ∂P ≤
          ENNReal.ofReal (K * Real.exp (-(γ * b))))
    {A C : ℝ} (hA : 0 ≤ A)
    (hGS1 : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
      ∀ (b t : ℝ) (x : Rd d), 0 ≤ t →
        ∫⁻ ω in alive P W γ b t x, ENNReal.ofReal (Real.exp (γ * bandField P W t x ω - γ ^ 2 * t / 2)) *
            oscExp P W (2 * q * ξ) (treeOscBox d) t x ω ∂P ≤
          ENNReal.ofReal C * BouRabeeGwynne.realWienerLaw (Killed.survSet (b + A) 0 t.toNNReal))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) {b : ℝ}
    (hb : 0 ≤ b) (a : Fin d → ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => maxHt P W γ ξ b D m a n ω) atTop (𝓝 0) :=
  ae_tendsto_zero_of_antitone hq (fun n => aemeasurable_maxHt hD hW b (by omega) a n)
    (fun ω => antitone_maxHt P W γ ξ b D m a (by omega) ω)
    (tendsto_lintegral_maxHt_rpow hD hξ hγ hγd hm hq hK hKT hA hGS1 hW hb a)

/-- **The shrinking on the unit cube** (graph node `MK:s6.2-shrinking`, every `m ≥ 2`), given the barrier event
`⋃_b E_b(cube a 1)` almost surely: `max_{level-n} diam(C_v; D^{3C_v}) → 0` a.s. -/
theorem ae_tendsto_iSup_cubeDiam_of_barrier (hD : IsStrongExpMetric d ξ γ D) (hξ : 0 < ξ) (hγ : 0 < γ)
    (hγd : γ ^ 2 = 2 * d) {m : ℕ} (hm : 2 ≤ m) {q K : ℝ} (hq : 0 < q) (hK : 0 ≤ K)
    (hKT : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ),
      IsWhiteNoise P W → ∀ (a : Fin d → ℝ) (b : ℝ), 0 ≤ b →
        ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtInfM P W γ b D m a 0 0 ω) ^ q ∂P ≤
          ENNReal.ofReal (K * Real.exp (-(γ * b))))
    {A C : ℝ} (hA : 0 ≤ A)
    (hGS1 : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
      ∀ (b t : ℝ) (x : Rd d), 0 ≤ t →
        ∫⁻ ω in alive P W γ b t x, ENNReal.ofReal (Real.exp (γ * bandField P W t x ω - γ ^ 2 * t / 2)) *
            oscExp P W (2 * q * ξ) (treeOscBox d) t x ω ∂P ≤
          ENNReal.ofReal C * BouRabeeGwynne.realWienerLaw (Killed.survSet (b + A) 0 t.toNNReal))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) (a : Fin d → ℝ)
    (hbar : ∀ᵐ ω ∂P, ω ∈ ⋃ b : ℕ, MinkowskiContent.Chaos.barrier P W γ b (cube a 1)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => ⨆ k ∈ Scale.gen d m n,
      Scale.cubeDiam (D (fieldX P W ω)) (Scale.subCorner a 1 m n k) (1 / (m : ℝ) ^ n)) atTop (𝓝 0) := by
  have hM : ∀ᵐ ω ∂P, ∀ j : ℕ, Tendsto (fun n => maxHt P W γ ξ j D m a n ω) atTop (𝓝 0) :=
    ae_all_iff.2 fun j => ae_tendsto_maxHt hD hξ hγ hγd hm hq hK hKT hA hGS1 hW (Nat.cast_nonneg j) a
  filter_upwards [hM, hbar, Field.ae_isLength_fieldX hD hW] with ω hMω hbω hL
  obtain ⟨j, hj⟩ := mem_iUnion.1 hbω
  have hlim := ENNReal.Tendsto.const_mul (hMω j)
    (Or.inr (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) :
      (0 : ℝ≥0∞) ≠ 0 ∨ 2 * ENNReal.ofReal (Real.exp (ξ * j)) ≠ ⊤)
  rw [mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => zero_le)
    (fun n => iSup_cubeDiam_le_maxHt P W γ ξ j D m a hm hL hj n)

end Heights

section Moment

variable [NeZero d] {ξ γ : ℝ} {D : DistRd d → ContMetric d}

/-- **Skeletons to cubes, moment clause** (graph node `MK:s6.2-skeletons-to-cubes`, Y-units): for `C = cube a 1`,
`E[diam(C; D^{3C})^q 1_{E_b}] ≤ 2^q e^{qξb} · K e^{−γb}`, from the pathwise `diam ≤ 2 T_∞` on `E_b` and KTH-1's
root bound. -/
theorem lintegral_indicator_cubeDiam_rpow_le (hD : IsStrongExpMetric d ξ γ D) {m : ℕ} (hm : 2 ≤ m) {q K : ℝ}
    (hq : 0 < q)
    (hKT : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ),
      IsWhiteNoise P W → ∀ (a : Fin d → ℝ) (b : ℝ), 0 ≤ b →
        ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtInfM P W γ b D m a 0 0 ω) ^ q ∂P ≤
          ENNReal.ofReal (K * Real.exp (-(γ * b))))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) (a : Fin d → ℝ)
    {b : ℝ} (hb : 0 ≤ b) :
    ∫⁻ ω, (MinkowskiContent.Chaos.barrier P W γ b (cube a 1)).indicator
        (fun ω => Scale.cubeDiam (D (fieldX P W ω)) a 1 ^ q) ω ∂P ≤
      ENNReal.ofReal (2 ^ q * Real.exp (q * ξ * b)) * ENNReal.ofReal (K * Real.exp (-(γ * b))) := by
  have hcorner : Scale.subCorner a 1 m 0 0 = a := by funext i; simp [Scale.subCorner]
  have hside : (1 : ℝ) / (m : ℝ) ^ 0 = 1 := by simp
  have h0 : (0 : Fin d → ℕ) ∈ Scale.gen d m 0 := Scale.mem_gen.2 fun i => by simp
  have hc : ENNReal.ofReal (2 ^ q * Real.exp (q * ξ * b)) * ENNReal.ofReal (Real.exp (-(ξ * b))) ^ q =
      (2 : ℝ≥0∞) ^ q := by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq.le, ← Real.exp_mul,
      ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add,
      show q * ξ * b + -(ξ * b) * q = 0 by ring, Real.exp_zero, mul_one,
      ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) hq.le, ENNReal.ofReal_ofNat]
  calc ∫⁻ ω, (MinkowskiContent.Chaos.barrier P W γ b (cube a 1)).indicator
        (fun ω => Scale.cubeDiam (D (fieldX P W ω)) a 1 ^ q) ω ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (2 ^ q * Real.exp (q * ξ * b)) *
          (ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtInfM P W γ b D m a 0 0 ω) ^ q ∂P := by
        refine lintegral_mono_ae ((Field.ae_isLength_fieldX hD hW).mono fun ω hL => ?_)
        by_cases hω : ω ∈ MinkowskiContent.Chaos.barrier P W γ b (cube a 1)
        · rw [indicator_of_mem hω]
          have h := cubeDiam_le_treeHtInfM P W γ b D m a hm hL hω h0
          rw [hcorner, hside] at h
          calc Scale.cubeDiam (D (fieldX P W ω)) a 1 ^ q ≤ (2 * treeHtInfM P W γ b D m a 0 0 ω) ^ q :=
                ENNReal.rpow_le_rpow h hq.le
            _ = (2 : ℝ≥0∞) ^ q * treeHtInfM P W γ b D m a 0 0 ω ^ q := ENNReal.mul_rpow_of_nonneg _ _ hq.le
            _ = _ := by
                rw [← hc, mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hq.le]
        · rw [indicator_of_notMem hω]
          exact zero_le
    _ = ENNReal.ofReal (2 ^ q * Real.exp (q * ξ * b)) *
          ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtInfM P W γ b D m a 0 0 ω) ^ q ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
        gcongr
        exact hKT P W hW a b hb

end Moment

/-! ## The cube carrier (deterministic) -/

/-- **The cube carrier** (graph node `MK:s6.2-m-adic#cube-carrier`, SIMPLER route): if the dyadic descendants of every
integer-cornered unit cube shrink (one sample), then the `m`-adic descendants of every cube `cube a s`, `s > 0`, shrink.
Deterministic, from `MinkowskiContent.Scale.shrink_of_roots`; no scaling or Weyl bridge is needed. -/
theorem tendsto_iSup_desc_of_roots {D : ContMetric d}
    (hroots : ∀ z : Fin d → ℤ, Tendsto (fun n : ℕ => ⨆ k ∈ Scale.gen d 2 n,
      Scale.cubeDiam D (Scale.subCorner (fun i => (z i : ℝ)) 1 2 n k) (1 / ((2 : ℕ) : ℝ) ^ n)) atTop (𝓝 0))
    (a : Fin d → ℝ) {s : ℝ} (hs : 0 < s) {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun n => ⨆ κ : Boundary.descIdx d m n, diamIn D
      (tripleCube (Boundary.descCorner a s m n κ) (s / m ^ n))
      (cube (Boundary.descCorner a s m n κ) (s / m ^ n))) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ ε := by
    rcases eq_or_ne ε ⊤ with h | h
    · exact ⟨1, one_pos, h ▸ le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' h, (ENNReal.ofReal_toReal h).le⟩
  obtain ⟨r₀, hr₀, hsh⟩ := Scale.shrink_of_roots hroots (Scale.isCompact_cube a s).isBounded hη
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hlim : Tendsto (fun n : ℕ => s / (m : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hm1)
  filter_upwards [hlim.eventually (gt_mem_nhds hr₀)] with n hn
  refine iSup_le fun κ => ?_
  have hκ : (κ : Fin d → ℕ) ∈ Scale.gen d m n := κ.2
  have hpos : 0 < s / (m : ℝ) ^ n := div_pos hs (pow_pos (by linarith) n)
  exact (hsh _ _ hpos hn.le (Scale.subcube_subset (a := a) hs.le hκ)).trans hηε

/-! ## Assembly, conditional on BAR, KTH-1 and OT (plan rule D-6)

The hypotheses `hBAR`, `hKTH1`, `hOT` below are the plan headlines of BAR (`CriticalCase.Chaos.prob_barrier_compl_le`),
KTH-1 (`CriticalCase.MK.Crit.lintegral_treeHtInfM_rpow_le`) and OT (`CriticalCase.MK.Gauss.lintegral_exp_sup_killed_le`),
copied verbatim as `Prop`-valued binders. GS enters only through its proved conditional lemma
`lintegral_oscTilt_killed_le_of` (fed with `hOT`); KC-A is not used. -/

set_option linter.unusedVariables false in
/-- The barrier event `⋃_b E_b(K)` holds almost surely (`eq6.4`, from BAR's headline). -/
theorem ae_mem_iUnion_barrier_of
    (hBAR : ∀ {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {K : Set (Rd d)} (hK : IsCompact K),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
        ∀ b : ℝ, 0 ≤ b → P (MinkowskiContent.Chaos.barrier P W γ b K)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-(γ * b))))
    {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {K : Set (Rd d)} (hK : IsCompact K) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) :
    ∀ᵐ ω ∂P, ω ∈ ⋃ b : ℕ, MinkowskiContent.Chaos.barrier P W γ b K := by
  obtain ⟨C, -, hC⟩ := hBAR hγ hγd hK
  exact mem_ae_iff.2 (CriticalCase.Chaos.measure_compl_iUnion_barrier_of_tail hγ (hC P W hW))

set_option linter.unusedVariables false in
/-- **The `m`-adic shrinking of the unit cube** (graph nodes `MK:s6.2-shrinking` and `MK:s6.2-m-adic`, every corner
`a` and every `m ≥ 2`): almost surely `max_{level-n} diam(C_v; D^{3C_v}) → 0`. Conditional on BAR, KTH-1, OT. -/
theorem ae_tendsto_iSup_cubeDiam_of
    (hBAR : ∀ {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {K : Set (Rd d)} (hK : IsCompact K),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
        ∀ b : ℝ, 0 ≤ b → P (MinkowskiContent.Chaos.barrier P W γ b K)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-(γ * b))))
    (hKTH1 : ∀ [NeZero d] (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
      (hξ : 0 < ξ) {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ γ D) {m : ℕ} (hm : 2 ≤ m),
      ∃ q K : ℝ, γ / ξ < q ∧ 0 ≤ K ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ),
        IsWhiteNoise P W → ∀ (a : Fin d → ℝ) (b : ℝ), 0 ≤ b →
          ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtInfM P W γ b D m a 0 0 ω) ^ q ∂P ≤
            ENNReal.ofReal (K * Real.exp (-(γ * b))))
    (hOT : ∀ (k : ℕ) (V : Fin k → Set (Rd d)) (hV : ∀ i, IsCompact (V i)) (σ μd Cc M₀ : ℝ)
      (hσ : 0 < σ) {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c),
      ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Bm : ℝ≥0 → Ω → ℝ) (G : Fin k → Rd d → Ω → ℝ) (m : Fin k → Rd d → ℝ) (z₀ : Fin k → Rd d) (f : ℝ → ℝ)
        (a : ℝ) (T : ℝ≥0), 0 ≤ a → 0 < T → IsBrownianReal Bm P →
        IsGaussianProcess (fun (i : ℝ≥0 ⊕ (Fin k × Rd d)) ω => Sum.elim (fun t => Bm t ω) (fun p => G p.1 p.2 ω) i) P →
        (∀ i z, ∫ ω, G i z ω ∂P = 0) → (∀ i ω, ContinuousOn (fun z => G i z ω) (V i)) → (∀ i, z₀ i ∈ V i) →
        (∀ i z w, z ∈ V i → w ∈ V i → ∫ ω, (G i z ω - G i w ω) ^ 2 ∂P ≤ Cc * dist z w ^ 2) →
        (∀ i z w (t : ℝ≥0), z ∈ V i → w ∈ V i → t ≤ T → |∫ ω, Bm t ω * (G i z ω - G i w ω) ∂P| ≤ Cc * dist z w) →
        (∀ i, ∫ ω, G i (z₀ i) ω ^ 2 ∂P ≤ Cc) → (∀ i (t : ℝ≥0), t ≤ T → |∫ ω, Bm t ω * G i (z₀ i) ω ∂P| ≤ Cc) →
        (∀ i z, z ∈ V i → |m i z| ≤ M₀) → (∀ y, 0 < f y) →
        (∀ y y', |Real.log (f y) - Real.log (f y')| ≤ c * |y - y'|) →
        ∫⁻ ω, {ω | ∀ t ≤ T, 0 ≤ a + σ * Bm t ω + μd * t}.indicator
            (fun ω => (∏ i, ⨆ z ∈ V i, ENNReal.ofReal (Real.exp (lam * |G i z ω + m i z|))) *
              ENNReal.ofReal (f (a + σ * Bm T ω + μd * T))) ω ∂P ≤
          ENNReal.ofReal C * ∫⁻ ω, {ω | ∀ t ≤ T, -A ≤ a + σ * Bm t ω + μd * t}.indicator
            (fun ω => ENNReal.ofReal (f (a + σ * Bm T ω + μd * T))) ω ∂P)
    [NeZero d] (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ γ D) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) {m : ℕ} (hm : 2 ≤ m) (a : Fin d → ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => ⨆ k ∈ Scale.gen d m n,
      Scale.cubeDiam (D (fieldX P W ω)) (Scale.subCorner a 1 m n k) (1 / (m : ℝ) ^ n)) atTop (𝓝 0) := by
  obtain ⟨q, K, hqγ, hK, hKT⟩ := hKTH1 hd hγ hγd hξ hD hm
  have hq : 0 < q := (div_pos hγ hξ).trans hqγ
  obtain ⟨A, C, hA, -, hcl⟩ := lintegral_oscTilt_killed_le_of hOT hγ (isBounded_treeOscBox (d := d))
    (by positivity : (0 : ℝ) ≤ 2 * q * ξ) le_rfl
  exact ae_tendsto_iSup_cubeDiam_of_barrier hD hξ hγ hγd hm hq hK hKT hA
    (fun P W hW b t x ht => gs_one hcl hW b t x ht) hW a
    (ae_mem_iUnion_barrier_of hBAR hγ hγd (Scale.isCompact_cube a 1) hW)

end Shrink

set_option linter.unusedVariables false in
/-- **KTH-2, conditional** (plan rule D-6): MK-A's `ShrinkAt` at `γ = √(2d)`, given the plan headlines of BAR, KTH-1
and OT. The headline `shrinkAt_crit` is `shrinkAt_crit_of prob_barrier_compl_le lintegral_treeHtInfM_rpow_le
lintegral_exp_sup_killed_le hd hγ hγd hξ hD hW` once those land. -/
theorem shrinkAt_crit_of
    (hBAR : ∀ {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {K : Set (Rd d)} (hK : IsCompact K),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
        ∀ b : ℝ, 0 ≤ b → P (MinkowskiContent.Chaos.barrier P W γ b K)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-(γ * b))))
    (hKTH1 : ∀ [NeZero d] (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
      (hξ : 0 < ξ) {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ γ D) {m : ℕ} (hm : 2 ≤ m),
      ∃ q K : ℝ, γ / ξ < q ∧ 0 ≤ K ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ),
        IsWhiteNoise P W → ∀ (a : Fin d → ℝ) (b : ℝ), 0 ≤ b →
          ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtInfM P W γ b D m a 0 0 ω) ^ q ∂P ≤
            ENNReal.ofReal (K * Real.exp (-(γ * b))))
    (hOT : ∀ (k : ℕ) (V : Fin k → Set (Rd d)) (hV : ∀ i, IsCompact (V i)) (σ μd Cc M₀ : ℝ)
      (hσ : 0 < σ) {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c),
      ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Bm : ℝ≥0 → Ω → ℝ) (G : Fin k → Rd d → Ω → ℝ) (m : Fin k → Rd d → ℝ) (z₀ : Fin k → Rd d) (f : ℝ → ℝ)
        (a : ℝ) (T : ℝ≥0), 0 ≤ a → 0 < T → IsBrownianReal Bm P →
        IsGaussianProcess (fun (i : ℝ≥0 ⊕ (Fin k × Rd d)) ω => Sum.elim (fun t => Bm t ω) (fun p => G p.1 p.2 ω) i) P →
        (∀ i z, ∫ ω, G i z ω ∂P = 0) → (∀ i ω, ContinuousOn (fun z => G i z ω) (V i)) → (∀ i, z₀ i ∈ V i) →
        (∀ i z w, z ∈ V i → w ∈ V i → ∫ ω, (G i z ω - G i w ω) ^ 2 ∂P ≤ Cc * dist z w ^ 2) →
        (∀ i z w (t : ℝ≥0), z ∈ V i → w ∈ V i → t ≤ T → |∫ ω, Bm t ω * (G i z ω - G i w ω) ∂P| ≤ Cc * dist z w) →
        (∀ i, ∫ ω, G i (z₀ i) ω ^ 2 ∂P ≤ Cc) → (∀ i (t : ℝ≥0), t ≤ T → |∫ ω, Bm t ω * G i (z₀ i) ω ∂P| ≤ Cc) →
        (∀ i z, z ∈ V i → |m i z| ≤ M₀) → (∀ y, 0 < f y) →
        (∀ y y', |Real.log (f y) - Real.log (f y')| ≤ c * |y - y'|) →
        ∫⁻ ω, {ω | ∀ t ≤ T, 0 ≤ a + σ * Bm t ω + μd * t}.indicator
            (fun ω => (∏ i, ⨆ z ∈ V i, ENNReal.ofReal (Real.exp (lam * |G i z ω + m i z|))) *
              ENNReal.ofReal (f (a + σ * Bm T ω + μd * T))) ω ∂P ≤
          ENNReal.ofReal C * ∫⁻ ω, {ω | ∀ t ≤ T, -A ≤ a + σ * Bm t ω + μd * t}.indicator
            (fun ω => ENNReal.ofReal (f (a + σ * Bm T ω + μd * T))) ω ∂P)
    [NeZero d] (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ γ D) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) : ShrinkAt P W D := by
  intro a s hs _ m hm
  have hroots : ∀ᵐ ω ∂P, ∀ z : Fin d → ℤ, Tendsto (fun n : ℕ => ⨆ k ∈ Scale.gen d 2 n,
      Scale.cubeDiam (D (fieldX P W ω)) (Scale.subCorner (fun i => (z i : ℝ)) 1 2 n k)
        (1 / ((2 : ℕ) : ℝ) ^ n)) atTop (𝓝 0) :=
    ae_all_iff.2 fun z => Shrink.ae_tendsto_iSup_cubeDiam_of hBAR hKTH1 hOT hd hγ hγd hξ hD hW le_rfl _
  filter_upwards [hroots] with ω hω
  exact Shrink.tendsto_iSup_desc_of_roots hω a hs hm

end CriticalCase.MK.Crit
