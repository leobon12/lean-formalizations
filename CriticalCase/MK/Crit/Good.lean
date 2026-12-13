import CriticalCase.MK.Crit.Defs
import MinkowskiContent.Field.Filtration
import MinkowskiContent.Field.MetricScaling
import MinkowskiContent.Cube.Scaling
import MinkowskiContent.Toll.Defs
import MinkowskiContent.Coarse.Joint

/-!
# KTH-1, part 1: good vertices (6.5) and their measurability (packet P-MK-KTH-1)

Source: MK §6.2, l. 720–731 (`source/minkowski-content-2026-11-24.txt`); blueprint `blueprint/MK-B.md` §3.4 ("Facts");
graph node `MK:eq6.5`. Everything is m-adic (decision A8): the vertex `(n, k)` of `cube a 1` has corner
`Scale.subCorner a 1 m n k`, side `1/m^n` and time `t_n = n log m`; goodness is `goodM P W γ b m a n k` (PAR's
`CriticalCase.MK.Crit.Defs`, Y-units, strict).

* `measurableSet_forall_pos_of_isCompact`: positivity of a Carathéodory function over a compact set is a countable
  condition (dense subset, continuity).
* `goodM_zero`: the root is good; `goodM_succ_subset`: goodness is hereditary.
* `goodM_subset_alive` (**(6.5)**): for `n ≥ 1`, a good vertex keeps its corner alive up to time `t_n`.
* `measurableSet_goodM_of`: `goodM` is measurable for every σ-algebra for which the heights up to `t_n` are measurable;
  in particular `measurableSet_goodM_filt` (`𝓕_{t_n}`-measurable) and `measurableSet_goodM`.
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

/-! ## Positivity over a compact set is a countable condition -/

section Generic

variable {Ω : Type*}

/-- **Positivity over a compact set is measurable**: if `g p` is `m`-measurable for every `p ∈ K` and `p ↦ g p ω` is
continuous, then `{ω | ∀ p ∈ K, 0 < g p ω}` is `m`-measurable (minimum on the compact `K`, a countable dense subset). -/
theorem measurableSet_forall_pos_of_isCompact {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [TopologicalSpace.PseudoMetrizableSpace X] {m : MeasurableSpace Ω} {g : X → Ω → ℝ} {K : Set X}
    (hK : IsCompact K) (hgm : ∀ p ∈ K, Measurable[m] (g p)) (hgc : ∀ ω, Continuous fun p => g p ω) :
    MeasurableSet[m] {ω | ∀ p ∈ K, 0 < g p ω} := by
  obtain ⟨T, hTK, hTc, hKT⟩ := (TopologicalSpace.IsSeparable.of_separableSpace K).exists_countable_dense_subset
  have e : {ω | ∀ p ∈ K, 0 < g p ω} = ⋃ n : ℕ, ⋂ p ∈ T, {ω | 1 / ((n : ℝ) + 1) ≤ g p ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · intro h
      rcases K.eq_empty_or_nonempty with hKe | hKne
      · refine ⟨0, fun p hp => ?_⟩
        exact absurd (hTK hp) (by rw [hKe]; exact notMem_empty p)
      obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hKne (hgc ω).continuousOn
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (h p₀ hp₀)
      exact ⟨n, fun p hp => hn.le.trans (hmin (hTK hp))⟩
    · rintro ⟨n, hn⟩ p hp
      have hcl : IsClosed {p : X | 1 / ((n : ℝ) + 1) ≤ g p ω} := isClosed_le continuous_const (hgc ω)
      have hsub : closure T ⊆ {p : X | 1 / ((n : ℝ) + 1) ≤ g p ω} :=
        hcl.closure_subset_iff.2 fun p hp => hn p hp
      exact lt_of_lt_of_le (by positivity) (hsub (hKT hp))
  rw [e]
  refine MeasurableSet.iUnion fun n => MeasurableSet.biInter hTc fun p hp => ?_
  exact measurableSet_le measurable_const (hgm p (hTK hp))

end Generic

/-! ## Good vertices -/

section GoodM

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {γ b : ℝ} {m : ℕ}

/-- **The root is good.** -/
theorem goodM_zero (P : Measure Ω) (W : WN d → Ω → ℝ) (γ b : ℝ) (m : ℕ) (a : Fin d → ℝ) (k : Fin d → ℕ) :
    goodM P W γ b m a 0 k = univ := by
  ext ω
  simp only [goodM, mem_ofPred_eq, mem_univ, iff_true]
  intro j hj hj0
  omega

/-- `goodM` as an intersection over the levels of compact positivity conditions. -/
theorem goodM_eq_iInter (P : Measure Ω) (W : WN d → Ω → ℝ) (γ b : ℝ) (m : ℕ) (a : Fin d → ℝ) (n : ℕ)
    (k : Fin d → ℕ) :
    goodM P W γ b m a n k = ⋂ (j : ℕ) (_ : 1 ≤ j ∧ j ≤ n),
      {ω | ∀ p ∈ Icc (((j : ℝ) - 1) * Real.log m) ((j : ℝ) * Real.log m) ×ˢ
        cube (Scale.subCorner a 1 m j (fun i => k i / m ^ (n - j))) (1 / (m : ℝ) ^ j),
        0 < height P W γ b p.1 p.2 ω} := by
  ext ω
  simp only [goodM, mem_ofPred_eq, mem_iInter, mem_prod, and_imp, Prod.forall]
  constructor
  · intro h j hj1 hjn t z ht hz
    exact h j hj1 hjn z hz t ht
  · intro h j hj1 hjn z hz t ht
    exact h j hj1 hjn t z ht hz

/-- Goodness is monotone in the barrier. -/
theorem goodM_mono_barrier {b b' : ℝ} (hbb : b ≤ b') (a : Fin d → ℝ) (n : ℕ) (k : Fin d → ℕ) :
    goodM P W γ b m a n k ⊆ goodM P W γ b' m a n k := by
  intro ω hω j hj1 hjn z hz t ht
  have := hω j hj1 hjn z hz t ht
  simp only [height] at this ⊢
  linarith

/-- Nat-division bookkeeping for the parent: `(m k + e) / m^(n+1-j) = k / m^(n-j)` for `e < m`, `j ≤ n`. -/
theorem div_parent {m : ℕ} (hm : 0 < m) {k e n j : ℕ} (he : e < m) (hjn : j ≤ n) :
    (m * k + e) / m ^ (n + 1 - j) = k / m ^ (n - j) := by
  have h1 : n + 1 - j = (n - j) + 1 := by omega
  rw [h1, pow_succ', ← Nat.div_div_eq_div_mul]
  congr 1
  rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt he, zero_add]

/-- **Goodness is hereditary**: a child of a good vertex can only be good if its parent is. -/
theorem goodM_succ_subset (hm : 0 < m) (a : Fin d → ℝ) (n : ℕ) (k : Fin d → ℕ) (e : Fin d → Fin m) :
    goodM P W γ b m a (n + 1) (fun i => m * k i + e i) ⊆ goodM P W γ b m a n k := by
  intro ω hω j hj1 hjn z hz t ht
  have hidx : (fun i => (m * k i + (e i : ℕ)) / m ^ (n + 1 - j)) = fun i => k i / m ^ (n - j) := by
    funext i
    exact div_parent hm (e i).2 hjn
  have := hω j hj1 (by omega)
  simp only [hidx] at this
  exact this z hz t ht

/-- The corner of `cube (subCorner a 1 m n k) (1/m^n)` lies in the ancestral cube at level `j ≤ n`. -/
theorem corner_mem_ancestor (hm : 0 < m) (a : Fin d → ℝ) {n j : ℕ} (hjn : j ≤ n) (k : Fin d → ℕ) :
    (WithLp.toLp 2 (Scale.subCorner a 1 m n k) : Rd d) ∈
      cube (Scale.subCorner a 1 m j (fun i => k i / m ^ (n - j))) (1 / (m : ℝ) ^ j) := by
  intro i
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hpow : (m : ℝ) ^ n = (m : ℝ) ^ j * (m : ℝ) ^ (n - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hjn]
  set q := k i / m ^ (n - j) with hq
  have hdiv := Nat.div_add_mod (k i) (m ^ (n - j))
  have hmod := Nat.mod_lt (k i) (pow_pos hm (n - j))
  have hk : (k i : ℝ) = (m : ℝ) ^ (n - j) * q + (k i % m ^ (n - j) : ℕ) := by
    rw [hq]; exact_mod_cast hdiv.symm
  have hmodr : ((k i % m ^ (n - j) : ℕ) : ℝ) + 1 ≤ (m : ℝ) ^ (n - j) := by
    exact_mod_cast hmod
  have hmodr0 : (0 : ℝ) ≤ ((k i % m ^ (n - j) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hpj : (0 : ℝ) < (m : ℝ) ^ j := pow_pos hm' j
  have hpnj : (0 : ℝ) < (m : ℝ) ^ (n - j) := pow_pos hm' (n - j)
  simp only [Scale.subCorner]
  rw [hpow, hk]
  constructor
  · have : 1 / (m : ℝ) ^ j * (q : ℝ) ≤ 1 / ((m : ℝ) ^ j * (m : ℝ) ^ (n - j)) *
        ((m : ℝ) ^ (n - j) * q + (k i % m ^ (n - j) : ℕ)) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hpj (by positivity)]
      nlinarith
    linarith
  · have : 1 / ((m : ℝ) ^ j * (m : ℝ) ^ (n - j)) * ((m : ℝ) ^ (n - j) * q + (k i % m ^ (n - j) : ℕ)) ≤
        1 / (m : ℝ) ^ j * (q : ℝ) + 1 / (m : ℝ) ^ j := by
      rw [← mul_add_one, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hpj]
      nlinarith
    linarith

/-- **(6.5)**: for `n ≥ 1`, a good vertex keeps its corner `c_{n,k}` alive up to time `t_n = n log m`. -/
theorem goodM_subset_alive (hm : 1 < m) (a : Fin d → ℝ) {n : ℕ} (hn : 1 ≤ n) (k : Fin d → ℕ) :
    goodM P W γ b m a n k ⊆
      alive P W γ b ((n : ℝ) * Real.log m) (WithLp.toLp 2 (Scale.subCorner a 1 m n k)) := by
  intro ω hω u hu
  have hlog : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  -- the level `j` with `u ∈ [t_{j-1}, t_j]`
  set j : ℕ := max 1 ⌈u / Real.log m⌉₊ with hjdef
  have hj1 : 1 ≤ j := le_max_left _ _
  have hu0 : 0 ≤ u := hu.1
  have hun : u ≤ (n : ℝ) * Real.log m := hu.2
  have hceil : ⌈u / Real.log m⌉₊ ≤ n := by
    rw [Nat.ceil_le, div_le_iff₀ hlog]; exact hun
  have hjn : j ≤ n := max_le hn hceil
  refine hω j hj1 hjn _ (corner_mem_ancestor (by omega) a hjn k) u ⟨?_, ?_⟩
  · -- `(j - 1) log m ≤ u`
    rcases le_total ⌈u / Real.log m⌉₊ 1 with h | h
    · have : j = 1 := by rw [hjdef]; exact max_eq_left h
      rw [this]; simp only [Nat.cast_one, sub_self, zero_mul]; exact hu0
    · have hj : j = ⌈u / Real.log m⌉₊ := by rw [hjdef]; exact max_eq_right h
      have h2 : (⌈u / Real.log m⌉₊ : ℝ) < u / Real.log m + 1 := Nat.ceil_lt_add_one (div_nonneg hu0 hlog.le)
      rw [hj]
      have : ((⌈u / Real.log m⌉₊ : ℝ) - 1) < u / Real.log m := by linarith
      rw [lt_div_iff₀ hlog] at this
      exact this.le
  · -- `u ≤ j log m`
    have h1 : u / Real.log m ≤ (⌈u / Real.log m⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈u / Real.log m⌉₊ : ℝ) ≤ (j : ℝ) := by exact_mod_cast le_max_right _ _
    rw [div_le_iff₀ hlog] at h1
    nlinarith

end GoodM

section GoodOf

-- the sub-σ-algebra `m'` is bound before the ambient instance, so that instance resolution picks the ambient one
variable {Ω : Type*} {m' : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
  {γ b : ℝ} {m : ℕ}

/-- **Measurability of goodness** for any σ-algebra `m'` for which the heights on the relevant space–time boxes are
measurable. -/
theorem measurableSet_goodM_of (a : Fin d → ℝ) (n : ℕ) (k : Fin d → ℕ)
    (h : ∀ (j : ℕ), 1 ≤ j → j ≤ n → ∀ t : ℝ, t ≤ (j : ℝ) * Real.log m → ∀ z : Rd d,
      Measurable[m'] (height P W γ b t z)) :
    MeasurableSet[m'] (goodM P W γ b m a n k) := by
  rw [goodM_eq_iInter]
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj => ?_
  refine measurableSet_forall_pos_of_isCompact (g := fun p : ℝ × Rd d => height P W γ b p.1 p.2)
    (isCompact_Icc.prod (Scale.isCompact_cube _ _)) (fun p hp => h j hj.1 hj.2 p.1 (mem_prod.1 hp).1.2 p.2)
    (fun ω => ?_)
  exact (continuous_const.add (continuous_const.mul continuous_fst)).sub
    (MinkowskiContent.Field.continuous_bandField ω)

end GoodOf

section GoodMeas

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {γ b : ℝ} {m : ℕ}

/-- `goodM` is measurable. -/
theorem measurableSet_goodM (a : Fin d → ℝ) (n : ℕ) (k : Fin d → ℕ) :
    MeasurableSet (goodM P W γ b m a n k) :=
  measurableSet_goodM_of a n k fun _ _ _ t _ z => MinkowskiContent.Filtration.measurable_height γ b t z

/-- **Goodness is `𝓕_{t_n}`-measurable** (`t_n = n log m`). -/
theorem measurableSet_goodM_filt (hW : IsWhiteNoise P W) (a : Fin d → ℝ) (n : ℕ) (k : Fin d → ℕ) (hm : 1 ≤ m) :
    MeasurableSet[filt P W ((n : ℝ) * Real.log m)] (goodM P W γ b m a n k) := by
  refine measurableSet_goodM_of a n k fun j _ hjn t ht z => ?_
  have hlog : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  have hj : (j : ℝ) ≤ n := by exact_mod_cast hjn
  exact MinkowskiContent.Filtration.measurable_height_filt hW γ b (ht.trans (by nlinarith)) z

end GoodMeas

/-! ## The oscillation window and the coarse oscillation `O` -/

/-- The oscillation window `V₀ = [-1, 2]^d` (the closure of `tripleCube 0 1`). -/
def treeOscBox (d : ℕ) : Set (Rd d) := cube (fun _ => -1) 3

theorem isCompact_treeOscBox : IsCompact (treeOscBox d) := Scale.isCompact_cube _ _

theorem zero_mem_treeOscBox : (0 : Rd d) ∈ treeOscBox d := fun i => by simp

theorem treeOscBox_nonempty : (treeOscBox d).Nonempty := ⟨0, zero_mem_treeOscBox⟩

theorem isBounded_treeOscBox : Bornology.IsBounded (treeOscBox d) := isCompact_treeOscBox.isBounded

/-- `cube 0 1 ⊆ V₀`. -/
theorem unitCube_subset_treeOscBox : cube (0 : Fin d → ℝ) 1 ⊆ treeOscBox d := fun x hx i => by
  obtain ⟨h1, h2⟩ := hx i
  simp only [Pi.zero_apply, zero_add] at h1 h2
  constructor <;> linarith

/-- `tripleCube 0 1 ⊆ V₀`. -/
theorem tripleCube_unit_subset_treeOscBox : tripleCube (0 : Fin d → ℝ) 1 ⊆ treeOscBox d := fun x hx i => by
  obtain ⟨h1, h2⟩ := hx i
  simp only [Pi.zero_apply, zero_sub] at h1 h2
  constructor <;> linarith

section Osc

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **The coarse oscillation** `O = max_{v ∈ V₀} |X_t(z + e^{-t} v) − X_t(z)|` (Y-units; MK l. 744–746). -/
def oscMax (P : Measure Ω) (W : WN d → Ω → ℝ) (t : ℝ) (z : Rd d) (ω : Ω) : ℝ :=
  sSup ((fun v => |bandField P W t (z + Real.exp (-t) • v) ω - bandField P W t z ω|) '' treeOscBox d)

theorem continuous_oscFun (P : Measure Ω) (W : WN d → Ω → ℝ) (t : ℝ) (z : Rd d) (ω : Ω) :
    Continuous fun v : Rd d => |bandField P W t (z + Real.exp (-t) • v) ω - bandField P W t z ω| := by
  have h : Continuous fun v : Rd d => bandField P W t (z + Real.exp (-t) • v) ω :=
    (MinkowskiContent.Field.continuous_bandField (P := P) (W := W) ω).comp
      (f := fun v : Rd d => (t, z + Real.exp (-t) • v)) (by fun_prop)
  exact (h.sub continuous_const).abs

theorem bddAbove_oscFun (P : Measure Ω) (W : WN d → Ω → ℝ) (t : ℝ) (z : Rd d) (ω : Ω) :
    BddAbove ((fun v => |bandField P W t (z + Real.exp (-t) • v) ω - bandField P W t z ω|) '' treeOscBox d) :=
  (isCompact_treeOscBox.image (continuous_oscFun P W t z ω)).bddAbove

theorem abs_sub_le_oscMax (P : Measure Ω) (W : WN d → Ω → ℝ) (t : ℝ) (z : Rd d) (ω : Ω) {v : Rd d}
    (hv : v ∈ treeOscBox d) :
    |bandField P W t (z + Real.exp (-t) • v) ω - bandField P W t z ω| ≤ oscMax P W t z ω :=
  le_csSup (bddAbove_oscFun P W t z ω) (mem_image_of_mem _ hv)

theorem oscMax_nonneg (P : Measure Ω) (W : WN d → Ω → ℝ) (t : ℝ) (z : Rd d) (ω : Ω) :
    0 ≤ oscMax P W t z ω :=
  (abs_nonneg _).trans (abs_sub_le_oscMax P W t z ω zero_mem_treeOscBox)

/-- The maximum is attained. -/
theorem exists_eq_oscMax (P : Measure Ω) (W : WN d → Ω → ℝ) (t : ℝ) (z : Rd d) (ω : Ω) :
    ∃ v ∈ treeOscBox d, |bandField P W t (z + Real.exp (-t) • v) ω - bandField P W t z ω| = oscMax P W t z ω := by
  have h := (isCompact_treeOscBox.image (continuous_oscFun P W t z ω)).sSup_mem (treeOscBox_nonempty.image _)
  obtain ⟨v, hv, hve⟩ := h
  exact ⟨v, hv, hve⟩

/-- `e^{l O} ≤ oscExp l V₀` (`l ≥ 0`): the oscillation factor of GS dominates `e^{l O}`. -/
theorem ofReal_exp_mul_oscMax_le (P : Measure Ω) (W : WN d → Ω → ℝ) (l : ℝ) (t : ℝ) (z : Rd d)
    (ω : Ω) : ENNReal.ofReal (Real.exp (l * oscMax P W t z ω)) ≤ oscExp P W l (treeOscBox d) t z ω := by
  obtain ⟨v, hv, hve⟩ := exists_eq_oscMax P W t z ω
  rw [← hve]
  exact le_iSup₂_of_le (f := fun v (_ : v ∈ treeOscBox d) => ENNReal.ofReal (Real.exp (l *
    |bandField P W t (z + Real.exp (-t) • v) ω - bandField P W t z ω|))) v hv le_rfl

/-- On a compact set, the supremum of a continuous function is the supremum along `Coarse.cseq`. -/
theorem sSup_image_eq_iSup_cseq {f : Rd d → ℝ} (hf : Continuous f) {K : Set (Rd d)} (hK : IsCompact K)
    (hne : K.Nonempty) : sSup (f '' K) = ⨆ i, f (Coarse.cseq K i) := by
  have hbdd : BddAbove (f '' K) := (hK.image hf).bddAbove
  have hmem : ∀ i, f (Coarse.cseq K i) ∈ f '' K := fun i => mem_image_of_mem _ (Coarse.cseq_mem hne i)
  have hbdd' : BddAbove (range fun i => f (Coarse.cseq K i)) := by
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨M, by rintro _ ⟨i, rfl⟩; exact hM (hmem i)⟩
  refine le_antisymm ?_ (ciSup_le fun i => le_csSup hbdd (hmem i))
  obtain ⟨v, hv, hfv⟩ := (hK.image hf).sSup_mem (hne.image f)
  rw [← hfv]
  have hcl : IsClosed {x : Rd d | f x ≤ ⨆ i, f (Coarse.cseq K i)} := isClosed_le hf continuous_const
  have hsub : closure (range (Coarse.cseq K)) ⊆ {x : Rd d | f x ≤ ⨆ i, f (Coarse.cseq K i)} :=
    hcl.closure_subset_iff.2 (by rintro _ ⟨i, rfl⟩; exact le_ciSup hbdd' i)
  exact hsub (Coarse.subset_closure_cseq K hv)

end Osc

section OscMeas

variable {Ω : Type*} {m' : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- `O` is measurable for every σ-algebra making `X_t` measurable at every point. -/
theorem measurable_oscMax_of {t : ℝ} {z : Rd d} (h : ∀ x : Rd d, Measurable[m'] (bandField P W t x)) :
    Measurable[m'] (oscMax P W t z) := by
  have e : oscMax P W t z = fun ω => ⨆ i, |bandField P W t (z + Real.exp (-t) • Coarse.cseq (treeOscBox d) i) ω -
      bandField P W t z ω| := by
    funext ω
    exact sSup_image_eq_iSup_cseq (continuous_oscFun P W t z ω) isCompact_treeOscBox treeOscBox_nonempty
  rw [e]
  exact Measurable.iSup fun i =>
    (continuous_abs.comp continuous_sub).measurable.comp ((h _).prodMk (h z))

end OscMeas

/-! ## Index bookkeeping for the rescaled subtree -/

/-- `(m^j k + e) / m^(j - i) = m^i k + e / m^(j - i)` for `i ≤ j`. -/
theorem div_desc {m : ℕ} (hm : 0 < m) {k e i j : ℕ} (hij : i ≤ j) :
    (m ^ j * k + e) / m ^ (j - i) = m ^ i * k + e / m ^ (j - i) := by
  have h : m ^ j * k = m ^ (j - i) * (m ^ i * k) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hij]
  rw [h, Nat.mul_add_div (pow_pos hm _)]

/-- Descendant indices stay in the generation: `e ∈ gen j`, `i ≤ j` ⟹ `e / m^(j-i) ∈ gen i`. -/
theorem div_mem_gen {m : ℕ} (hm : 0 < m) {e : Fin d → ℕ} {i j : ℕ} (hij : i ≤ j) (he : e ∈ Scale.gen d m j) :
    (fun l => e l / m ^ (j - i)) ∈ Scale.gen d m i := by
  rw [Scale.mem_gen] at he ⊢
  intro l
  rw [Nat.div_lt_iff_lt_mul (pow_pos hm _), ← pow_add, Nat.add_sub_cancel' hij]
  exact he l

/-- `e^{-t_n} = 1/m^n`. -/
theorem exp_neg_nat_mul_log {m : ℕ} (hm : 0 < m) (n : ℕ) :
    Real.exp (-((n : ℝ) * Real.log m)) = 1 / (m : ℝ) ^ n := by
  rw [Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log (by exact_mod_cast hm), Real.rpow_natCast, one_div]

/-- **The rescaled corners**: `z + e^{-t_n} c'_{j,e} = c_{n+j, m^j k + e}` coordinatewise. -/
theorem subCorner_desc {m : ℕ} (hm : 0 < m) (a : Fin d → ℝ) (n j : ℕ) (k e : Fin d → ℕ) (l : Fin d) :
    1 / (m : ℝ) ^ n * Scale.subCorner (0 : Fin d → ℝ) 1 m j e l + Scale.subCorner a 1 m n k l =
      Scale.subCorner a 1 m (n + j) (fun i => m ^ j * k i + e i) l := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [Scale.subCorner, Pi.zero_apply, zero_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, pow_add]
  field_simp
  ring

theorem side_desc (m n j : ℕ) :
    1 / (m : ℝ) ^ n * (1 / (m : ℝ) ^ j) = 1 / (m : ℝ) ^ (n + j) := by
  rw [pow_add, one_div_mul_one_div]

/-! ## Goodness transfer to the fine copy (the barrier half of (6.7)) -/

section Transfer

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {γ b : ℝ} {m : ℕ}

/-- **Goodness transfer** (MK l. 748–750, needs CH-VER): on the event where the band field of the rescaled noise
`W' = wnScale W e^{-t_n} c_{n,k}` is the band increment of `W` after `t_n`, a descendant `(n + j, m^j k + e)` of the
vertex `(n, k)` that is good for `(W, b)` is good for `(W', y + O)` at the rescaled index `(j, e)`, where
`y = Y^b_{t_n}(c_{n,k})` and `O` is the coarse oscillation. -/
theorem goodM_transfer (hm : 1 ≤ m) (a : Fin d → ℝ) (n : ℕ) (k : Fin d → ℕ) {ω : Ω}
    (hFB : ∀ s : ℝ, 0 ≤ s → ∀ u : Rd d,
      bandField P (wnScale W (Real.exp_pos (-((n : ℝ) * Real.log m))) (WithLp.toLp 2 (Scale.subCorner a 1 m n k)))
          s u ω =
        bandField P W ((n : ℝ) * Real.log m + s)
            (WithLp.toLp 2 (Scale.subCorner a 1 m n k) + Real.exp (-((n : ℝ) * Real.log m)) • u) ω -
          bandField P W ((n : ℝ) * Real.log m)
            (WithLp.toLp 2 (Scale.subCorner a 1 m n k) + Real.exp (-((n : ℝ) * Real.log m)) • u) ω)
    {j : ℕ} {e : Fin d → ℕ} (he : e ∈ Scale.gen d m j)
    (hω : ω ∈ goodM P W γ b m a (n + j) (fun i => m ^ j * k i + e i)) :
    ω ∈ goodM P (wnScale W (Real.exp_pos (-((n : ℝ) * Real.log m))) (WithLp.toLp 2 (Scale.subCorner a 1 m n k)))
      γ (height P W γ b ((n : ℝ) * Real.log m) (WithLp.toLp 2 (Scale.subCorner a 1 m n k)) ω +
        oscMax P W ((n : ℝ) * Real.log m) (WithLp.toLp 2 (Scale.subCorner a 1 m n k)) ω) m 0 j e := by
  have hm0 : 0 < m := hm
  have hlog : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  set t : ℝ := (n : ℝ) * Real.log m with ht
  set z : Rd d := WithLp.toLp 2 (Scale.subCorner a 1 m n k) with hz
  have hr : Real.exp (-t) = 1 / (m : ℝ) ^ n := exp_neg_nat_mul_log hm0 n
  intro i hi1 hij u hu s hs
  have hi1' : (1 : ℝ) ≤ i := by exact_mod_cast hi1
  have hs0 : 0 ≤ s := le_trans (mul_nonneg (by linarith) hlog) hs.1
  -- the point `x = z + e^{-t} u` lies in the ancestral cube at level `n + i`
  have hx : z + Real.exp (-t) • u ∈ cube (Scale.subCorner a 1 m (n + i)
      (fun l => (m ^ j * k l + e l) / m ^ (n + j - (n + i)))) (1 / (m : ℝ) ^ (n + i)) := by
    have hidx : (fun l => (m ^ j * k l + e l) / m ^ (n + j - (n + i))) =
        fun l => m ^ i * k l + e l / m ^ (j - i) := by
      funext l; rw [Nat.add_sub_add_left]; exact div_desc hm0 hij
    rw [hidx]
    intro l
    obtain ⟨h1, h2⟩ := hu l
    have hc := subCorner_desc hm0 a n i k (fun l => e l / m ^ (j - i)) l
    have hside := side_desc m n i
    have hpos : (0 : ℝ) < 1 / (m : ℝ) ^ n := by positivity
    have hxl : (z + Real.exp (-t) • u) l = Scale.subCorner a 1 m n k l + 1 / (m : ℝ) ^ n * u l := by
      rw [hr, hz]; simp
    rw [hxl, ← hc, ← hside]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left h1 hpos.le]
    · nlinarith [mul_le_mul_of_nonneg_left h2 hpos.le]
  have hts : t + s ∈ Icc ((((n + i : ℕ) : ℝ) - 1) * Real.log m) (((n + i : ℕ) : ℝ) * Real.log m) := by
    obtain ⟨h1, h2⟩ := hs
    push_cast
    constructor <;> nlinarith
  have h0 := hω (n + i) (by omega) (by omega) _ hx (t + s) hts
  -- the oscillation bound at `u ∈ V₀`
  have huV : u ∈ treeOscBox d :=
    unitCube_subset_treeOscBox (Scale.subcube_subset zero_le_one (div_mem_gen hm0 hij he) hu)
  have hO := abs_sub_le_oscMax P W t z ω huV
  have hF := hFB s hs0 u
  simp only [height] at h0 ⊢
  rw [hF]
  have := (abs_le.1 hO).1
  linarith

end Transfer

/-! ## Skeleton transfer (the metric half of (6.7)) -/

/-- **Diameters under a change of variables**: if `D₁^{φ V}(φ u, φ v) ≤ c D₂^V(u, v)` and `A₁ ⊆ φ A₂`, then
`diam(A₁; D₁^{φ V}) ≤ c diam(A₂; D₂^V)`. -/
theorem diamIn_image_le_of_internal {D₁ D₂ : ContMetric d} {φ : Rd d → Rd d} {V A₁ A₂ : Set (Rd d)} {c : ℝ≥0∞}
    (h : ∀ u v, D₁.internal (φ '' V) (φ u) (φ v) ≤ c * D₂.internal V u v) (hA : A₁ ⊆ φ '' A₂) :
    diamIn D₁ (φ '' V) A₁ ≤ c * diamIn D₂ V A₂ := by
  refine (Scale.diamIn_mono_set D₁ _ hA).trans ?_
  refine iSup₂_le fun x hx => iSup₂_le fun y hy => ?_
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  exact (h u v).trans (by gcongr; exact Scale.internal_le_diamIn D₂ V hu hv)

/-- The affine map `u ↦ r u + z` (`r ≠ 0`) as a homeomorphism. -/
def affineHomeo {r : ℝ} (hr : r ≠ 0) (z : Rd d) : Rd d ≃ₜ Rd d :=
  (Homeomorph.smulOfNeZero r hr).trans (Homeomorph.addRight z)

theorem coe_affineHomeo {r : ℝ} (hr : r ≠ 0) (z : Rd d) : ⇑(affineHomeo hr z) = fun u => r • u + z := by
  funext u; rfl

/-- **Affine images of skeletons**: `r S(c', s') + z = S(r c' + z, r s')`. -/
theorem image_affine_scaleSkeleton {r : ℝ} (hr : 0 < r) (z : Rd d) (m : ℕ) (c' : Fin d → ℝ) (s' : ℝ) :
    (fun u : Rd d => r • u + z) '' Scale.skeleton m c' s' =
      Scale.skeleton m (fun i => r * c' i + z i) (r * s') := by
  rw [Scale.skeleton, Scale.skeleton, image_iUnion₂]
  refine iUnion₂_congr fun i _ => ?_
  rw [← coe_affineHomeo hr.ne', (affineHomeo hr.ne' z).image_frontier, coe_affineHomeo hr.ne',
    Cube.image_affine_cube hr]
  congr 2
  · funext l; simp only [Scale.subCorner]; ring
  · ring

/-- **Skeleton transfer**: if the internal metric of `D₁` on the image of the rescaled triple is at most `c` times
that of `D₂`, then the skeleton diameter of the descendant `(n + j, m^j k + e)` of `(n, k)` in `D₁` is at most `c`
times the skeleton diameter of `(j, e)` (root corner `0`) in `D₂`. -/
theorem skelLenM_transfer {m : ℕ} (hm : 0 < m) (a : Fin d → ℝ) (n : ℕ) (k : Fin d → ℕ) (j : ℕ) (e : Fin d → ℕ)
    {D₁ D₂ : ContMetric d} {c : ℝ≥0∞}
    (h : ∀ u v : Rd d, D₁.internal ((fun u => Real.exp (-((n : ℝ) * Real.log m)) • u +
        WithLp.toLp 2 (Scale.subCorner a 1 m n k)) '' tripleCube (Scale.subCorner 0 1 m j e) (1 / (m : ℝ) ^ j))
        (Real.exp (-((n : ℝ) * Real.log m)) • u + WithLp.toLp 2 (Scale.subCorner a 1 m n k))
        (Real.exp (-((n : ℝ) * Real.log m)) • v + WithLp.toLp 2 (Scale.subCorner a 1 m n k)) ≤
      c * D₂.internal (tripleCube (Scale.subCorner 0 1 m j e) (1 / (m : ℝ) ^ j)) u v) :
    skelLenM D₁ m a (n + j) (fun i => m ^ j * k i + e i) ≤ c * skelLenM D₂ m 0 j e := by
  have hr0 : 0 < Real.exp (-((n : ℝ) * Real.log m)) := Real.exp_pos _
  have hr : Real.exp (-((n : ℝ) * Real.log m)) = 1 / (m : ℝ) ^ n := exp_neg_nat_mul_log hm n
  set z : Rd d := WithLp.toLp 2 (Scale.subCorner a 1 m n k) with hz
  have hcorner : (fun i => Real.exp (-((n : ℝ) * Real.log m)) * Scale.subCorner 0 1 m j e i + z i) =
      Scale.subCorner a 1 m (n + j) (fun i => m ^ j * k i + e i) := by
    funext l
    rw [hr, hz, ← subCorner_desc hm a n j k e l]
  have hside : Real.exp (-((n : ℝ) * Real.log m)) * (1 / (m : ℝ) ^ j) = 1 / (m : ℝ) ^ (n + j) := by
    rw [hr, side_desc]
  have hU := Cube.image_affine_tripleCube hr0 z (Scale.subCorner 0 1 m j e) (1 / (m : ℝ) ^ j)
  have hS := image_affine_scaleSkeleton hr0 z m (Scale.subCorner 0 1 m j e) (1 / (m : ℝ) ^ j)
  rw [hcorner, hside] at hU hS
  unfold skelLenM
  rw [← hU]
  exact diamIn_image_le_of_internal (φ := fun u => Real.exp (-((n : ℝ) * Real.log m)) • u + z) h hS.symm.subset

end CriticalCase.MK.Crit
