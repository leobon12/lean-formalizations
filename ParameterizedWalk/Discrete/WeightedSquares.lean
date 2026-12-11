import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Order.Filter.ENNReal
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Weighted sums of squares of continuous linear functionals

The Dirichlet energy with killing (Paper (2.1)) is a sum `∑ᵢ wᵢ (Lᵢ f)²` of squares of linear
functionals of `f : V → ℝ`, each depending continuously on `f` in the topology of pointwise
convergence. This file collects what the Hilbert-space arguments of Paper §2.1 use about such a
sum, in the value group `ℝ≥0∞` so that infinite energy needs no side condition:

* `sqSum_add_add_sub`: the parallelogram identity;
* `sqSum_le_liminf`: lower semicontinuity under pointwise convergence (Fatou);
* `sqForm`, `sqSum_add_smul_toReal`: the polarised form and the expansion of `sqSum (f + t • g)`;
* `sqForm_eq_zero_of_forall_le`: the first-order condition of a minimiser.
-/

open Filter Topology
open scoped ENNReal NNReal

namespace ParameterizedWalk

variable {ι V : Type*} (w : ι → ℝ≥0) (L : ι → (V → ℝ) →L[ℝ] ℝ)

/-- The weighted sum of squares `∑ᵢ wᵢ (Lᵢ f)²`, valued in `ℝ≥0∞`. -/
noncomputable def sqSum (f : V → ℝ) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal ((w i : ℝ) * L i f ^ 2)

/-- The polarisation `∑ᵢ wᵢ (Lᵢ f)(Lᵢ g)` of `sqSum`. -/
noncomputable def sqForm (f g : V → ℝ) : ℝ :=
  ∑' i, (w i : ℝ) * (L i f * L i g)

lemma sqSum_zero : sqSum w L 0 = 0 := by
  simp [sqSum]

lemma sqSum_neg (f : V → ℝ) : sqSum w L (-f) = sqSum w L f := by
  simp [sqSum]

lemma sqSum_sub_comm (f g : V → ℝ) : sqSum w L (f - g) = sqSum w L (g - f) := by
  rw [← neg_sub, sqSum_neg]

lemma sqSum_smul (t : ℝ) (f : V → ℝ) :
    sqSum w L (t • f) = ENNReal.ofReal (t ^ 2) * sqSum w L f := by
  rw [sqSum, sqSum, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg t)]
  congr 1
  simp only [map_smul, smul_eq_mul]
  ring

/-- The parallelogram identity (Paper (2.4)), without any finiteness assumption. -/
lemma sqSum_add_add_sub (f g : V → ℝ) :
    sqSum w L (f + g) + sqSum w L (f - g) = 2 * sqSum w L f + 2 * sqSum w L g := by
  simp only [sqSum]
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine tsum_congr fun i => ?_
  have hw : (0 : ℝ) ≤ w i := (w i).coe_nonneg
  have h2 : ENNReal.ofReal 2 = 2 := by simp
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← h2,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  simp only [map_add, map_sub]
  ring

/-- Halved parallelogram bound: the sum of two functions of finite `sqSum` has finite `sqSum`. -/
lemma sqSum_add_le (f g : V → ℝ) : sqSum w L (f + g) ≤ 2 * sqSum w L f + 2 * sqSum w L g := by
  rw [← sqSum_add_add_sub]
  exact le_self_add

lemma sqSum_add_lt_top {f g : V → ℝ} (hf : sqSum w L f < ⊤) (hg : sqSum w L g < ⊤) :
    sqSum w L (f + g) < ⊤ :=
  (sqSum_add_le w L f g).trans_lt
    (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) hf, ENNReal.mul_lt_top (by simp) hg⟩)

lemma sqSum_smul_lt_top (t : ℝ) {f : V → ℝ} (hf : sqSum w L f < ⊤) :
    sqSum w L (t • f) < ⊤ := by
  rw [sqSum_smul]
  exact ENNReal.mul_lt_top (by simp) hf

lemma sqSum_sub_lt_top {f g : V → ℝ} (hf : sqSum w L f < ⊤) (hg : sqSum w L g < ⊤) :
    sqSum w L (f - g) < ⊤ := by
  rw [sub_eq_add_neg]
  exact sqSum_add_lt_top w L hf (by rwa [sqSum_neg])

lemma sqSum_add_smul_lt_top {f g : V → ℝ} (hf : sqSum w L f < ⊤) (hg : sqSum w L g < ⊤) (t : ℝ) :
    sqSum w L (f + t • g) < ⊤ :=
  sqSum_add_lt_top w L hf (sqSum_smul_lt_top w L t hg)

/-- A single term is bounded by the whole sum. -/
lemma ofReal_term_le_sqSum (f : V → ℝ) (i : ι) :
    ENNReal.ofReal ((w i : ℝ) * L i f ^ 2) ≤ sqSum w L f := by
  rw [sqSum]
  exact ENNReal.le_tsum (f := fun i => ENNReal.ofReal ((w i : ℝ) * L i f ^ 2)) i

lemma sqSum_term_nonneg (f : V → ℝ) (i : ι) : 0 ≤ (w i : ℝ) * L i f ^ 2 :=
  mul_nonneg (w i).coe_nonneg (sq_nonneg _)

/-- Finite `sqSum` is summability of the real terms. -/
lemma summable_of_sqSum_lt_top {f : V → ℝ} (hf : sqSum w L f < ⊤) :
    Summable fun i => (w i : ℝ) * L i f ^ 2 := by
  have := ENNReal.summable_toReal hf.ne
  refine this.congr fun i => ?_
  exact ENNReal.toReal_ofReal (sqSum_term_nonneg w L f i)

lemma sqSum_lt_top_of_summable {f : V → ℝ} (hf : Summable fun i => (w i : ℝ) * L i f ^ 2) :
    sqSum w L f < ⊤ := by
  have := hf.tsum_ofReal_lt_top
  exact this

lemma toReal_sqSum (f : V → ℝ) : (sqSum w L f).toReal = ∑' i, (w i : ℝ) * L i f ^ 2 := by
  rw [sqSum, ENNReal.tsum_toReal_eq]
  · exact tsum_congr fun i => ENNReal.toReal_ofReal (sqSum_term_nonneg w L f i)
  · exact fun i => ENNReal.ofReal_ne_top

lemma sqSum_eq_ofReal {f : V → ℝ} (hf : sqSum w L f < ⊤) :
    sqSum w L f = ENNReal.ofReal (∑' i, (w i : ℝ) * L i f ^ 2) := by
  rw [← toReal_sqSum, ENNReal.ofReal_toReal hf.ne]

/-- The polarised terms are summable when both functions have finite `sqSum`. -/
lemma summable_sqForm {f g : V → ℝ} (hf : sqSum w L f < ⊤) (hg : sqSum w L g < ⊤) :
    Summable fun i => (w i : ℝ) * (L i f * L i g) := by
  have h := (summable_of_sqSum_lt_top w L hf).add (summable_of_sqSum_lt_top w L hg)
  refine Summable.of_norm_bounded h fun i => ?_
  have hw : (0 : ℝ) ≤ w i := (w i).coe_nonneg
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hw
  rw [abs_mul]
  nlinarith [sq_nonneg (|L i f| - |L i g|), sq_abs (L i f), sq_abs (L i g), abs_nonneg (L i f),
    abs_nonneg (L i g)]

lemma sqForm_comm (f g : V → ℝ) : sqForm w L f g = sqForm w L g f := by
  simp only [sqForm, mul_comm (L _ f)]

lemma sqForm_self (f : V → ℝ) : sqForm w L f f = (sqSum w L f).toReal := by
  rw [toReal_sqSum, sqForm]
  exact tsum_congr fun i => by ring

lemma sqForm_add_left {f g h : V → ℝ} (hf : sqSum w L f < ⊤) (hg : sqSum w L g < ⊤)
    (hh : sqSum w L h < ⊤) : sqForm w L (f + g) h = sqForm w L f h + sqForm w L g h := by
  rw [sqForm, sqForm, sqForm, ← (summable_sqForm w L hf hh).tsum_add (summable_sqForm w L hg hh)]
  exact tsum_congr fun i => by simp only [map_add]; ring

lemma sqForm_smul_left (t : ℝ) (f g : V → ℝ) : sqForm w L (t • f) g = t * sqForm w L f g := by
  rw [sqForm, sqForm, ← tsum_mul_left]
  exact tsum_congr fun i => by simp only [map_smul, smul_eq_mul]; ring

lemma sqForm_neg_left (f g : V → ℝ) : sqForm w L (-f) g = -sqForm w L f g := by
  have := sqForm_smul_left w L (-1) f g
  simpa using this

lemma sqForm_sub_left {f g h : V → ℝ} (hf : sqSum w L f < ⊤) (hg : sqSum w L g < ⊤)
    (hh : sqSum w L h < ⊤) : sqForm w L (f - g) h = sqForm w L f h - sqForm w L g h := by
  rw [sub_eq_add_neg, sqForm_add_left w L hf (by rwa [sqSum_neg]) hh, sqForm_neg_left]
  ring

/-- Expansion of `sqSum (f + t • g)`; this is `E(f + t g) = E(f) + 2 t ⟨f, g⟩ + t² E(g)`. -/
lemma sqSum_add_smul_toReal {f g : V → ℝ} (hf : sqSum w L f < ⊤) (hg : sqSum w L g < ⊤) (t : ℝ) :
    (sqSum w L (f + t • g)).toReal =
      (sqSum w L f).toReal + 2 * t * sqForm w L f g + t ^ 2 * (sqSum w L g).toReal := by
  have hsf := summable_of_sqSum_lt_top w L hf
  have hsg := summable_of_sqSum_lt_top w L hg
  have hfg := summable_sqForm w L hf hg
  rw [toReal_sqSum, toReal_sqSum, toReal_sqSum, sqForm, ← tsum_mul_left, ← tsum_mul_left,
    ← hsf.tsum_add (hfg.mul_left _), ← (hsf.add (hfg.mul_left _)).tsum_add (hsg.mul_left _)]
  refine tsum_congr fun i => ?_
  simp only [map_add, map_smul, smul_eq_mul]
  ring

/-- The first-order condition: if `t ↦ sqSum (f + t • g)` is minimal at `t = 0`, the form vanishes. -/
lemma sqForm_eq_zero_of_forall_le {f g : V → ℝ} (hf : sqSum w L f < ⊤) (hg : sqSum w L g < ⊤)
    (hmin : ∀ t : ℝ, sqSum w L f ≤ sqSum w L (f + t • g)) : sqForm w L f g = 0 := by
  have key : ∀ t : ℝ, 0 ≤ 2 * t * sqForm w L f g + t ^ 2 * (sqSum w L g).toReal := by
    intro t
    have h := ENNReal.toReal_mono (sqSum_add_smul_lt_top w L hf hg t).ne (hmin t)
    rw [sqSum_add_smul_toReal w L hf hg t] at h
    linarith
  set F := sqForm w L f g
  set Q := (sqSum w L g).toReal
  have hQ : 0 ≤ Q := ENNReal.toReal_nonneg
  by_contra hF
  have hpos : 0 < F ^ 2 := by positivity
  have h := key (-F / (Q + 1))
  have hQ1 : 0 < Q + 1 := by linarith
  have e : 2 * (-F / (Q + 1)) * F + (-F / (Q + 1)) ^ 2 * Q =
      -(F ^ 2 * (Q + 2)) / (Q + 1) ^ 2 := by
    field_simp
    ring
  rw [e, div_nonneg_iff] at h
  rcases h with h | h
  · nlinarith
  · nlinarith [sq_pos_of_pos hQ1]

/-- Pythagoras: if the form vanishes, `sqSum (f + g) = sqSum f + sqSum g`. -/
lemma sqSum_add_of_sqForm_eq_zero {f g : V → ℝ} (hf : sqSum w L f < ⊤) (hg : sqSum w L g < ⊤)
    (h0 : sqForm w L f g = 0) : sqSum w L (f + g) = sqSum w L f + sqSum w L g := by
  have h := sqSum_add_smul_toReal w L hf hg 1
  rw [h0, one_smul] at h
  have hfg := sqSum_add_lt_top w L hf hg
  rw [← ENNReal.toReal_eq_toReal_iff' hfg.ne (ENNReal.add_lt_top.2 ⟨hf, hg⟩).ne,
    ENNReal.toReal_add hf.ne hg.ne, h]
  ring

/-- Cauchy–Schwarz for the form. -/
lemma sq_sqForm_le {f g : V → ℝ} (hf : sqSum w L f < ⊤) (hg : sqSum w L g < ⊤) :
    sqForm w L f g ^ 2 ≤ (sqSum w L f).toReal * (sqSum w L g).toReal := by
  have h : ∀ t : ℝ, 0 ≤ (sqSum w L g).toReal * (t * t) + (2 * sqForm w L f g) * t +
      (sqSum w L f).toReal := by
    intro t
    have := sqSum_add_smul_toReal w L hf hg t
    have hnn : 0 ≤ (sqSum w L (f + t • g)).toReal := ENNReal.toReal_nonneg
    rw [this] at hnn
    nlinarith
  have hd := discrim_le_zero h
  rw [discrim] at hd
  nlinarith

/-- Fatou: `sqSum` is lower semicontinuous for pointwise convergence. -/
lemma sqSum_le_liminf {f : V → ℝ} {F : ℕ → V → ℝ} (hF : Tendsto F atTop (𝓝 f)) :
    sqSum w L f ≤ liminf (fun n => sqSum w L (F n)) atTop := by
  rw [sqSum, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have hlim : Tendsto (fun n => ∑ i ∈ s, ENNReal.ofReal ((w i : ℝ) * L i (F n) ^ 2)) atTop
      (𝓝 (∑ i ∈ s, ENNReal.ofReal ((w i : ℝ) * L i f ^ 2))) := by
    refine tendsto_finsetSum s fun i _ => ENNReal.tendsto_ofReal ?_
    exact ((((L i).continuous.tendsto f).comp hF).pow 2).const_mul _
  rw [← hlim.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n => ENNReal.sum_le_tsum s)

/-! ### Minimisers with prescribed values on a set -/

section Minimizer

variable (B : Set V) (φ : V → ℝ)

/-- `u` minimises `sqSum` among the functions agreeing with `φ` on `B`, and has finite `sqSum`. -/
structure IsSqMinimizer (u : V → ℝ) : Prop where
  eqOn : Set.EqOn u φ B
  lt_top : sqSum w L u < ⊤
  le : ∀ f : V → ℝ, Set.EqOn f φ B → sqSum w L u ≤ sqSum w L f

variable {B φ}

/-- Paper (2.4): if `m` is a lower bound of `sqSum` on the admissible class, two admissible
functions satisfy `4 m + sqSum (f - g) ≤ 2 sqSum f + 2 sqSum g`. -/
lemma four_mul_add_sqSum_sub_le {m : ℝ≥0∞}
    (hm : ∀ f : V → ℝ, Set.EqOn f φ B → m ≤ sqSum w L f) {f g : V → ℝ}
    (hf : Set.EqOn f φ B) (hg : Set.EqOn g φ B) :
    4 * m + sqSum w L (f - g) ≤ 2 * sqSum w L f + 2 * sqSum w L g := by
  rw [← sqSum_add_add_sub]
  refine add_le_add_left ?_ _
  have hmid : Set.EqOn ((1 / 2 : ℝ) • (f + g)) φ B := by
    intro x hx
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hf hx, hg hx]
    ring
  have h := hm _ hmid
  rw [sqSum_smul] at h
  calc 4 * m ≤ 4 * (ENNReal.ofReal ((1 / 2) ^ 2) * sqSum w L (f + g)) := by gcongr
    _ = sqSum w L (f + g) := by
        rw [← mul_assoc]
        have : (4 : ℝ≥0∞) * ENNReal.ofReal ((1 / 2) ^ 2) = 1 := by
          have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by simp
          rw [h4, ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
        rw [this, one_mul]

/-- Paper Prop 2.1 (existence), abstract form: if point evaluations are bounded by `sqSum` on the
functions vanishing on `B` and the admissible class contains a function of finite `sqSum`, there
is a minimiser. Unlike the paper's (2.5), the minimality of the limit is read off from Fatou
(`sqSum_le_liminf`), so that the triangle inequality for `√sqSum` is not needed. -/
theorem exists_isSqMinimizer
    (hpt : ∀ x : V, ∃ C : ℝ≥0, ∀ g : V → ℝ, Set.EqOn g 0 B →
      ENNReal.ofReal (g x ^ 2) ≤ C * sqSum w L g)
    (hI : ∃ f : V → ℝ, Set.EqOn f φ B ∧ sqSum w L f < ⊤) :
    ∃ u, IsSqMinimizer w L B φ u := by
  obtain ⟨f₀, hf₀, hf₀top⟩ := hI
  set S : Set ℝ≥0∞ := (sqSum w L) '' {f | Set.EqOn f φ B} with hS
  have hSne : S.Nonempty := ⟨_, f₀, hf₀, rfl⟩
  obtain ⟨e, he_anti, he_lim, he_mem⟩ := exists_seq_tendsto_sInf hSne (OrderBot.bddBelow S)
  choose U hU hUe using he_mem
  set m := sInf S with hm_def
  have hm : ∀ f : V → ℝ, Set.EqOn f φ B → m ≤ sqSum w L f := fun f hf => sInf_le ⟨f, hf, rfl⟩
  have hmtop : m < ⊤ := (hm f₀ hf₀).trans_lt hf₀top
  have hgap : Tendsto (fun n => e n - m) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.sub he_lim (tendsto_const_nhds (x := m)) (Or.inr hmtop.ne)
    simpa using this
  have hdiff : ∀ N n k, N ≤ n → N ≤ k → sqSum w L (U n - U k) ≤ 4 * (e N - m) := by
    intro N n k hn hk
    have h := four_mul_add_sqSum_sub_le w L hm (hU n) (hU k)
    rw [hUe, hUe] at h
    have h' : 4 * m + sqSum w L (U n - U k) ≤ 4 * e N := by
      refine h.trans ?_
      have h4 : (4 : ℝ≥0∞) = 2 + 2 := by norm_num
      rw [h4, add_mul]
      exact add_le_add (by gcongr; exact he_anti hn) (by gcongr; exact he_anti hk)
    rw [ENNReal.mul_sub (fun _ _ => by simp)]
    exact ENNReal.le_sub_of_add_le_left (ENNReal.mul_ne_top (by simp) hmtop.ne) h'
  have hcauchy : ∀ x, CauchySeq fun n => U n x := by
    intro x
    obtain ⟨C, hC⟩ := hpt x
    have hsmall : Tendsto (fun N => (C : ℝ≥0∞) * (4 * (e N - m))) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞))
        (ENNReal.Tendsto.const_mul (a := 4) hgap (Or.inr (by simp))) (Or.inr (by simp))
      simpa using this
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε ^ 2) := ENNReal.ofReal_pos.2 (by positivity)
    obtain ⟨N, hN⟩ := ((tendsto_order.1 hsmall).2 _ hpos).exists_forall_of_atTop
    refine ⟨N, fun n hn => ?_⟩
    have hzero : Set.EqOn (U n - U N) 0 B := by
      intro y hy
      simp [hU n hy, hU N hy]
    have h0 : (C : ℝ≥0∞) * sqSum w L (U n - U N) ≤ C * (4 * (e N - m)) := by
      gcongr
      exact hdiff N n N hn le_rfl
    have h2 := ((hC _ hzero).trans h0).trans_lt (hN N le_rfl)
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h2
    rw [Real.dist_eq]
    exact abs_lt_of_sq_lt_sq (by simpa using h2) hε.le
  choose u hu using fun x => cauchySeq_tendsto_of_complete (hcauchy x)
  have hUlim : Tendsto U atTop (𝓝 u) := tendsto_pi_nhds.2 hu
  have hle : sqSum w L u ≤ m := by
    have h := sqSum_le_liminf w L hUlim
    have he : (fun n => sqSum w L (U n)) = e := funext hUe
    rwa [he, he_lim.liminf_eq] at h
  refine ⟨u, ⟨fun x hx => ?_, hle.trans_lt hmtop, fun f hf => hle.trans (hm f hf)⟩⟩
  have hc : Tendsto (fun n => U n x) atTop (𝓝 (φ x)) := by
    simp only [fun n => hU n hx]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique (hu x) hc

/-- Paper Prop 2.1 (uniqueness), abstract form. -/
theorem IsSqMinimizer.unique
    (hpt : ∀ x : V, ∃ C : ℝ≥0, ∀ g : V → ℝ, Set.EqOn g 0 B →
      ENNReal.ofReal (g x ^ 2) ≤ C * sqSum w L g)
    {u u' : V → ℝ} (hu : IsSqMinimizer w L B φ u) (hu' : IsSqMinimizer w L B φ u') : u = u' := by
  have heq : sqSum w L u = sqSum w L u' := le_antisymm (hu.le _ hu'.eqOn) (hu'.le _ hu.eqOn)
  have h := four_mul_add_sqSum_sub_le w L hu.le hu.eqOn hu'.eqOn
  rw [← heq, ← two_mul, ← mul_assoc] at h
  have h4 : (2 : ℝ≥0∞) * 2 = 4 := by norm_num
  rw [h4] at h
  have hzero : sqSum w L (u - u') = 0 := by
    have htop : 4 * sqSum w L u ≠ ⊤ := ENNReal.mul_ne_top (by simp) hu.lt_top.ne
    have h' : 4 * sqSum w L u + sqSum w L (u - u') ≤ 4 * sqSum w L u + 0 := by simpa using h
    exact le_antisymm (ENNReal.add_le_add_iff_left htop |>.1 h') bot_le
  funext x
  obtain ⟨C, hC⟩ := hpt x
  have hz : Set.EqOn (u - u') 0 B := by
    intro y hy
    simp [hu.eqOn hy, hu'.eqOn hy]
  have := hC _ hz
  rw [hzero, mul_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
  have hsq : ((u - u') x) ^ 2 = 0 := le_antisymm this (sq_nonneg _)
  have := pow_eq_zero_iff (two_ne_zero) |>.1 hsq
  simpa [sub_eq_zero] using this

/-- The first-order condition (the weak form of Paper Prop 2.3): a minimiser is orthogonal to every
`g` of finite `sqSum` vanishing on `B`. -/
theorem IsSqMinimizer.sqForm_eq_zero {u g : V → ℝ} (hu : IsSqMinimizer w L B φ u)
    (hg : sqSum w L g < ⊤) (hg0 : Set.EqOn g 0 B) : sqForm w L u g = 0 := by
  refine sqForm_eq_zero_of_forall_le w L hu.lt_top hg fun t => hu.le _ fun x hx => ?_
  simp [hu.eqOn hx, hg0 hx]

/-- Converse of `IsSqMinimizer.sqForm_eq_zero`: orthogonality to the functions vanishing on `B`
characterises the minimiser. -/
theorem isSqMinimizer_of_sqForm_eq_zero {u : V → ℝ} (h1 : Set.EqOn u φ B) (h2 : sqSum w L u < ⊤)
    (h3 : ∀ g : V → ℝ, sqSum w L g < ⊤ → Set.EqOn g 0 B → sqForm w L u g = 0) :
    IsSqMinimizer w L B φ u := by
  refine ⟨h1, h2, fun f hf => ?_⟩
  by_cases htop : sqSum w L f < ⊤
  · have hg := sqSum_sub_lt_top w L htop h2
    have hg0 : Set.EqOn (f - u) 0 B := by
      intro x hx
      simp [hf hx, h1 hx]
    have := sqSum_add_of_sqForm_eq_zero w L h2 hg (h3 _ hg hg0)
    rw [add_sub_cancel] at this
    rw [this]
    exact le_self_add
  · rw [not_lt, top_le_iff] at htop
    rw [htop]
    exact le_top

end Minimizer

/-! ### Completeness of the space of functions vanishing on `B` -/

/-- Paper Lemma 2.0.A, the completeness step, in the abstract: a sequence which is Cauchy for
`sqSum` and bounded in value at points by it converges pointwise, and in `sqSum`. -/
theorem exists_limit_of_sqSum_cauchy {B : Set V}
    (hpt : ∀ x : V, ∃ C : ℝ≥0, ∀ g : V → ℝ, Set.EqOn g 0 B →
      ENNReal.ofReal (g x ^ 2) ≤ C * sqSum w L g)
    {U : ℕ → V → ℝ} (hU : ∀ n, Set.EqOn (U n) 0 B) (e : ℕ → ℝ≥0∞) (he : Tendsto e atTop (𝓝 0))
    (hU' : ∀ N n k, N ≤ n → N ≤ k → sqSum w L (U n - U k) ≤ e N) :
    ∃ u : V → ℝ, Set.EqOn u 0 B ∧ Tendsto U atTop (𝓝 u) ∧
      ∀ N n, N ≤ n → sqSum w L (u - U n) ≤ e N := by
  have hcauchy : ∀ x, CauchySeq fun n => U n x := by
    intro x
    obtain ⟨C, hC⟩ := hpt x
    have hsmall : Tendsto (fun N => (C : ℝ≥0∞) * e N) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) he (Or.inr (by simp))
      simpa using this
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε ^ 2) := ENNReal.ofReal_pos.2 (by positivity)
    obtain ⟨N, hN⟩ := ((tendsto_order.1 hsmall).2 _ hpos).exists_forall_of_atTop
    refine ⟨N, fun n hn => ?_⟩
    have hzero : Set.EqOn (U n - U N) 0 B := by
      intro y hy
      simp [hU n hy, hU N hy]
    have h0 : (C : ℝ≥0∞) * sqSum w L (U n - U N) ≤ C * e N := by
      gcongr
      exact hU' N n N hn le_rfl
    have h2 := ((hC _ hzero).trans h0).trans_lt (hN N le_rfl)
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h2
    rw [Real.dist_eq]
    exact abs_lt_of_sq_lt_sq (by simpa using h2) hε.le
  choose u hu using fun x => cauchySeq_tendsto_of_complete (hcauchy x)
  have hUlim : Tendsto U atTop (𝓝 u) := tendsto_pi_nhds.2 hu
  refine ⟨u, fun x hx => ?_, hUlim, fun N n hn => ?_⟩
  · have hc : Tendsto (fun k => U k x) atTop (𝓝 0) := by
      simp only [fun k => hU k hx]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hu x) hc
  · have hlim : Tendsto (fun k => U k - U n) atTop (𝓝 (u - U n)) :=
      hUlim.sub tendsto_const_nhds
    refine (sqSum_le_liminf w L hlim).trans ?_
    refine liminf_le_of_frequently_le' ?_
    refine (eventually_ge_atTop N).frequently.mono fun k hk => hU' N k n hk hn

end ParameterizedWalk
