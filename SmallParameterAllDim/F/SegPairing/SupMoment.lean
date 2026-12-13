import SmallParameterAllDim.F.SegPairing
import SmallParameterAllDim.F.Law

/-!
# F Lemma 2.1, second and third parts (packet PF-SUPM): moments of the sup and of the Hölder seminorm of `L`

F = `source/first-order-every-dimension-2026-10-26.pdf`, Lemma 2.1 (p. 5): for `d ≥ 2`, every `R > 0` and every
`p ≥ 1`, under the law `normLGFLaw d` of the pinned LGF,
`E[(sup_{B̄_R × B̄_R} |L|)^p] < ∞` (`pairSup_moment`, the body of `PairSupMomentStmt d`, `F/Param/Prop71.lean:62`) and
`E[(sup_{a ≠ b} |L(a) - L(b)| / |a - b|^{1/8})^p] < ∞` (`pairHolder_moment`, the body of
`Face.PairHolderMomentsInput d`, `F/Face/Expansion.lean:79`).

Route (own; a chaining bound in the style of Kolmogorov–Čentsov / Revuz–Yor Ch. I Thm (2.1), with moments of the
chaining suprema instead of an almost-sure modulus):

* **Level families** (`famSup`, `fam_moment`, any number `N` of parameters). For a family of point pairs of the box
  `[-R, R]^N` indexed by levels `j`, at distance `≤ B 16^{-j}` and at most `A 16^{Mj}` of them at level `j`, and a
  process with `E|V_q - V_{q'}|^{2k} ≤ K ‖q - q'‖^k` on the box (`k ≥ 2M + 1`), the weighted supremum
  `U = sup_j 2^{j+1} max_{level j} |ΔV|` has `E U^{2k} ≤ Σ_j 4^{k(j+1)} A 16^{Mj} K B^k 16^{-jk} < ∞`
  (`4^k 16^M 16^{-k} ≤ 1/4`).
* **Two families on the base-16 lattice**: parent links `a/16^j ↦ ⌊a/16⌋/16^{j-1}` (`chainSup`, `M = N`) and pairs of
  neighbouring level-`j` points (`nbrSup`, `M = 2N`). Telescoping along parents gives `|V| ≤ U` at every lattice point
  (`abs_le_chainSup`, when `V 0 = 0`), and for `‖q - q'‖ ≤ 16^{-n}` the roundings at every finer level satisfy
  `|V(r_m q) - V(r_m q')| ≤ 2^{-(n+1)} (2U + U')` (`abs_rnd_sub_rnd_holder`): Hölder of order `1/4` on the lattice.
* **The process** is PG-SP's Kolmogorov process at scale `ε = 0` (`F/SegPairing/Kolm.lean`):
  `V(w) = kProc id (0, w) = |x - y| (H(x, y) - ⟨h, φ_*⟩)`, `w = (x, y)`, with moment bounds
  `SegPair.momentBound_kProc`. Pointwise, `L(x, y) = V(x, y) + |x - y| ⟨h, φ_*⟩` and, at the unit pair,
  `⟨h, φ_*⟩ = H(0, e₁) - V(0, e₁)`; `H(0, e₁)` is Gaussian (`FLaw.hasGaussianLaw_segPairing`, PF-LAW), so it has all
  moments.
* **Off the lattice** we use the almost-sure continuity of `L` (`SegPair.ae_continuous_segLenPairing`, PG-SP): `L` at
  any pair is the limit of `L` at the roundings `⌊16^m w⌋ / 16^m`, which are lattice points of the box.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace SmallParameterAllDim.F.SupMoment

open QuantumZipper.KolmD (boxD)

variable {N : ℕ}

/-! ### The base-16 lattice -/

/-- The lattice point `a / 16^j`. -/
def lp (j : ℕ) (a : Fin N → ℤ) : Fin N → ℝ := fun i => (a i : ℝ) / 16 ^ j

/-- The lattice index of the rounding of `q` at level `j`. -/
def fl (j : ℕ) (q : Fin N → ℝ) : Fin N → ℤ := fun i => ⌊(16 : ℝ) ^ j * q i⌋

/-- The parent index `⌊a / 16⌋`. -/
def par (a : Fin N → ℤ) : Fin N → ℤ := fun i => a i / 16

/-- The lattice indices of level `j` in the box `[-R, R]^N`. -/
def idx (N R j : ℕ) : Finset (Fin N → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-((R : ℤ) * 16 ^ j)) ((R : ℤ) * 16 ^ j)

theorem mem_idx {R j : ℕ} {a : Fin N → ℤ} :
    a ∈ idx N R j ↔ ∀ i, |a i| ≤ (R : ℤ) * 16 ^ j := by
  simp only [idx, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

theorem card_idx (R j : ℕ) : ((idx N R j).card : ℝ) ≤ (2 * R + 1) ^ N * ((16 : ℝ) ^ N) ^ j := by
  have hA : (0 : ℤ) ≤ (R : ℤ) * 16 ^ j := by positivity
  have hc : ((idx N R j).card : ℝ) = (2 * ((R : ℝ) * 16 ^ j) + 1) ^ N := by
    rw [idx, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    have h1 : (0 : ℤ) ≤ (R : ℤ) * 16 ^ j + 1 - -((R : ℤ) * 16 ^ j) := by omega
    push_cast
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]; push_cast; ring
  rw [hc, ← pow_mul, mul_comm N j, pow_mul, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ N
  have h1 : (1 : ℝ) ≤ 16 ^ j := one_le_pow₀ (by norm_num)
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  nlinarith

theorem fl_mem_idx {R : ℕ} {q : Fin N → ℝ} (hq : q ∈ boxD R) (j : ℕ) : fl j q ∈ idx N R j := by
  rw [mem_idx]
  intro i
  have h := abs_le.1 (hq i)
  have hp : (0 : ℝ) < 16 ^ j := by positivity
  rw [abs_le]
  refine ⟨Int.le_floor.2 ?_, ?_⟩
  · push_cast; nlinarith
  · have : ⌊(16 : ℝ) ^ j * q i⌋ ≤ ⌊(((R : ℤ) * 16 ^ j : ℤ) : ℝ)⌋ :=
      Int.floor_mono (by push_cast; nlinarith)
    rwa [Int.floor_intCast] at this

theorem lp_mem_boxD {R j : ℕ} {a : Fin N → ℤ} (ha : a ∈ idx N R j) : lp j a ∈ boxD R := by
  intro i
  have hp : (0 : ℝ) < 16 ^ j := by positivity
  have h := (mem_idx.1 ha) i
  simp only [lp]
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  have : ((|a i| : ℤ) : ℝ) ≤ (R : ℝ) * 16 ^ j := by exact_mod_cast h
  rwa [Int.cast_abs] at this

theorem par_mem_idx {R j : ℕ} {a : Fin N → ℤ} (ha : a ∈ idx N R (j + 1)) : par a ∈ idx N R j := by
  rw [mem_idx] at ha ⊢
  intro i
  have h := ha i
  set X : ℤ := (R : ℤ) * 16 ^ j with hX
  have e : (R : ℤ) * 16 ^ (j + 1) = 16 * X := by rw [hX, pow_succ]; ring
  rw [e] at h
  simp only [par]
  rw [abs_le] at h ⊢
  constructor <;> omega

theorem norm_lp_sub_par_le (j : ℕ) (a : Fin N → ℤ) :
    ‖lp (j + 1) a - lp j (par a)‖ ≤ 1 / 16 ^ j := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  simp only [Pi.sub_apply, lp, par, Real.norm_eq_abs]
  have hr0 : (0 : ℤ) ≤ a i % 16 := Int.emod_nonneg _ (by norm_num)
  have hr1 : a i % 16 < 16 := Int.emod_lt_of_pos _ (by norm_num)
  have ha : (a i : ℝ) = 16 * ((a i / 16 : ℤ) : ℝ) + ((a i % 16 : ℤ) : ℝ) := by
    have h : a i % 16 + 16 * (a i / 16) = a i := by omega
    have h' : ((a i % 16 : ℤ) : ℝ) + 16 * ((a i / 16 : ℤ) : ℝ) = a i := by exact_mod_cast h
    linarith
  have hr0' : (0 : ℝ) ≤ ((a i % 16 : ℤ) : ℝ) := by exact_mod_cast hr0
  have hr1' : ((a i % 16 : ℤ) : ℝ) ≤ 16 := by exact_mod_cast hr1.le
  have hp : (0 : ℝ) < 16 ^ j := by positivity
  have e : (a i : ℝ) / 16 ^ (j + 1) - ((a i / 16 : ℤ) : ℝ) / 16 ^ j =
      ((a i % 16 : ℤ) : ℝ) / 16 / 16 ^ j := by
    rw [ha, pow_succ]; field_simp; ring
  rw [e, abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (by linarith) hp.le

theorem norm_lp_zero_le {R : ℕ} {a : Fin N → ℤ} (ha : a ∈ idx N R 0) : ‖lp 0 a - 0‖ ≤ R := by
  rw [sub_zero]
  exact (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg R)).2 fun i => by
    rw [Real.norm_eq_abs]; exact lp_mem_boxD ha i

theorem rnd_mem_boxD {R : ℕ} {q : Fin N → ℝ} (hq : q ∈ boxD R) (n : ℕ) : lp n (fl n q) ∈ boxD R :=
  lp_mem_boxD (fl_mem_idx hq n)

theorem norm_rnd_sub_le (n : ℕ) (q : Fin N → ℝ) : ‖lp n (fl n q) - q‖ ≤ 1 / 16 ^ n := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  simp only [Pi.sub_apply, lp, fl, Real.norm_eq_abs]
  have hp : (0 : ℝ) < 16 ^ n := by positivity
  have h1 := Int.floor_le ((16 : ℝ) ^ n * q i)
  have h2 := Int.lt_floor_add_one ((16 : ℝ) ^ n * q i)
  have e : (⌊(16 : ℝ) ^ n * q i⌋ : ℝ) / 16 ^ n - q i =
      ((⌊(16 : ℝ) ^ n * q i⌋ : ℝ) - 16 ^ n * q i) / 16 ^ n := by field_simp
  rw [e, abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right (by rw [abs_le]; constructor <;> linarith) hp.le

theorem tendsto_rnd (q : Fin N → ℝ) : Tendsto (fun n => lp n (fl n q)) atTop (𝓝 q) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (norm_rnd_sub_le · q) ?_
  have : Tendsto (fun n : ℕ => ((1 : ℝ) / 16) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa [one_div, inv_pow] using this

/-! ### The chaining bound -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The two ends of the chain link at level `j` with index `a`: `(a, 0)` at level `0`, `(a, parent a)` above. -/
def link : ℕ → (Fin N → ℤ) → (Fin N → ℝ) × (Fin N → ℝ)
  | 0, a => (lp 0 a, 0)
  | j + 1, a => (lp (j + 1) a, lp j (par a))

theorem link_mem {R : ℕ} : ∀ {j : ℕ} {a : Fin N → ℤ}, a ∈ idx N R j →
    (link j a).1 ∈ boxD R ∧ (link j a).2 ∈ boxD R
  | 0, _, ha => ⟨lp_mem_boxD ha, fun i => by simp [link]⟩
  | _ + 1, _, ha => ⟨lp_mem_boxD ha, lp_mem_boxD (par_mem_idx ha)⟩

theorem norm_link_le {R : ℕ} : ∀ {j : ℕ} {a : Fin N → ℤ}, a ∈ idx N R j →
    ‖(link j a).1 - (link j a).2‖ ≤ (R + 16) * (1 / 16 ^ j)
  | 0, _, ha => by
      simp only [link, pow_zero, div_one, mul_one]
      exact (norm_lp_zero_le ha).trans (by linarith)
  | j + 1, a, _ => by
      simp only [link]
      refine (norm_lp_sub_par_le j a).trans ?_
      have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
      have hp : (0 : ℝ) < 16 ^ j := by positivity
      rw [pow_succ, mul_one_div, div_le_div_iff₀ hp (by positivity)]
      nlinarith


/-! ### Level families of point pairs and their weighted suprema -/

section Family

variable {ι : ℕ → Type*} [∀ j, Fintype (ι j)]

/-- The largest increment of `V` over the level-`j` pairs of a family. -/
def famMax (V : (Fin N → ℝ) → Ω → ℝ) (pt : ∀ j, ι j → (Fin N → ℝ) × (Fin N → ℝ)) (j : ℕ) (ω : Ω) :
    ℝ≥0∞ :=
  ⨆ i : ι j, ENNReal.ofReal |V (pt j i).1 ω - V (pt j i).2 ω|

/-- The weighted supremum `sup_j 2^{j+1} famMax_j`. -/
def famSup (V : (Fin N → ℝ) → Ω → ℝ) (pt : ∀ j, ι j → (Fin N → ℝ) × (Fin N → ℝ)) (ω : Ω) : ℝ≥0∞ :=
  ⨆ j : ℕ, 2 ^ (j + 1) * famMax V pt j ω

omit [MeasurableSpace Ω] [∀ j, Fintype (ι j)] in
theorem famMax_le_famSup (V : (Fin N → ℝ) → Ω → ℝ) (pt : ∀ j, ι j → (Fin N → ℝ) × (Fin N → ℝ))
    (j : ℕ) (ω : Ω) : famMax V pt j ω ≤ 2⁻¹ ^ (j + 1) * famSup V pt ω := by
  have h : 2 ^ (j + 1) * famMax V pt j ω ≤ famSup V pt ω :=
    le_iSup (fun j : ℕ => 2 ^ (j + 1) * famMax V pt j ω) j
  have e : famMax V pt j ω = 2⁻¹ ^ (j + 1) * (2 ^ (j + 1) * famMax V pt j ω) := by
    rw [← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow, one_mul]
  rw [e]
  gcongr

omit [MeasurableSpace Ω] [∀ j, Fintype (ι j)] in
theorem le_famSup (V : (Fin N → ℝ) → Ω → ℝ) (pt : ∀ j, ι j → (Fin N → ℝ) × (Fin N → ℝ))
    (j : ℕ) (i : ι j) (ω : Ω) :
    ENNReal.ofReal |V (pt j i).1 ω - V (pt j i).2 ω| ≤ 2⁻¹ ^ (j + 1) * famSup V pt ω :=
  (le_iSup (fun i : ι j => ENNReal.ofReal |V (pt j i).1 ω - V (pt j i).2 ω|) i).trans
    (famMax_le_famSup V pt j ω)

theorem aemeasurable_famMax {V : (Fin N → ℝ) → Ω → ℝ} (hV : ∀ q, AEMeasurable (V q) P)
    (pt : ∀ j, ι j → (Fin N → ℝ) × (Fin N → ℝ)) (j : ℕ) : AEMeasurable (famMax V pt j) P := by
  unfold famMax
  exact AEMeasurable.iSup fun i =>
    (continuous_abs.measurable.comp_aemeasurable ((hV _).sub (hV _))).ennreal_ofReal

theorem aemeasurable_famSup {V : (Fin N → ℝ) → Ω → ℝ} (hV : ∀ q, AEMeasurable (V q) P)
    (pt : ∀ j, ι j → (Fin N → ℝ) × (Fin N → ℝ)) : AEMeasurable (famSup V pt) P := by
  unfold famSup
  exact AEMeasurable.iSup fun j => (aemeasurable_famMax hV pt j).const_mul _

/-- One level: `E famMax_j^{2k} ≤ #(level j) · K (B/16^j)^k`. -/
theorem lintegral_famMax_pow_le {V : (Fin N → ℝ) → Ω → ℝ} (hV : ∀ q, AEMeasurable (V q) P)
    {pt : ∀ j, ι j → (Fin N → ℝ) × (Fin N → ℝ)} {R k M : ℕ} (hk : 0 < k) {K A B : ℝ} (hK0 : 0 ≤ K) (hB0 : 0 ≤ B)
    (hmom : ∀ q ∈ boxD R, ∀ q' ∈ boxD R,
      ∫⁻ ω, ENNReal.ofReal (|V q ω - V q' ω| ^ (2 * k)) ∂P ≤ ENNReal.ofReal (K * ‖q - q'‖ ^ k))
    (hpt : ∀ j i, (pt j i).1 ∈ boxD R ∧ (pt j i).2 ∈ boxD R)
    (hdist : ∀ j i, ‖(pt j i).1 - (pt j i).2‖ ≤ B * (1 / 16 ^ j))
    (hcard : ∀ j, (Fintype.card (ι j) : ℝ) ≤ A * ((16 : ℝ) ^ M) ^ j) (j : ℕ) :
    ∫⁻ ω, famMax V pt j ω ^ (2 * k) ∂P ≤
      ENNReal.ofReal (A * ((16 : ℝ) ^ M) ^ j * (K * (B * (1 / 16 ^ j)) ^ k)) := by
  set f : ι j → Ω → ℝ≥0∞ := fun i ω =>
    ENNReal.ofReal (|V (pt j i).1 ω - V (pt j i).2 ω| ^ (2 * k)) with hf
  have hfm : ∀ i, AEMeasurable (f i) P := fun i =>
    ((continuous_abs.measurable.comp_aemeasurable ((hV _).sub (hV _))).pow_const _).ennreal_ofReal
  calc ∫⁻ ω, famMax V pt j ω ^ (2 * k) ∂P ≤ ∫⁻ ω, ∑ i, f i ω ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [famMax, ENNReal.iSup_pow_of_ne_zero (by omega)]
        refine iSup_le fun i => ?_
        rw [← ENNReal.ofReal_pow (abs_nonneg _)]
        exact Finset.single_le_sum (f := fun i => f i ω) (fun _ _ => bot_le) (Finset.mem_univ i)
    _ = ∑ i, ∫⁻ ω, f i ω ∂P := lintegral_finsetSum' _ fun i _ => hfm i
    _ ≤ ∑ _i : ι j, ENNReal.ofReal (K * (B * (1 / 16 ^ j)) ^ k) := by
        refine Finset.sum_le_sum fun i _ => ?_
        obtain ⟨h1, h2⟩ := hpt j i
        refine (hmom _ h1 _ h2).trans (ENNReal.ofReal_le_ofReal ?_)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hdist j i) k) hK0
    _ = ENNReal.ofReal (Fintype.card (ι j) * (K * (B * (1 / 16 ^ j)) ^ k)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hcard j)
          (mul_nonneg hK0 (pow_nonneg (mul_nonneg hB0 (by positivity)) k)))

/-- `4^k 16^M 16^{-k} ≤ 1/4` for `k ≥ 2M + 1`, in the form used for the weighted levels. -/
theorem weight_le {M k : ℕ} (hk : 2 * M + 1 ≤ k) (j : ℕ) :
    (2 : ℝ) ^ ((j + 1) * (2 * k)) * ((16 : ℝ) ^ M) ^ j * (1 / 16 ^ j) ^ k ≤ 4 ^ k * (1 / 4) ^ j := by
  have e1 : (2 : ℝ) ^ ((j + 1) * (2 * k)) = 4 ^ k * ((4 : ℝ) ^ k) ^ j := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1; ring
  have e2 : ((1 : ℝ) / 16 ^ j) ^ k = ((1 / 16 : ℝ) ^ k) ^ j := by
    rw [one_div_pow, one_div_pow, one_div_pow, ← pow_mul, ← pow_mul, mul_comm]
  set r : ℝ := (4 : ℝ) ^ k * 16 ^ M * (1 / 16) ^ k with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 / 4 := by
    have a1 : (1 / 16 : ℝ) ^ k = (1 / 4) ^ k * (1 / 4) ^ k := by rw [← mul_pow]; norm_num
    have a2 : (4 : ℝ) ^ k * (1 / 4) ^ k = 1 := by rw [← mul_pow]; norm_num
    have a3 : r = 16 ^ M * (1 / 4 : ℝ) ^ k := by
      rw [hr, a1]
      calc (4 : ℝ) ^ k * 16 ^ M * ((1 / 4) ^ k * (1 / 4) ^ k)
          = ((4 : ℝ) ^ k * (1 / 4) ^ k) * (16 ^ M * (1 / 4) ^ k) := by ring
        _ = 16 ^ M * (1 / 4 : ℝ) ^ k := by rw [a2, one_mul]
    have a4 : (1 / 4 : ℝ) ^ k ≤ (1 / 4) ^ (2 * M + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have a5 : (16 : ℝ) ^ M * (1 / 4) ^ (2 * M + 1) = 1 / 4 := by
      rw [pow_succ, pow_mul, ← mul_assoc, ← mul_pow]; norm_num
    calc r = 16 ^ M * (1 / 4 : ℝ) ^ k := a3
      _ ≤ 16 ^ M * (1 / 4 : ℝ) ^ (2 * M + 1) := mul_le_mul_of_nonneg_left a4 (by positivity)
      _ = 1 / 4 := a5
  calc (2 : ℝ) ^ ((j + 1) * (2 * k)) * ((16 : ℝ) ^ M) ^ j * (1 / 16 ^ j) ^ k
      = 4 ^ k * r ^ j := by rw [e1, e2, hr, mul_pow, mul_pow]; ring
    _ ≤ 4 ^ k * (1 / 4) ^ j := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr1 j) (by positivity)

/-- **The family moment bound**: if the level-`j` pairs of a family lie in `[-R, R]^N`, are `B/16^j` apart, and
number at most `A 16^{Mj}`, and `E|V_q - V_{q'}|^{2k} ≤ K ‖q - q'‖^k` on the box with `k ≥ 2M + 1`, then the weighted
supremum `sup_j 2^{j+1} famMax_j` has a finite `2k`-th moment. -/
theorem fam_moment {V : (Fin N → ℝ) → Ω → ℝ} (hV : ∀ q, AEMeasurable (V q) P)
    {pt : ∀ j, ι j → (Fin N → ℝ) × (Fin N → ℝ)} {R k M : ℕ} (hk : 2 * M + 1 ≤ k) {K A B : ℝ}
    (hK0 : 0 ≤ K) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hmom : ∀ q ∈ boxD R, ∀ q' ∈ boxD R,
      ∫⁻ ω, ENNReal.ofReal (|V q ω - V q' ω| ^ (2 * k)) ∂P ≤ ENNReal.ofReal (K * ‖q - q'‖ ^ k))
    (hpt : ∀ j i, (pt j i).1 ∈ boxD R ∧ (pt j i).2 ∈ boxD R)
    (hdist : ∀ j i, ‖(pt j i).1 - (pt j i).2‖ ≤ B * (1 / 16 ^ j))
    (hcard : ∀ j, (Fintype.card (ι j) : ℝ) ≤ A * ((16 : ℝ) ^ M) ^ j) :
    ∫⁻ ω, famSup V pt ω ^ (2 * k) ∂P ≠ ∞ := by
  set C₁ : ℝ := 4 ^ k * A * K * B ^ k with hC₁
  have hC₁0 : 0 ≤ C₁ := mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hA0) hK0) (pow_nonneg hB0 k)
  have hm : ∀ j, AEMeasurable (fun ω => (2 ^ (j + 1) * famMax V pt j ω) ^ (2 * k)) P := fun j =>
    ((aemeasurable_famMax hV pt j).const_mul _).pow_const _
  have hlev : ∀ j, ∫⁻ ω, (2 ^ (j + 1) * famMax V pt j ω) ^ (2 * k) ∂P ≤
      ENNReal.ofReal (C₁ * (1 / 4) ^ j) := by
    intro j
    simp_rw [mul_pow]
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))]
    have e : ((2 : ℝ≥0∞) ^ (j + 1)) ^ (2 * k) = ENNReal.ofReal ((2 : ℝ) ^ ((j + 1) * (2 * k))) := by
      rw [← pow_mul, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    rw [e]
    refine (mul_le_mul_of_nonneg_left
      (lintegral_famMax_pow_le hV (by omega) hK0 hB0 hmom hpt hdist hcard j) bot_le).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hw := weight_le (M := M) hk j
    have hc : (0 : ℝ) ≤ A * K * B ^ k := mul_nonneg (mul_nonneg hA0 hK0) (pow_nonneg hB0 k)
    calc (2 : ℝ) ^ ((j + 1) * (2 * k)) *
          (A * ((16 : ℝ) ^ M) ^ j * (K * (B * (1 / 16 ^ j)) ^ k))
        = (A * K * B ^ k) * ((2 : ℝ) ^ ((j + 1) * (2 * k)) * ((16 : ℝ) ^ M) ^ j * (1 / 16 ^ j) ^ k) := by
          rw [mul_pow]; ring
      _ ≤ (A * K * B ^ k) * (4 ^ k * (1 / 4) ^ j) := mul_le_mul_of_nonneg_left hw hc
      _ = C₁ * (1 / 4) ^ j := by rw [hC₁]; ring
  have h1 : ∫⁻ ω, famSup V pt ω ^ (2 * k) ∂P ≤
      ∫⁻ ω, ∑' j : ℕ, (2 ^ (j + 1) * famMax V pt j ω) ^ (2 * k) ∂P := by
    refine lintegral_mono fun ω => ?_
    rw [famSup, ENNReal.iSup_pow_of_ne_zero (by omega)]
    exact iSup_le fun j => ENNReal.le_tsum (f := fun j => (2 ^ (j + 1) * famMax V pt j ω) ^ (2 * k)) j
  rw [lintegral_tsum hm] at h1
  have h2 : ∑' j : ℕ, ∫⁻ ω, (2 ^ (j + 1) * famMax V pt j ω) ^ (2 * k) ∂P ≤
      ENNReal.ofReal C₁ * (1 - ENNReal.ofReal (1 / 4))⁻¹ := by
    rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun j => (hlev j).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul hC₁0, ENNReal.ofReal_pow (by norm_num)]
  refine ne_top_of_le_ne_top ?_ (h1.trans h2)
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 ?_)
  have : ENNReal.ofReal (1 / 4) < 1 := ENNReal.ofReal_lt_one.2 (by norm_num)
  exact (tsub_pos_of_lt this).ne'

end Family

/-! ### The parent chain -/

/-- The parent-link family. -/
def linkFam (N R : ℕ) : ∀ j, ↥(idx N R j) → (Fin N → ℝ) × (Fin N → ℝ) := fun j a => link j a.1

/-- The weighted supremum `U = sup_j 2^{j+1} M_j` of the parent links. -/
def chainSup (V : (Fin N → ℝ) → Ω → ℝ) (R : ℕ) (ω : Ω) : ℝ≥0∞ := famSup V (linkFam N R) ω

theorem sum_inv_two_pow_le_one (n : ℕ) : ∑ j ∈ Finset.range n, (2⁻¹ : ℝ≥0∞) ^ (j + 1) ≤ 1 := by
  calc ∑ j ∈ Finset.range n, (2⁻¹ : ℝ≥0∞) ^ (j + 1) ≤ ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 1) :=
        ENNReal.sum_le_tsum _
    _ = 1 := by
        simp_rw [pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
          inv_inv]
        exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

omit [MeasurableSpace Ω] in
theorem link_le_chainSup (V : (Fin N → ℝ) → Ω → ℝ) {R j : ℕ} {a : Fin N → ℤ} (ha : a ∈ idx N R j)
    (ω : Ω) : ENNReal.ofReal |V (link j a).1 ω - V (link j a).2 ω| ≤ 2⁻¹ ^ (j + 1) * chainSup V R ω :=
  le_famSup V (linkFam N R) j ⟨a, ha⟩ ω

omit [MeasurableSpace Ω] in
/-- **Telescoping along parents**: every lattice point of the box has `|V| ≤ U`. -/
theorem abs_le_chainSup (V : (Fin N → ℝ) → Ω → ℝ) {ω : Ω} (hV0 : V 0 ω = 0) (R : ℕ) :
    ∀ (n : ℕ) (a : Fin N → ℤ), a ∈ idx N R n → ENNReal.ofReal |V (lp n a) ω| ≤ chainSup V R ω := by
  have key : ∀ (n : ℕ) (a : Fin N → ℤ), a ∈ idx N R n → ENNReal.ofReal |V (lp n a) ω| ≤
      (∑ j ∈ Finset.range (n + 1), (2⁻¹ : ℝ≥0∞) ^ (j + 1)) * chainSup V R ω := by
    intro n
    induction n with
    | zero =>
      intro a ha
      have h := link_le_chainSup V ha ω
      simp only [link, hV0, sub_zero] at h
      refine h.trans (le_of_eq ?_)
      simp
    | succ n ih =>
      intro a ha
      have h1 := link_le_chainSup V ha ω
      simp only [link] at h1
      have h2 := ih (par a) (par_mem_idx ha)
      calc ENNReal.ofReal |V (lp (n + 1) a) ω|
          ≤ ENNReal.ofReal (|V (lp (n + 1) a) ω - V (lp n (par a)) ω| + |V (lp n (par a)) ω|) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have := abs_sub_abs_le_abs_sub (V (lp (n + 1) a) ω) (V (lp n (par a)) ω)
            linarith
        _ = ENNReal.ofReal |V (lp (n + 1) a) ω - V (lp n (par a)) ω| +
            ENNReal.ofReal |V (lp n (par a)) ω| := ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
        _ ≤ 2⁻¹ ^ (n + 1 + 1) * chainSup V R ω +
            (∑ j ∈ Finset.range (n + 1), (2⁻¹ : ℝ≥0∞) ^ (j + 1)) * chainSup V R ω := add_le_add h1 h2
        _ = (∑ j ∈ Finset.range (n + 1 + 1), (2⁻¹ : ℝ≥0∞) ^ (j + 1)) * chainSup V R ω := by
            rw [Finset.sum_range_succ _ (n + 1), add_mul, add_comm]
  intro n a ha
  exact (key n a ha).trans (mul_le_of_le_one_left bot_le (sum_inv_two_pow_le_one _))

/-- **The chaining moment bound** (any `N`, any `R`): under `E|V_q - V_{q'}|^{2k} ≤ K ‖q - q'‖^k` on `[-R, R]^N`
with `k ≥ 2N + 1`, the chain supremum `U` has a finite `2k`-th moment. -/
theorem chain_moment {V : (Fin N → ℝ) → Ω → ℝ} (hV : ∀ q, AEMeasurable (V q) P)
    {R k : ℕ} (hk : 2 * N + 1 ≤ k) {K : ℝ} (hK0 : 0 ≤ K)
    (hmom : ∀ q ∈ boxD R, ∀ q' ∈ boxD R,
      ∫⁻ ω, ENNReal.ofReal (|V q ω - V q' ω| ^ (2 * k)) ∂P ≤ ENNReal.ofReal (K * ‖q - q'‖ ^ k)) :
    ∫⁻ ω, chainSup V R ω ^ (2 * k) ∂P ≠ ∞ :=
  fam_moment hV (pt := linkFam N R) (M := N) (A := (2 * R + 1) ^ N) (B := R + 16) hk hK0 (by positivity)
    (by positivity) hmom
    (fun j a => link_mem a.2) (fun j a => norm_link_le a.2)
    (fun j => by rw [Fintype.card_coe]; exact card_idx R j)

theorem aemeasurable_chainSup {V : (Fin N → ℝ) → Ω → ℝ} (hV : ∀ q, AEMeasurable (V q) P) (R : ℕ) :
    AEMeasurable (chainSup V R) P :=
  aemeasurable_famSup hV (linkFam N R)

/-! ### Neighbouring lattice points and the Hölder bound on the lattice -/

/-- The neighbour family: pairs of level-`j` lattice points whose indices differ by at most `1` in every
coordinate (other pairs are replaced by a trivial pair). -/
def nbrFam (N R : ℕ) : ∀ j, ↥(idx N R j) × ↥(idx N R j) → (Fin N → ℝ) × (Fin N → ℝ) := fun j ab =>
  if ∀ i, |ab.1.1 i - ab.2.1 i| ≤ 1 then (lp j ab.1.1, lp j ab.2.1) else (lp j ab.1.1, lp j ab.1.1)

/-- The weighted supremum `U' = sup_j 2^{j+1} E_j` of the neighbour increments. -/
def nbrSup (V : (Fin N → ℝ) → Ω → ℝ) (R : ℕ) (ω : Ω) : ℝ≥0∞ := famSup V (nbrFam N R) ω

theorem norm_lp_sub_lp_le {j : ℕ} {a b : Fin N → ℤ} (h : ∀ i, |a i - b i| ≤ 1) :
    ‖lp j a - lp j b‖ ≤ 1 / 16 ^ j := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  simp only [Pi.sub_apply, lp, Real.norm_eq_abs]
  have hp : (0 : ℝ) < 16 ^ j := by positivity
  rw [← sub_div, abs_div, abs_of_pos hp]
  refine div_le_div_of_nonneg_right ?_ hp.le
  have : ((|a i - b i| : ℤ) : ℝ) ≤ 1 := by exact_mod_cast h i
  rwa [Int.cast_abs, Int.cast_sub] at this

theorem nbr_mem {R j : ℕ} (ab : ↥(idx N R j) × ↥(idx N R j)) :
    (nbrFam N R j ab).1 ∈ boxD R ∧ (nbrFam N R j ab).2 ∈ boxD R := by
  unfold nbrFam
  split_ifs
  · exact ⟨lp_mem_boxD ab.1.2, lp_mem_boxD ab.2.2⟩
  · exact ⟨lp_mem_boxD ab.1.2, lp_mem_boxD ab.1.2⟩

theorem norm_nbr_le {R j : ℕ} (ab : ↥(idx N R j) × ↥(idx N R j)) :
    ‖(nbrFam N R j ab).1 - (nbrFam N R j ab).2‖ ≤ 1 * (1 / 16 ^ j) := by
  unfold nbrFam
  split_ifs with h
  · rw [one_mul]; exact norm_lp_sub_lp_le h
  · simp only [sub_self, norm_zero]; positivity

theorem card_nbr (R j : ℕ) :
    (Fintype.card (↥(idx N R j) × ↥(idx N R j)) : ℝ) ≤
      ((2 * R + 1) ^ N) ^ 2 * ((16 : ℝ) ^ (2 * N)) ^ j := by
  rw [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul]
  have h := card_idx (N := N) R j
  have h0 : (0 : ℝ) ≤ (idx N R j).card := Nat.cast_nonneg _
  calc ((idx N R j).card : ℝ) * (idx N R j).card
      ≤ ((2 * R + 1) ^ N * ((16 : ℝ) ^ N) ^ j) * ((2 * R + 1) ^ N * ((16 : ℝ) ^ N) ^ j) :=
        mul_le_mul h h h0 (by positivity)
    _ = ((2 * R + 1) ^ N) ^ 2 * ((16 : ℝ) ^ (2 * N)) ^ j := by
        rw [show ((16 : ℝ) ^ (2 * N)) = ((16 : ℝ) ^ N) ^ 2 by rw [← pow_mul, mul_comm]]; ring

/-- The neighbour supremum has a finite `2k`-th moment when `k ≥ 4N + 1`. -/
theorem nbr_moment {V : (Fin N → ℝ) → Ω → ℝ} (hV : ∀ q, AEMeasurable (V q) P)
    {R k : ℕ} (hk : 2 * (2 * N) + 1 ≤ k) {K : ℝ} (hK0 : 0 ≤ K)
    (hmom : ∀ q ∈ boxD R, ∀ q' ∈ boxD R,
      ∫⁻ ω, ENNReal.ofReal (|V q ω - V q' ω| ^ (2 * k)) ∂P ≤ ENNReal.ofReal (K * ‖q - q'‖ ^ k)) :
    ∫⁻ ω, nbrSup V R ω ^ (2 * k) ∂P ≠ ∞ :=
  fam_moment hV (pt := nbrFam N R) (M := 2 * N) hk hK0 (by positivity) zero_le_one hmom
    (fun j ab => nbr_mem ab) (fun j ab => norm_nbr_le ab) (fun j => card_nbr R j)

theorem aemeasurable_nbrSup {V : (Fin N → ℝ) → Ω → ℝ} (hV : ∀ q, AEMeasurable (V q) P) (R : ℕ) :
    AEMeasurable (nbrSup V R) P :=
  aemeasurable_famSup hV (nbrFam N R)

/-- Consecutive roundings are parent and child: `fl j q = par (fl (j + 1) q)`. -/
theorem fl_succ (j : ℕ) (q : Fin N → ℝ) : fl j q = par (fl (j + 1) q) := by
  funext i
  simp only [fl, par]
  have h := Int.floor_div_natCast ((16 : ℝ) ^ (j + 1) * q i) 16
  have e : (16 : ℝ) ^ (j + 1) * q i / ((16 : ℕ) : ℝ) = (16 : ℝ) ^ j * q i := by
    push_cast; rw [pow_succ]; field_simp
  rw [e] at h
  rw [h]
  rfl

omit [MeasurableSpace Ω] in
/-- Telescoping between two levels of the rounding of one point: `|V(r_{n+i} q) - V(r_n q)| ≤ 2^{-(n+1)} U`. -/
theorem abs_rnd_sub_rnd_le (V : (Fin N → ℝ) → Ω → ℝ) {R : ℕ} {q : Fin N → ℝ} (hq : q ∈ boxD R)
    (n i : ℕ) (ω : Ω) :
    ENNReal.ofReal |V (lp (n + i) (fl (n + i) q)) ω - V (lp n (fl n q)) ω| ≤
      2⁻¹ ^ (n + 1) * chainSup V R ω := by
  have key : ∀ i : ℕ, ENNReal.ofReal |V (lp (n + i) (fl (n + i) q)) ω - V (lp n (fl n q)) ω| ≤
      2⁻¹ ^ (n + 1) * ((∑ j ∈ Finset.range i, (2⁻¹ : ℝ≥0∞) ^ (j + 1)) * chainSup V R ω) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have h1 := link_le_chainSup V (fl_mem_idx hq (n + i + 1)) ω
      simp only [link, ← fl_succ] at h1
      calc ENNReal.ofReal |V (lp (n + (i + 1)) (fl (n + (i + 1)) q)) ω - V (lp n (fl n q)) ω|
          ≤ ENNReal.ofReal (|V (lp (n + i + 1) (fl (n + i + 1) q)) ω - V (lp (n + i) (fl (n + i) q)) ω| +
              |V (lp (n + i) (fl (n + i) q)) ω - V (lp n (fl n q)) ω|) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← add_assoc]
            exact abs_sub_le _ _ _
        _ = ENNReal.ofReal |V (lp (n + i + 1) (fl (n + i + 1) q)) ω - V (lp (n + i) (fl (n + i) q)) ω| +
              ENNReal.ofReal |V (lp (n + i) (fl (n + i) q)) ω - V (lp n (fl n q)) ω| :=
            ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
        _ ≤ 2⁻¹ ^ (n + i + 1 + 1) * chainSup V R ω +
              2⁻¹ ^ (n + 1) * ((∑ j ∈ Finset.range i, (2⁻¹ : ℝ≥0∞) ^ (j + 1)) * chainSup V R ω) :=
            add_le_add h1 ih
        _ = 2⁻¹ ^ (n + 1) * ((∑ j ∈ Finset.range (i + 1), (2⁻¹ : ℝ≥0∞) ^ (j + 1)) * chainSup V R ω) := by
            rw [Finset.sum_range_succ]; ring
  refine (key i).trans ?_
  gcongr
  exact mul_le_of_le_one_left bot_le (sum_inv_two_pow_le_one _)

theorem abs_floor_sub_floor_le {x y : ℝ} (h : |x - y| ≤ 1) : |⌊x⌋ - ⌊y⌋| ≤ 1 := by
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  have h3 := Int.floor_le y
  have h4 := Int.lt_floor_add_one y
  have h5 := abs_le.1 h
  have a1 : ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) < 2 := by push_cast; linarith
  have a2 : (-2 : ℝ) < ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) := by push_cast; linarith
  have b1 : ⌊x⌋ - ⌊y⌋ < 2 := by exact_mod_cast a1
  have b2 : -2 < ⌊x⌋ - ⌊y⌋ := by exact_mod_cast a2
  rw [abs_le]; constructor <;> omega

omit [MeasurableSpace Ω] in
/-- Two points `16^{-n}`-close have neighbouring level-`n` roundings: `|V(r_n q) - V(r_n q')| ≤ 2^{-(n+1)} U'`. -/
theorem abs_rnd_nbr_le (V : (Fin N → ℝ) → Ω → ℝ) {R : ℕ} {q q' : Fin N → ℝ} (hq : q ∈ boxD R)
    (hq' : q' ∈ boxD R) {n : ℕ} (hqq : ‖q - q'‖ ≤ 1 / 16 ^ n) (ω : Ω) :
    ENNReal.ofReal |V (lp n (fl n q)) ω - V (lp n (fl n q')) ω| ≤ 2⁻¹ ^ (n + 1) * nbrSup V R ω := by
  have hadj : ∀ i, |fl n q i - fl n q' i| ≤ 1 := by
    intro i
    refine abs_floor_sub_floor_le ?_
    have hp : (0 : ℝ) < 16 ^ n := by positivity
    have := (norm_le_pi_norm (q - q') i).trans hqq
    rw [Pi.sub_apply, Real.norm_eq_abs] at this
    rw [← mul_sub, abs_mul, abs_of_pos hp]
    calc 16 ^ n * |q i - q' i| ≤ 16 ^ n * (1 / 16 ^ n) := mul_le_mul_of_nonneg_left this hp.le
      _ = 1 := by field_simp
  have h := le_famSup V (nbrFam N R) n (⟨fl n q, fl_mem_idx hq n⟩, ⟨fl n q', fl_mem_idx hq' n⟩) ω
  simp only [nbrFam, hadj, implies_true, ↓reduceIte] at h
  exact h

omit [MeasurableSpace Ω] in
/-- **The Hölder bound on the lattice**: if `‖q - q'‖ ≤ 16^{-n}` then at every finer level `m = n + i`,
`|V(r_m q) - V(r_m q')| ≤ 2^{-(n+1)} (2U + U')`. -/
theorem abs_rnd_sub_rnd_holder (V : (Fin N → ℝ) → Ω → ℝ) {R : ℕ} {q q' : Fin N → ℝ} (hq : q ∈ boxD R)
    (hq' : q' ∈ boxD R) {n : ℕ} (hqq : ‖q - q'‖ ≤ 1 / 16 ^ n) (i : ℕ) (ω : Ω) :
    ENNReal.ofReal |V (lp (n + i) (fl (n + i) q)) ω - V (lp (n + i) (fl (n + i) q')) ω| ≤
      2⁻¹ ^ (n + 1) * (2 * chainSup V R ω + nbrSup V R ω) := by
  have h1 := abs_rnd_sub_rnd_le V hq n i ω
  have h2 := abs_rnd_nbr_le V hq hq' hqq ω
  have h3 := abs_rnd_sub_rnd_le V hq' n i ω
  set A := V (lp (n + i) (fl (n + i) q)) ω
  set B := V (lp n (fl n q)) ω
  set C := V (lp n (fl n q')) ω
  set D := V (lp (n + i) (fl (n + i) q')) ω
  calc ENNReal.ofReal |A - D| ≤ ENNReal.ofReal (|A - B| + |B - C| + |D - C|) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e : A - D = (A - B) + (B - C) - (D - C) := by ring
        rw [e]
        exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = ENNReal.ofReal |A - B| + ENNReal.ofReal |B - C| + ENNReal.ofReal |D - C| := by
        rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _),
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    _ ≤ 2⁻¹ ^ (n + 1) * chainSup V R ω + 2⁻¹ ^ (n + 1) * nbrSup V R ω +
          2⁻¹ ^ (n + 1) * chainSup V R ω := add_le_add (add_le_add h1 h2) h3
    _ = 2⁻¹ ^ (n + 1) * (2 * chainSup V R ω + nbrSup V R ω) := by ring
end SmallParameterAllDim.F.SupMoment

/-! ### The segment pairing at scale `ε = 0` -/

namespace SmallParameterAllDim.F.SupMoment

open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)
open SmallParameterAllDim.F.SegPair (kProc wX wY wOf refTest)
open QuantumZipper.KolmD (boxD)

variable {d : ℕ}

/-- `V(w) = |x - y| (H(x, y) - ⟨g, φ_*⟩)`, `w = (x, y)`: PG-SP's Kolmogorov process at `ε = 0`. -/
def vProc (w : Fin (d + d) → ℝ) (g : DistRd d) : ℝ := kProc (id : DistRd d → DistRd d) (Fin.cons 0 w) g

theorem vProc_eq (w : Fin (d + d) → ℝ) (g : DistRd d) :
    vProc w g = dist (wX w) (wY w) * (segPairing g (wX w) (wY w) - g (refTest d)) := by
  rw [vProc, SegPair.kProc_cons_zero]
  rfl

theorem segLenPairing_wX_wY (w : Fin (d + d) → ℝ) (g : DistRd d) :
    segLenPairing g (wX w) (wY w) = vProc w g + dist (wX w) (wY w) * g (refTest d) := by
  rw [vProc_eq, segLenPairing]
  ring

theorem vProc_zero (g : DistRd d) : vProc 0 g = 0 := by
  have e : wX (0 : Fin (d + d) → ℝ) = wY 0 := by simp [wX, wY]
  rw [vProc_eq, e, dist_self, zero_mul]

theorem cons_zero_mem_boxD {R : ℕ} {w : Fin (d + d) → ℝ} (hw : w ∈ boxD R) :
    (Fin.cons 0 w : Fin (d + d + 1) → ℝ) ∈ boxD R := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simpa using hw j

theorem norm_cons_zero_sub_le (w w' : Fin (d + d) → ℝ) :
    ‖(Fin.cons 0 w : Fin (d + d + 1) → ℝ) - Fin.cons 0 w'‖ ≤ ‖w - w'‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · have := norm_le_pi_norm (w - w') j
    simpa [Fin.cons_succ] using this

/-- The moment bounds of `V` on boxes (`SegPair.momentBound_kProc` on the slice `ε = 0`). -/
theorem momentBound_vProc (hd : 2 ≤ d) (k R : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ w ∈ boxD R, ∀ w' ∈ boxD R,
      ∫⁻ g, ENNReal.ofReal (|vProc w g - vProc w' g| ^ (2 * k)) ∂(normLGFLaw d) ≤
        ENNReal.ofReal (K * ‖w - w'‖ ^ k) := by
  obtain ⟨hP, hid, -⟩ := normLGFLaw_spec_holds d hd
  obtain ⟨K, hK0, hK⟩ := SegPair.momentBound_kProc (P := normLGFLaw d) (h := id) hd hid.1 k R
  refine ⟨K, hK0, fun w hw w' hw' => ?_⟩
  refine (hK _ (cons_zero_mem_boxD hw) _ (cons_zero_mem_boxD hw')).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_cons_zero_sub_le w w') k) hK0))

theorem aemeasurable_vProc (hd : 2 ≤ d) (w : Fin (d + d) → ℝ) :
    AEMeasurable (vProc w) (normLGFLaw d) := by
  obtain ⟨hP, hid, -⟩ := normLGFLaw_spec_holds d hd
  exact SegPair.aemeasurable_kProc (P := normLGFLaw d) (h := id) hd hid.1 _

/-- The unit pair `(0, e₁)` as a level-0 lattice point. -/
def unitIdx (d : ℕ) : Fin (d + d) → ℤ :=
  Fin.append (fun _ : Fin d => (0 : ℤ)) (fun i : Fin d => if (i : ℕ) = 0 then 1 else 0)

theorem lp_unitIdx : lp 0 (unitIdx d) = wOf (0 : Rd d) (e₁ d) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [lp, unitIdx, SegPair.wOf, Fin.append_left]
  · simp only [lp, unitIdx, SegPair.wOf, Fin.append_right, HigherDimLFPP.e₁, pow_zero, div_one]
    split_ifs <;> simp

theorem unitIdx_mem {R : ℕ} (hR : 1 ≤ R) : unitIdx d ∈ idx (d + d) R 0 := by
  rw [mem_idx]
  intro i
  have hR' : (1 : ℤ) ≤ R := by exact_mod_cast hR
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [unitIdx, Fin.append_left, abs_zero, pow_zero, mul_one]; omega
  · simp only [unitIdx, Fin.append_right, pow_zero, mul_one]
    split_ifs <;> simp [hR']

theorem dist_zero_e₁ (hd : 2 ≤ d) : dist (0 : Rd d) (e₁ d) = 1 := by
  rw [dist_eq_norm, zero_sub, norm_neg, HigherDimLFPP.norm_e₁ (by omega)]

theorem wOf_mem_boxD {R : ℝ} {Rn : ℕ} (hRn : R ≤ Rn) {x y : Rd d} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    wOf x y ∈ boxD Rn := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [SegPair.wOf, Fin.append_left]
    have := PiLp.norm_apply_le x j
    rw [Real.norm_eq_abs] at this
    linarith
  · simp only [SegPair.wOf, Fin.append_right]
    have := PiLp.norm_apply_le y j
    rw [Real.norm_eq_abs] at this
    linarith

/-- The reference value `c = ⟨g, φ_*⟩ = H(0, e₁) - V(0, e₁)` is bounded by `|H(0, e₁)| + U`. -/
theorem ofReal_abs_refTest_le (hd : 2 ≤ d) (g : DistRd d) {Rn : ℕ} (hRn1 : 1 ≤ Rn) :
    ENNReal.ofReal |g (refTest d)| ≤ ENNReal.ofReal |segPairing g 0 (e₁ d)| + chainSup vProc Rn g := by
  have hV : ENNReal.ofReal |vProc (wOf 0 (e₁ d)) g| ≤ chainSup vProc Rn g := by
    rw [← lp_unitIdx]
    exact abs_le_chainSup vProc (vProc_zero g) Rn 0 _ (unitIdx_mem hRn1)
  have hid := segLenPairing_wX_wY (wOf 0 (e₁ d)) g
  rw [SegPair.wX_wOf, SegPair.wY_wOf, dist_zero_e₁ hd, one_mul, segLenPairing, dist_zero_e₁ hd,
    one_mul] at hid
  have e : g (refTest d) = segPairing g 0 (e₁ d) - vProc (wOf 0 (e₁ d)) g := by rw [hid]; ring
  calc ENNReal.ofReal |g (refTest d)|
      ≤ ENNReal.ofReal (|segPairing g 0 (e₁ d)| + |vProc (wOf 0 (e₁ d)) g|) := by
        rw [e]; exact ENNReal.ofReal_le_ofReal (abs_sub _ _)
    _ = ENNReal.ofReal |segPairing g 0 (e₁ d)| + ENNReal.ofReal |vProc (wOf 0 (e₁ d)) g| :=
        ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ _ := add_le_add le_rfl hV

/-- **The deterministic bound**: if `L_g` is continuous, then on `B̄_R × B̄_R`
`|L_g(x, y)| ≤ U + (2R + 1)(|H(0, e₁)| + U)`, `U` the chain supremum of `V` on the box `[-Rn, Rn]^{2d}`. -/
theorem ofReal_abs_segLenPairing_le (hd : 2 ≤ d) {g : DistRd d}
    (hc : Continuous fun q : Rd d × Rd d => segLenPairing g q.1 q.2) {R : ℝ} {Rn : ℕ}
    (hRn : R + 1 ≤ Rn) {x y : Rd d} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ENNReal.ofReal |segLenPairing g x y| ≤ chainSup vProc Rn g +
      ENNReal.ofReal (2 * R + 1) * (ENNReal.ofReal |segPairing g 0 (e₁ d)| + chainSup vProc Rn g) := by
  set U := chainSup vProc Rn g with hU
  have hR0 : 0 ≤ R := (norm_nonneg x).trans hx
  have hRn1 : 1 ≤ Rn := by
    have : (1 : ℝ) ≤ Rn := by linarith
    exact_mod_cast this
  set c := g (refTest d) with hcdef
  have hcU : ENNReal.ofReal |c| ≤ ENNReal.ofReal |segPairing g 0 (e₁ d)| + U :=
    ofReal_abs_refTest_le hd g hRn1
  -- approximation by lattice points
  set w := wOf x y with hw
  have hwb : w ∈ boxD Rn := wOf_mem_boxD (by linarith) hx hy
  set wn : ℕ → Fin (d + d) → ℝ := fun n => lp n (fl n w) with hwn
  have hpair : Tendsto (fun n => (wX (wn n), wY (wn n))) atTop (𝓝 (x, y)) := by
    have h1 := (SegPair.continuous_wX.tendsto w).comp (tendsto_rnd w)
    have h2 := (SegPair.continuous_wY.tendsto w).comp (tendsto_rnd w)
    rw [hw, SegPair.wX_wOf] at h1
    rw [hw, SegPair.wY_wOf] at h2
    exact h1.prodMk_nhds h2
  have hcont : Continuous fun q : Rd d × Rd d => ENNReal.ofReal |segLenPairing g q.1 q.2| :=
    ENNReal.continuous_ofReal.comp (continuous_abs.comp hc)
  have hL0 := (hcont.tendsto (x, y)).comp hpair
  have hL : Tendsto (fun n => ENNReal.ofReal |segLenPairing g (wX (wn n)) (wY (wn n))|) atTop
      (𝓝 (ENNReal.ofReal |segLenPairing g x y|)) := hL0
  have hdist0 := hpair.fst_nhds.dist hpair.snd_nhds
  have hdist : Tendsto (fun n => dist (wX (wn n)) (wY (wn n))) atTop (𝓝 (dist x y)) := hdist0
  have hxy : dist x y ≤ 2 * R := (dist_le_norm_add_norm x y).trans (by linarith)
  have hev : ∀ᶠ n in atTop, dist (wX (wn n)) (wY (wn n)) ≤ 2 * R + 1 :=
    (hdist.eventually (gt_mem_nhds (show dist x y < 2 * R + 1 by linarith))).mono fun n hn => hn.le
  refine le_of_tendsto hL (hev.mono fun n hn => ?_)
  have hVn : ENNReal.ofReal |vProc (wn n) g| ≤ U :=
    abs_le_chainSup vProc (vProc_zero g) Rn n _ (fl_mem_idx hwb n)
  rw [segLenPairing_wX_wY]
  calc ENNReal.ofReal |vProc (wn n) g + dist (wX (wn n)) (wY (wn n)) * c|
      ≤ ENNReal.ofReal (|vProc (wn n) g| + (2 * R + 1) * |c|) := by
        refine ENNReal.ofReal_le_ofReal ((abs_add_le _ _).trans (add_le_add le_rfl ?_))
        rw [abs_mul, abs_of_nonneg dist_nonneg]
        exact mul_le_mul_of_nonneg_right hn (abs_nonneg _)
    _ = ENNReal.ofReal |vProc (wn n) g| + ENNReal.ofReal (2 * R + 1) * ENNReal.ofReal |c| := by
        rw [ENNReal.ofReal_add (abs_nonneg _) (by positivity), ENNReal.ofReal_mul (by linarith)]
    _ ≤ U + ENNReal.ofReal (2 * R + 1) * (ENNReal.ofReal |segPairing g 0 (e₁ d)| + U) := by
        gcongr

/-- `u^p ≤ 1 + u^m` for `0 ≤ p ≤ m`. -/
theorem rpow_le_one_add_pow (u : ℝ≥0∞) {p : ℝ} (hp0 : 0 ≤ p) {m : ℕ} (hpm : p ≤ m) :
    u ^ p ≤ 1 + u ^ m := by
  rcases le_total u 1 with h | h
  · exact (ENNReal.rpow_le_one h hp0).trans le_self_add
  · calc u ^ p ≤ u ^ (m : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le h hpm
      _ = u ^ m := ENNReal.rpow_natCast u m
      _ ≤ 1 + u ^ m := le_add_self


theorem norm_wOf_sub_le (x y x' y' : Rd d) : ‖wOf x y - wOf x' y'‖ ≤ dist (x, y) (x', y') := by
  refine (pi_norm_le_iff_of_nonneg dist_nonneg).2 fun i => ?_
  rw [Prod.dist_eq]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Pi.sub_apply, SegPair.wOf, Fin.append_left]
    have := PiLp.norm_apply_le (x - x') j
    rw [← dist_eq_norm] at this
    simpa using this.trans (le_max_left _ _)
  · simp only [Pi.sub_apply, SegPair.wOf, Fin.append_right]
    have := PiLp.norm_apply_le (y - y') j
    rw [← dist_eq_norm] at this
    simpa using this.trans (le_max_right _ _)

theorem le_rpow_eighth {t δ : ℝ} (ht : 0 ≤ t) (h : t ^ 8 ≤ δ) : t ≤ δ ^ (1 / 8 : ℝ) := by
  calc t = (t ^ 8) ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; norm_num
    _ ≤ δ ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)

/-- **The deterministic Hölder bound**: if `L_g` is continuous, then for distinct pairs `a ≠ b` of `B̄_R × B̄_R`,
`|L_g(a) - L_g(b)| / |a - b|^{1/8} ≤ 4Φ + 2U + U' + 2(|H(0, e₁)| + U)`, with `Φ` the right side of
`ofReal_abs_segLenPairing_le`, `U` the parent-chain and `U'` the neighbour supremum of `V` on `[-Rn, Rn]^{2d}`. -/
theorem ofReal_holder_le (hd : 2 ≤ d) {g : DistRd d}
    (hc : Continuous fun q : Rd d × Rd d => segLenPairing g q.1 q.2) {R : ℝ} {Rn : ℕ}
    (hRn : R + 1 ≤ Rn) {a b : Rd d × Rd d} (ha1 : ‖a.1‖ ≤ R) (ha2 : ‖a.2‖ ≤ R) (hb1 : ‖b.1‖ ≤ R)
    (hb2 : ‖b.2‖ ≤ R) (hab : a ≠ b) :
    ENNReal.ofReal (|segLenPairing g a.1 a.2 - segLenPairing g b.1 b.2| / dist a b ^ (1 / 8 : ℝ)) ≤
      4 * (chainSup vProc Rn g + ENNReal.ofReal (2 * R + 1) *
          (ENNReal.ofReal |segPairing g 0 (e₁ d)| + chainSup vProc Rn g)) +
        (2 * chainSup vProc Rn g + nbrSup vProc Rn g +
          2 * (ENNReal.ofReal |segPairing g 0 (e₁ d)| + chainSup vProc Rn g)) := by
  set U := chainSup vProc Rn g with hU
  set U' := nbrSup vProc Rn g with hU'
  set Hn := ENNReal.ofReal |segPairing g 0 (e₁ d)| with hHn
  set Φ := U + ENNReal.ofReal (2 * R + 1) * (Hn + U) with hΦ
  obtain ⟨x, y⟩ := a
  obtain ⟨x', y'⟩ := b
  simp only at ha1 ha2 hb1 hb2 ⊢
  have hR0 : 0 ≤ R := (norm_nonneg x).trans ha1
  have hRn1 : 1 ≤ Rn := by
    have : (1 : ℝ) ≤ Rn := by linarith
    exact_mod_cast this
  set δ := dist (x, y) (x', y') with hδ
  have hδ0 : 0 < δ := dist_pos.2 hab
  have hδx : dist x x' ≤ δ := by rw [hδ, Prod.dist_eq]; exact le_max_left _ _
  have hδy : dist y y' ≤ δ := by rw [hδ, Prod.dist_eq]; exact le_max_right _ _
  have hr0 : 0 < δ ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hδ0 _
  set ΔL := segLenPairing g x y - segLenPairing g x' y' with hΔL
  rcases le_or_gt (1 / 16) δ with hbig | hsmall
  · -- far pairs: the sup bound twice
    have hA := ofReal_abs_segLenPairing_le hd hc hRn ha1 ha2
    have hB := ofReal_abs_segLenPairing_le hd hc hRn hb1 hb2
    have hhalf : 1 / 2 ≤ δ ^ (1 / 8 : ℝ) := le_rpow_eighth (by norm_num) (by linarith)
    have h1 : |ΔL| / δ ^ (1 / 8 : ℝ) ≤ 2 * (|segLenPairing g x y| + |segLenPairing g x' y'|) := by
      rw [div_le_iff₀ hr0]
      have := abs_sub (segLenPairing g x y) (segLenPairing g x' y')
      nlinarith [abs_nonneg ΔL, abs_nonneg (segLenPairing g x y), abs_nonneg (segLenPairing g x' y')]
    calc ENNReal.ofReal (|ΔL| / δ ^ (1 / 8 : ℝ))
        ≤ ENNReal.ofReal (2 * (|segLenPairing g x y| + |segLenPairing g x' y'|)) :=
          ENNReal.ofReal_le_ofReal h1
      _ = 2 * (ENNReal.ofReal |segLenPairing g x y| + ENNReal.ofReal |segLenPairing g x' y'|) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
            ENNReal.ofReal_ofNat]
      _ ≤ 2 * (Φ + Φ) := by gcongr
      _ = 4 * Φ := by ring
      _ ≤ _ := le_self_add
  · -- close pairs: the lattice Hölder bound at the scale `16^{-n} ≈ δ`
    have hex : ∃ n : ℕ, (1 / 16 : ℝ) ^ (n + 1) < δ := by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ0 (by norm_num : (1 / 16 : ℝ) < 1)
      exact ⟨n, lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)) hn⟩
    classical
    set n := Nat.find hex with hn
    have hn1 : (1 / 16 : ℝ) ^ (n + 1) < δ := Nat.find_spec hex
    have hn2 : δ ≤ 1 / 16 ^ n := by
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · rw [h0, pow_zero]; linarith
      · obtain ⟨n', hn'⟩ := Nat.exists_eq_add_of_le hpos
        have := Nat.find_min hex (show n' < n by omega)
        rw [not_lt] at this
        rw [one_div_pow] at this
        rwa [show n = n' + 1 by omega]
    have hc0 : ENNReal.ofReal |g (refTest d)| ≤ Hn + U := ofReal_abs_refTest_le hd g hRn1
    set c := g (refTest d) with hcdef
    set w := wOf x y with hw
    set w' := wOf x' y' with hw'
    have hwb : w ∈ boxD Rn := wOf_mem_boxD (by linarith) ha1 ha2
    have hwb' : w' ∈ boxD Rn := wOf_mem_boxD (by linarith) hb1 hb2
    have hww : ‖w - w'‖ ≤ 1 / 16 ^ n := (norm_wOf_sub_le x y x' y').trans hn2
    set pm : ℕ → Fin (d + d) → ℝ := fun m => lp m (fl m w) with hpm
    set pm' : ℕ → Fin (d + d) → ℝ := fun m => lp m (fl m w') with hpm'
    have hpair : Tendsto (fun m => (wX (pm m), wY (pm m))) atTop (𝓝 (x, y)) := by
      have h1 := (SegPair.continuous_wX.tendsto w).comp (tendsto_rnd w)
      have h2 := (SegPair.continuous_wY.tendsto w).comp (tendsto_rnd w)
      rw [hw, SegPair.wX_wOf] at h1
      rw [hw, SegPair.wY_wOf] at h2
      exact h1.prodMk_nhds h2
    have hpair' : Tendsto (fun m => (wX (pm' m), wY (pm' m))) atTop (𝓝 (x', y')) := by
      have h1 := (SegPair.continuous_wX.tendsto w').comp (tendsto_rnd w')
      have h2 := (SegPair.continuous_wY.tendsto w').comp (tendsto_rnd w')
      rw [hw', SegPair.wX_wOf] at h1
      rw [hw', SegPair.wY_wOf] at h2
      exact h1.prodMk_nhds h2
    have hcd : Continuous fun q : (Rd d × Rd d) × (Rd d × Rd d) =>
        ENNReal.ofReal |segLenPairing g q.1.1 q.1.2 - segLenPairing g q.2.1 q.2.2| :=
      ENNReal.continuous_ofReal.comp (continuous_abs.comp
        ((hc.comp continuous_fst).sub (hc.comp continuous_snd)))
    have hL0 := (hcd.tendsto ((x, y), (x', y'))).comp (hpair.prodMk_nhds hpair')
    have hL : Tendsto (fun m => ENNReal.ofReal |segLenPairing g (wX (pm m)) (wY (pm m)) -
        segLenPairing g (wX (pm' m)) (wY (pm' m))|) atTop (𝓝 (ENNReal.ofReal |ΔL|)) := hL0
    set K0 := 2⁻¹ ^ (n + 1) * (2 * U + U') with hK0
    have hD0 := ((hpair.fst_nhds.dist hpair.snd_nhds).sub (hpair'.fst_nhds.dist hpair'.snd_nhds)).abs
    have hD : Tendsto (fun m => |dist (wX (pm m)) (wY (pm m)) - dist (wX (pm' m)) (wY (pm' m))|) atTop
        (𝓝 |dist x y - dist x' y'|) := hD0
    have hRt : Tendsto (fun m => K0 + ENNReal.ofReal |dist (wX (pm m)) (wY (pm m)) -
        dist (wX (pm' m)) (wY (pm' m))| * ENNReal.ofReal |c|) atTop
        (𝓝 (K0 + ENNReal.ofReal |dist x y - dist x' y'| * ENNReal.ofReal |c|)) :=
      tendsto_const_nhds.add (ENNReal.Tendsto.mul_const
        ((ENNReal.continuous_ofReal.tendsto _).comp hD) (Or.inr ENNReal.ofReal_ne_top))
    have hlim : ENNReal.ofReal |ΔL| ≤ K0 + ENNReal.ofReal |dist x y - dist x' y'| * ENNReal.ofReal |c| := by
      refine le_of_tendsto_of_tendsto hL hRt (eventually_atTop.2 ⟨n, fun m hm => ?_⟩)
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hm
      have hV := abs_rnd_sub_rnd_holder vProc hwb hwb' hww i g
      beta_reduce
      rw [segLenPairing_wX_wY, segLenPairing_wX_wY]
      set Dm := dist (wX (pm (n + i))) (wY (pm (n + i))) - dist (wX (pm' (n + i))) (wY (pm' (n + i)))
      calc ENNReal.ofReal |vProc (pm (n + i)) g + dist (wX (pm (n + i))) (wY (pm (n + i))) * c -
            (vProc (pm' (n + i)) g + dist (wX (pm' (n + i))) (wY (pm' (n + i))) * c)|
          ≤ ENNReal.ofReal (|vProc (pm (n + i)) g - vProc (pm' (n + i)) g| + |Dm| * |c|) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← abs_mul]
            refine le_of_eq_of_le ?_ (abs_add_le _ _)
            congr 1; ring
        _ = ENNReal.ofReal |vProc (pm (n + i)) g - vProc (pm' (n + i)) g| +
              ENNReal.ofReal |Dm| * ENNReal.ofReal |c| := by
            rw [ENNReal.ofReal_add (abs_nonneg _) (by positivity), ENNReal.ofReal_mul (abs_nonneg _)]
        _ ≤ K0 + ENNReal.ofReal |Dm| * ENNReal.ofReal |c| := add_le_add hV le_rfl
    -- the scale comparisons
    have hpow : (2⁻¹ : ℝ≥0∞) ^ (n + 1) ≤ ENNReal.ofReal (δ ^ (1 / 8 : ℝ)) := by
      have e : (2⁻¹ : ℝ≥0∞) ^ (n + 1) = ENNReal.ofReal ((1 / 2) ^ (n + 1)) := by
        rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num),
          ENNReal.ofReal_ofNat]
      rw [e]
      refine ENNReal.ofReal_le_ofReal (le_rpow_eighth (by positivity) ?_)
      refine le_trans (le_of_eq ?_) (le_trans (pow_le_pow_left₀ (by norm_num)
        (show (1 / 256 : ℝ) ≤ 1 / 16 by norm_num) (n + 1)) hn1.le)
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hdd : |dist x y - dist x' y'| ≤ 2 * δ ^ (1 / 8 : ℝ) := by
      have h1 := dist_dist_dist_le x y x' y'
      rw [Real.dist_eq] at h1
      have h2 : δ ≤ δ ^ (1 / 8 : ℝ) :=
        le_rpow_eighth hδ0.le (pow_le_of_le_one hδ0.le (by linarith) (by norm_num))
      linarith
    have hmain : ENNReal.ofReal |ΔL| ≤ (2 * U + U' + 2 * ENNReal.ofReal |c|) *
        ENNReal.ofReal (δ ^ (1 / 8 : ℝ)) := by
      refine hlim.trans ?_
      calc K0 + ENNReal.ofReal |dist x y - dist x' y'| * ENNReal.ofReal |c|
          ≤ ENNReal.ofReal (δ ^ (1 / 8 : ℝ)) * (2 * U + U') +
              ENNReal.ofReal (2 * δ ^ (1 / 8 : ℝ)) * ENNReal.ofReal |c| := by
            rw [hK0]
            gcongr
        _ = (2 * U + U' + 2 * ENNReal.ofReal |c|) * ENNReal.ofReal (δ ^ (1 / 8 : ℝ)) := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring
    rw [ENNReal.ofReal_div_of_pos hr0]
    refine (ENNReal.div_le_of_le_mul hmain).trans ?_
    refine le_trans ?_ le_add_self
    gcongr

/-- **Integration**: `∫ (c (U + U' + Hn))^p < ∞` when `U, U'` have finite `m`-th moments (`p ≤ m`) and `Hn` a finite
`p`-th moment, on a probability space. -/
theorem lintegral_rpow_ne_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U U' Hn : Ω → ℝ≥0∞} (hU' : AEMeasurable U' P) (hHn : AEMeasurable Hn P)
    {p : ℝ} (hp : 1 ≤ p) {m : ℕ} (hpm : p ≤ m) (h1 : ∫⁻ ω, U ω ^ m ∂P ≠ ∞)
    (h2 : ∫⁻ ω, U' ω ^ m ∂P ≠ ∞) (h3 : ∫⁻ ω, Hn ω ^ p ∂P ≠ ∞) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    ∫⁻ ω, (c * (U ω + U' ω + Hn ω)) ^ p ∂P ≠ ∞ := by
  have hp0 : 0 ≤ p := by linarith
  have hm1 : ∀ {f : Ω → ℝ≥0∞}, ∫⁻ ω, f ω ^ m ∂P ≠ ∞ → ∫⁻ ω, f ω ^ p ∂P ≠ ∞ := by
    intro f hf
    refine ne_top_of_le_ne_top ?_ (lintegral_mono fun ω => rpow_le_one_add_pow (f ω) hp0 hpm)
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hf⟩
  have hpw : ∀ {f : Ω → ℝ≥0∞}, AEMeasurable f P → AEMeasurable (fun ω => f ω ^ p) P :=
    fun hf => hf.pow_const p
  set a : ℝ≥0∞ := 2 ^ (p - 1) with ha
  have ha' : a ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top
  have hpt : ∀ ω, (c * (U ω + U' ω + Hn ω)) ^ p ≤
      c ^ p * (a * (a * (U ω ^ p + U' ω ^ p) + Hn ω ^ p)) := by
    intro ω
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0]
    gcongr
    refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp).trans ?_
    gcongr
    exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hpt)
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0 hc), lintegral_const_mul' _ _ ha',
    lintegral_add_right' _ (hpw hHn), lintegral_const_mul' _ _ ha', lintegral_add_right' _ (hpw hU')]
  refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0 hc) (ENNReal.mul_ne_top ha' ?_)
  refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ha' (ENNReal.add_ne_top.2 ⟨hm1 h1, hm1 h2⟩), h3⟩

/-- The common setup: box size, moment exponent, the three random variables and their moments. -/
theorem setup (hd : 2 ≤ d) (R p : ℝ) (hp : 1 ≤ p) :
    ∃ Rn k : ℕ, R + 1 ≤ Rn ∧ p ≤ (2 * k : ℕ) ∧
      AEMeasurable (chainSup vProc Rn) (normLGFLaw d) ∧
      AEMeasurable (nbrSup vProc Rn) (normLGFLaw d) ∧
      AEMeasurable (fun g : DistRd d => ENNReal.ofReal |segPairing g 0 (e₁ d)|) (normLGFLaw d) ∧
      ∫⁻ g, chainSup vProc Rn g ^ (2 * k) ∂(normLGFLaw d) ≠ ∞ ∧
      ∫⁻ g, nbrSup vProc Rn g ^ (2 * k) ∂(normLGFLaw d) ≠ ∞ ∧
      ∫⁻ g, ENNReal.ofReal |segPairing g 0 (e₁ d)| ^ p ∂(normLGFLaw d) ≠ ∞ := by
  obtain ⟨hP, hid, -⟩ := normLGFLaw_spec_holds d hd
  refine ⟨⌈R⌉₊ + 1, 2 * (2 * (d + d)) + 1 + ⌈p⌉₊, ?_, ?_, ?_⟩
  · push_cast; linarith [Nat.le_ceil R]
  · push_cast; linarith [Nat.le_ceil p]
  obtain ⟨K, hK0, hK⟩ := momentBound_vProc hd (2 * (2 * (d + d)) + 1 + ⌈p⌉₊) (⌈R⌉₊ + 1)
  have hHmem : MemLp (fun g : DistRd d => segPairing g 0 (e₁ d)) (ENNReal.ofReal p) (normLGFLaw d) :=
    (FLaw.hasGaussianLaw_segPairing hd hid).1.memLp ENNReal.ofReal_ne_top
  have hHm : AEMeasurable (fun g : DistRd d => ENNReal.ofReal |segPairing g 0 (e₁ d)|) (normLGFLaw d) :=
    (continuous_abs.measurable.comp_aemeasurable hHmem.1.aemeasurable).ennreal_ofReal
  refine ⟨aemeasurable_chainSup (aemeasurable_vProc hd) _, aemeasurable_nbrSup (aemeasurable_vProc hd) _,
    hHm, chain_moment (aemeasurable_vProc hd) (by omega) hK0 hK,
    nbr_moment (aemeasurable_vProc hd) (by omega) hK0 hK, ?_⟩
  have hint := hHmem.integrable_norm_rpow'
  rw [ENNReal.toReal_ofReal (by linarith)] at hint
  refine (lt_of_le_of_lt (le_of_eq (lintegral_congr fun g => ?_)) hint.lintegral_lt_top).ne
  rw [Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith)]

end SmallParameterAllDim.F.SupMoment

namespace SmallParameterAllDim.F

open MeasureTheory Set Metric
open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open SupMoment

/-- **Moments of the supremum of the length pairing** (F Lemma 2.1, third part; the body of `PairSupMomentStmt d`,
`F/Param/Prop71.lean:62`): for `d ≥ 2`, `R > 0`, `p ≥ 1`,
`E[(sup_{B̄_R × B̄_R} |L|)^p] < ∞` under `normLGFLaw d`. -/
theorem pairSup_moment : ∀ d : ℕ, 2 ≤ d →
    ∀ R p : ℝ, 0 < R → 1 ≤ p → ∃ C : ℝ,
      ∫⁻ g, (⨆ (q : Rd d × Rd d) (_ : q ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R),
        ENNReal.ofReal |segLenPairing g q.1 q.2|) ^ p ∂(normLGFLaw d) ≤ ENNReal.ofReal C := by
  intro d hd R p hR hp
  obtain ⟨hP, hid, -⟩ := normLGFLaw_spec_holds d hd
  obtain ⟨Rn, k, hRn, hpk, -, hU'm, hHm, hU, hU', hH⟩ := setup hd R p hp
  set A : ℝ≥0∞ := ENNReal.ofReal (2 * R + 1)
  have hfin := lintegral_rpow_ne_top hU'm hHm hp hpk hU hU' hH
    (c := 1 + 2 * A) (by finiteness)
  refine ⟨_, (lintegral_mono_ae ?_).trans (ENNReal.ofReal_toReal hfin).symm.le⟩
  filter_upwards [SegPair.ae_continuous_segLenPairing (P := normLGFLaw d) (h := id) hd hid.1] with g hg
  refine ENNReal.rpow_le_rpow ?_ (by linarith)
  refine iSup₂_le fun q hq => ?_
  have hq1 : ‖q.1‖ ≤ R := mem_closedBall_zero_iff.1 hq.1
  have hq2 : ‖q.2‖ ≤ R := mem_closedBall_zero_iff.1 hq.2
  refine (ofReal_abs_segLenPairing_le hd hg.1 hRn hq1 hq2).trans ?_
  set U := chainSup vProc Rn g
  set U' := nbrSup vProc Rn g
  set Hn := ENNReal.ofReal |segPairing g 0 (HigherDimLFPP.e₁ d)|
  have h1 : U ≤ U + U' + Hn := le_add_right (le_add_right le_rfl)
  have h3 : Hn ≤ U + U' + Hn := le_add_left le_rfl
  calc U + A * (Hn + U) ≤ (U + U' + Hn) + A * ((U + U' + Hn) + (U + U' + Hn)) := by gcongr
    _ = (1 + 2 * A) * (U + U' + Hn) := by ring

/-- **Moments of the `1/8`-Hölder seminorm of the length pairing** (F Lemma 2.1, second part; the body of
`Face.PairHolderMomentsInput d`, `F/Face/Expansion.lean:79`): for `d ≥ 2`, `R > 0`, `p ≥ 1`,
`E[(sup_{a ≠ b ∈ B̄_R × B̄_R} |L(a) - L(b)| / |a - b|^{1/8})^p] < ∞` under `normLGFLaw d`. (The proof gives any
exponent `< 1/2`; the lattice bound used is of order `|a - b|^{1/4}`.) -/
theorem pairHolder_moment : ∀ d : ℕ, 2 ≤ d →
    ∀ R p : ℝ, 0 < R → 1 ≤ p → ∃ C : ℝ,
      ∫⁻ g, (⨆ (a : Rd d × Rd d) (_ : a ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R)
        (b : Rd d × Rd d) (_ : b ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R) (_ : a ≠ b),
          ENNReal.ofReal (|segLenPairing g a.1 a.2 - segLenPairing g b.1 b.2| / dist a b ^ (1 / 8 : ℝ))) ^ p
        ∂(normLGFLaw d) ≤ ENNReal.ofReal C := by
  intro d hd R p hR hp
  obtain ⟨hP, hid, -⟩ := normLGFLaw_spec_holds d hd
  obtain ⟨Rn, k, hRn, hpk, -, hU'm, hHm, hU, hU', hH⟩ := setup hd R p hp
  set A : ℝ≥0∞ := ENNReal.ofReal (2 * R + 1)
  have hfin := lintegral_rpow_ne_top hU'm hHm hp hpk hU hU' hH
    (c := 4 * (1 + 2 * A) + 7) (by finiteness)
  refine ⟨_, (lintegral_mono_ae ?_).trans (ENNReal.ofReal_toReal hfin).symm.le⟩
  filter_upwards [SegPair.ae_continuous_segLenPairing (P := normLGFLaw d) (h := id) hd hid.1] with g hg
  refine ENNReal.rpow_le_rpow ?_ (by linarith)
  refine iSup₂_le fun a ha => iSup₂_le fun b hb => iSup_le fun hab => ?_
  refine (ofReal_holder_le hd hg.1 hRn (mem_closedBall_zero_iff.1 ha.1) (mem_closedBall_zero_iff.1 ha.2)
    (mem_closedBall_zero_iff.1 hb.1) (mem_closedBall_zero_iff.1 hb.2) hab).trans ?_
  set U := chainSup vProc Rn g
  set U' := nbrSup vProc Rn g
  set Hn := ENNReal.ofReal |segPairing g 0 (HigherDimLFPP.e₁ d)|
  have h1 : U ≤ U + U' + Hn := le_add_right (le_add_right le_rfl)
  have h2 : U' ≤ U + U' + Hn := le_add_right (le_add_left le_rfl)
  have h3 : Hn ≤ U + U' + Hn := le_add_left le_rfl
  calc 4 * (U + A * (Hn + U)) + (2 * U + U' + 2 * (Hn + U))
      ≤ 4 * ((U + U' + Hn) + A * ((U + U' + Hn) + (U + U' + Hn))) +
          (2 * (U + U' + Hn) + (U + U' + Hn) + 2 * ((U + U' + Hn) + (U + U' + Hn))) := by gcongr
    _ = (4 * (1 + 2 * A) + 7) * (U + U' + Hn) := by ring

end SmallParameterAllDim.F
