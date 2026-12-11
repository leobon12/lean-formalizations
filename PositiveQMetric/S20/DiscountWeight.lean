import PositiveQMetric.S16.SignedProfile
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Literal pure discount weights

SV-20.16, Proposition 13.42, paper p. 93, text lines 4886–4894.
The tree and its tube are inputs to this smooth construction. The cutoff
is the proved SV-16 smooth Urysohn lemma, and the weight is literally
`(1-χ)w₀+χ lam`. The geometry producing that tree/tube is not assumed to
follow merely from this construction.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace PositiveQMetric

/-- The literal smooth-weight part of SV-20.16, including nonnegativity
and compact support of its logarithmic profile. -/
theorem exists_discount_weight {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {T N G : Set X} (hT : IsCompact T) (hN : IsOpen N) (hTN : T ⊆ N)
    (hNc : IsCompact (closure N)) (hG : IsCompact G)
    (w₀ : X → ℝ) (hw₀ : ContDiff ℝ (⊤ : ℕ∞) w₀)
    (hsupp : tsupport (fun x => w₀ x - 1) ⊆ G)
    {a₀ lam ξ : ℝ} (ha₀ : 0 < a₀) (hlam : 0 < lam) (hlama : lam ≤ a₀)
    (hξ : 0 < ξ) (hbase : ∀ x, a₀ ≤ w₀ x ∧ w₀ x ≤ 1) :
    ∃ w f : X → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) w ∧
      (∀ x, lam ≤ w x ∧ w x ≤ w₀ x) ∧
      EqOn w (fun _ => lam) T ∧ EqOn w w₀ Nᶜ ∧
      (∀ x, f x = -Real.log (w x) / ξ) ∧
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ G ∪ closure N ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x, Real.exp (-ξ * f x) = w x) := by
  obtain ⟨χ, H, hχ, _hχc, hχN, _hH, hTH, hχ1, hχbounds⟩ :=
    s16_exists_smooth_cutoff_near_compact hT hN hTN
  let w : X → ℝ := fun x => (1 - χ x) * w₀ x + χ x * lam
  let f : X → ℝ := fun x => -Real.log (w x) / ξ
  have hw : ContDiff ℝ (⊤ : ℕ∞) w :=
    ((contDiff_const.sub hχ).mul hw₀).add (hχ.mul contDiff_const)
  have hwb (x : X) : lam ≤ w x ∧ w x ≤ w₀ x := by
    have hc := hχbounds x
    have hb := hbase x
    have hlamw : lam ≤ w₀ x := hlama.trans hb.1
    dsimp [w]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hc.2) (sub_nonneg.mpr hlamw)]
    · nlinarith [mul_nonneg hc.1 (sub_nonneg.mpr hlamw)]
  have hwpos (x : X) : 0 < w x := hlam.trans_le (hwb x).1
  have hws : tsupport f ⊆ G ∪ closure N := by
    apply closure_minimal _ (hG.isClosed.union isClosed_closure)
    intro x hx
    by_contra hnot
    have hxG : x ∉ G := fun hxG => hnot (Or.inl hxG)
    have hxN : x ∉ closure N := fun hxN => hnot (Or.inr hxN)
    have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport
      (fun hxχ => hxN (subset_closure (hχN hxχ)))
    have hw₀1 : w₀ x = 1 := sub_eq_zero.mp
      (image_eq_zero_of_notMem_tsupport (f := fun y => w₀ y - 1)
        (fun hxw => hxG (hsupp hxw)))
    exact hx (by simp [f, w, hχ0, hw₀1])
  have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
    (hw.log (fun x => (hwpos x).ne')).neg.div_const ξ
  have hfc : HasCompactSupport f :=
    (hG.union hNc).of_isClosed_subset isClosed_closure hws
  refine ⟨w, f, hw, hwb, ?_, ?_, (fun _ => rfl), hf, hfc, hws, ?_, ?_⟩
  · intro x hx
    simp [w, hχ1 x (hTH hx)]
  · intro x hx
    have hz : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hχN h))
    simp [w, hz]
  · intro x
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (hwpos x).le
      ((hwb x).2.trans (hbase x).2))) hξ.le
  · intro x
    have he : -ξ * f x = Real.log (w x) := by dsimp [f]; field_simp
    rw [he, Real.exp_log (hwpos x)]

/-- The deterministic depth sequence `a₀ 2^(-n-2)` in SV-20.16. -/
def s20Depth (a₀ : ℝ) (n : ℕ) : ℝ := a₀ * ((2 : ℝ)⁻¹) ^ (n + 2)

theorem s20Depth_pos {a₀ : ℝ} (ha₀ : 0 < a₀) (n : ℕ) : 0 < s20Depth a₀ n := by
  unfold s20Depth
  positivity

theorem s20Depth_lt {a₀ : ℝ} (ha₀ : 0 < a₀) (n : ℕ) : s20Depth a₀ n < a₀ := by
  have hpow : ((2 : ℝ)⁻¹) ^ (n + 2) ≤ ((2 : ℝ)⁻¹) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hle := mul_le_mul_of_nonneg_left hpow ha₀.le
  dsimp [s20Depth]
  norm_num at hle
  linarith

theorem s20Depth_tendsto_zero (a₀ : ℝ) : Tendsto (s20Depth a₀) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2⁻¹ : ℝ) < 1)).const_mul
      (a₀ * ((2 : ℝ)⁻¹) ^ 2)
  have heq : (fun n => (a₀ * ((2 : ℝ)⁻¹) ^ 2) * ((2 : ℝ)⁻¹) ^ n) =
      s20Depth a₀ := by
    funext n
    simp only [s20Depth, pow_add]
    ring
  simpa only [heq, mul_zero] using h

theorem s20Depth_squared_error {a₀ : ℝ} (ha₀ : 0 < a₀) :
    Tendsto (fun n => s20Depth a₀ n ^ 2 / s20Depth a₀ n) atTop (𝓝 0) := by
  convert s20Depth_tendsto_zero a₀ using 1
  funext n
  field_simp [(s20Depth_pos ha₀ n).ne']

#print axioms exists_discount_weight
#print axioms s20Depth_tendsto_zero
#print axioms s20Depth_squared_error

end PositiveQMetric
