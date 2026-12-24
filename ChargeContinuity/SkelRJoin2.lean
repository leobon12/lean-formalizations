import ChargeContinuity.SkelRTool
import ChargeContinuity.SkelRCount

/-!
# The derivation of `StR8`, deterministic part: on the good event a failure of `𝓗` gives a large count

* `fam cen 𝓛 r m`: the labelled sets with `m` elements, centres in `cen`, shifts in `𝓛`; `cnt`: the weighted count `Σ_m u^m #{Z : A_Z}` of (7.12).
* `az_of_legal`: a legal set of `k` supplied sites contains `Z` with `|Z| ≥ m₀` and `A_Z(h)` (`StR4`, `StR2b`, choice of the output geodesic).
* `count_large`: with `StR3` and `StR7b` the count is at least `½ (w/(2k))^k`, `w = c₁/(1+n)²`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist intSetDist)
open HigherDimLQGMetric (IsCMBounded)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.SkelR
open ChargeContinuity.Skel

variable {d : ℕ}

/-- the label of a set of sites -/
def lbl (lab : Space d → C(Space d, ℝ)) (z : Space d) : Space d × C(Space d, ℝ) := (z, lab z)
theorem lbl_inj (lab : Space d → C(Space d, ℝ)) : Function.Injective (lbl lab) := fun _ _ h => congrArg Prod.fst h

open scoped Classical in
/-- labelled sets with `m` elements -/
def fam (cen : Finset (Space d)) (𝓛 : Finset C(Space d, ℝ)) (r : ℝ) (m : ℕ) : Finset (Finset (Space d × C(Space d, ℝ))) := ((cen ×ˢ 𝓛).powersetCard m).filter (IsLbl r)

open scoped Classical in
/-- the weighted count of (7.12) -/
def cnt (cen : Finset (Space d)) (𝓛 : Finset C(Space d, ℝ)) (r u : ℝ) (m₀ k : ℕ) (𝒜 : Finset (Space d × C(Space d, ℝ)) → Prop) : ℝ := ∑ m ∈ Finset.Icc m₀ k, u ^ m * ((fam cen 𝓛 r m).filter 𝒜).card

theorem isLbl_image [DecidableEq (Space d × C(Space d, ℝ))] {cen : Finset (Space d)} {𝓛 : Finset C(Space d, ℝ)} {r a b lam M : ℝ} (hL : IsList a b lam M 𝓛) (hsh : ∀ z ∈ cen, 139 / 100 ≤ ‖z‖ ∧ ‖z‖ ≤ 161 / 100) (hap : ∀ z ∈ cen, ∀ z' ∈ cen, z ≠ z' → 24 * r < ‖z - z'‖)
    {Z : Finset (Space d)} (hZ : Z ⊆ cen) {lab : Space d → C(Space d, ℝ)} (hlab : ∀ z ∈ Z, lab z ∈ 𝓛) : IsLbl r (Z.image (lbl lab)) where
  shell p hp := by obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hp; exact hsh z (hZ hz)
  apart p hp p' hp' h := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hp'
    exact hap z (hZ hz) z' (hZ hz') fun h1 => h (by rw [h1])
  support p hp := by obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hp; exact hL.support _ (hlab z hz)

open scoped Classical in
/-- **`StR7b` in the form of the labelled count.** -/
theorem cnt_ge {cen 𝒩 : Finset (Space d)} {𝓛 : Finset C(Space d, ℝ)} {r u a b lam M : ℝ} (hL : IsList a b lam M 𝓛) (hsh : ∀ z ∈ cen, 139 / 100 ≤ ‖z‖ ∧ ‖z‖ ≤ 161 / 100) (hap : ∀ z ∈ cen, ∀ z' ∈ cen, z ≠ z' → 24 * r < ‖z - z'‖)
    (h𝒩 : 𝒩 ⊆ cen) {lab : Space d → C(Space d, ℝ)} (hlab : ∀ z ∈ 𝒩, lab z ∈ 𝓛) {𝒜 : Finset (Space d × C(Space d, ℝ)) → Prop} {k m₀ : ℕ} {w : ℝ} (hk : 1 ≤ k) (hkN : k ≤ 𝒩.card) (hu : 0 ≤ u) (hw : 0 < w) (hw2 : w ≤ 2 * k) (hwN : w ≤ 𝒩.card * u)
    (hhalf : 𝒩.card.choose k ≤ 2 * ((𝒩.powersetCard k).filter fun 𝒮 => ∃ Z ⊆ 𝒮, m₀ ≤ Z.card ∧ 𝒜 (Z.image (lbl lab))).card) :
    (w / (2 * k)) ^ k / 2 ≤ cnt cen 𝓛 r u m₀ k 𝒜 := by
  refine (stR7b 𝒩 (fun Z => 𝒜 (Z.image (lbl lab))) k m₀ u w hk hkN hu hw hw2 hwN hhalf).trans (Finset.sum_le_sum fun m _ => ?_)
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun Z => Z.image (lbl lab)) (fun Z hZ => ?_) fun Z _ Z' _ h => Finset.image_injective (lbl_inj lab) h)) (pow_nonneg hu m)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hZ
  obtain ⟨h3, h4⟩ := Finset.mem_powersetCard.1 h1
  have h5 : Z ⊆ cen := h3.trans h𝒩
  refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨fun p hp => ?_, by rw [Finset.card_image_of_injective _ (lbl_inj lab), h4]⟩, isLbl_image hL hsh hap h5 fun z hz => hlab z (h3 hz)⟩, h2⟩)
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hp
  exact Finset.mem_product.2 ⟨h5 hz, hlab z (h3 hz)⟩

/-! ### One legal set -/

section Legal
variable {D : ℝ → Distr d → LSCMetric (Space d)} {w₀ : Space d → ℝ} {a b : ℝ}

open Classical in
/-- the conclusion of `StR4` at one field `g`, for one legal set `𝒮` and its labels -/
def Del (D : ℝ → Distr d → LSCMetric (Space d)) (w₀ : Space d → ℝ) (t s : ℝ) (g : Distr d) (F : Fix) (v bv lam r u : ℝ) (x y : Space d) (𝒮 : Finset (Space d)) (lab : Space d → C(Space d, ℝ)) : Prop :=
  ∃ Z ⊆ 𝒮, F.g₀ * 𝒮.card * lam ≤ 2 * F.A₀ * Z.card ∧
    wdist (dm D t g (fsum (Z.image (lbl lab)) r)) w₀ (annA d) x y + ENNReal.ofReal (F.g₀ * 𝒮.card * u) ≤ wdist (dz D t g) w₀ (annA d) x y ∧
    ∀ (Q : ℝ → Space d) (a' b' : ℝ), IsMin (dm D t g (fsum (Z.image (lbl lab)) r)) w₀ (annA d) Q a' b' → Q a' = x → Q b' = y →
      wlen (dz D t g) w₀ Q a' b' ≤ wdist (dm D t g (fsum (Z.image (lbl lab)) r)) w₀ (annA d) x y + ENNReal.ofReal (2 * F.A₀ / lam * Z.card * u) ∧
      ∀ z ∈ Z, Active (dm D t g (fsum (Z.image (lbl lab)) r)) (dm D s g (fsum (Z.image (lbl lab)) r)) v (bv * u) z r Q a' b'

/-- the conclusion of `StR2b` at one field -/
def Cls (D : ℝ → Distr d → LSCMetric (Space d)) (w₀ : Space d → ℝ) (t : ℝ) (g : Distr d) (Λ U₀ : ℝ) (Rc : Set (Space d)) : Prop :=
  ∀ f : C(Space d, ℝ), (∀ x, Λ⁻¹ ≤ Real.exp (t * f x) ∧ Real.exp (t * f x) ≤ Λ) → ∀ (Q : ℝ → Space d) (u₁ u₂ : ℝ), IsMin (dm D t g f) w₀ (annA d) Q u₁ u₂ → Collars (Q u₁) (Q u₂) →
    wlen (dm D t g f) w₀ Q u₁ u₂ ≤ ENNReal.ofReal U₀ → ∀ τ ∈ Icc u₁ u₂, 6 / 5 ≤ ‖Q τ‖ → ‖Q τ‖ ≤ 9 / 5 → Q τ ∈ Rc

/-- the choice of geodesics is right at the output field of `Z` -/
def SelOk (D : ℝ → Distr d → LSCMetric (Space d)) (w₀ : Space d → ℝ) (t : ℝ) (X Y : Distr d → Space d) (sel : Distr d → ℝ → Space d) (g : Distr d) (f : C(Space d, ℝ)) : Prop :=
  wdist (dm D t g f) w₀ (annA d) (X g) (Y g) ≠ ∞ → IsMin (dm D t g f) w₀ (annA d) (sel (addF g f)) 0 1 ∧ sel (addF g f) 0 = X g ∧ sel (addF g f) 1 = Y g

open Classical in
theorem az_of_legal {q : Cnt} {F : Fix} {lam : ℝ} {g : Distr d} {Rc : Distr d → Set (Space d)} {X Y : Distr d → Space d} {sel : Distr d → ℝ → Space d} {𝒮 : Finset (Space d)} {lab : Space d → C(Space d, ℝ)} {𝓛 : Finset C(Space d, ℝ)} {M : ℝ} {m₀ : ℕ}
    (hq : q.U₀ = F.U₀ ∧ q.g₀ = F.g₀ ∧ q.C₆ = 2 * F.A₀ / lam) (hcard : 𝒮.card = q.k) (ht : q.t ∈ Icc a b) (hr : 0 < q.r) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hL : IsList a b lam M 𝓛)
    (hS : IsLbl q.r (𝒮.image (lbl lab))) (hlab : ∀ z ∈ 𝒮, lab z ∈ 𝓛) (hm₀ : ∀ c : ℕ, F.g₀ * q.k * lam ≤ 2 * F.A₀ * c → m₀ ≤ c)
    (h4 : Del D w₀ q.t q.s g F q.v q.bv lam q.r q.u (X g) (Y g) 𝒮 lab) (hcls : Cls D w₀ q.t g lam⁻¹ F.U₀ (Rc g)) (hc : Collars (X g) (Y g))
    (hsel : ∀ Z ⊆ 𝒮, SelOk D w₀ q.t X Y sel g (fsum (Z.image (lbl lab)) q.r))
    (good : GTest (dz D q.t g) (dz D q.s g) w₀ (Rc g) q.c' q.ε (2 * q.U₀)) (left : X g ∈ Rc g) (right : Y g ∈ Rc g) (cost : wdist (dz D q.t g) w₀ (annA d) (X g) (Y g) ≤ ENNReal.ofReal q.U₀)
    (bad : ENNReal.ofReal (q.c' - q.Γ) * wdist (dz D q.t g) w₀ (annA d) (X g) (Y g) ≤ wdist (dz D q.s g) w₀ (annA d) (X g) (Y g)) :
    ∃ Z ⊆ 𝒮, m₀ ≤ Z.card ∧ AZ q D w₀ Rc X Y sel (Z.image (lbl lab)) g := by
  obtain ⟨Z, hZ, h1, h2, h3⟩ := h4
  have hle : wdist (dm D q.t g (fsum (Z.image (lbl lab)) q.r)) w₀ (annA d) (X g) (Y g) ≤ ENNReal.ofReal F.U₀ := by
    rw [← hq.1]; exact (le_self_add.trans h2).trans cost
  obtain ⟨s1, s2, s3⟩ := hsel Z hZ (hle.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨h5, h6⟩ := h3 _ 0 1 s1 s2 s3
  have hsub : Z.image (lbl lab) ⊆ 𝒮.image (lbl lab) := Finset.image_subset_image hZ
  have hlbl : IsLbl q.r (Z.image (lbl lab)) := ⟨fun p hp => hS.shell p (hsub hp), fun p hp p' hp' => hS.apart p (hsub hp) p' (hsub hp'), fun p hp => hS.support p (hsub hp)⟩
  refine ⟨Z, hZ, hm₀ _ (by rw [← hcard]; exact h1), good, left, right, cost, bad, s1, s2, s3, ?_, ?_, fun τ hτ h7 h8 => ?_, fun p hp => ?_⟩
  · rw [hq.2.1, ← hcard]; exact h2
  · rw [hq.2.2, Finset.card_image_of_injective _ (lbl_inj lab)]; exact h5
  · refine hcls _ (fun x => ?_) _ 0 1 s1 (by rw [s2, s3]; exact hc) (by rw [s1.eq, s2, s3]; exact hle) τ hτ h7 h8
    rw [inv_inv]
    refine hlbl.exp_mem hr hlam hlam1 (fun p hp x => ?_) x
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨hL.lower _ (hlab z (hZ hz)) _ ht x, hL.upper _ (hlab z (hZ hz)) _ ht x⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hp
    exact h6 z hz

end Legal

end ChargeContinuity.SkelR
