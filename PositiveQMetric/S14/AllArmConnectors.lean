import PositiveQMetric.S14.ArmArclength
import PositiveQMetric.S14.Contact
import PositiveQMetric.S14.MixedConstruction
import PositiveQMetric.S14.DenseBlocks

/-!
# SV-14.14: actual all-arm connectors and seeds on a mesh realization

Proposition 13.8 and (13.10), paper text lines 3126–3212 (PDF pp. 57–59),
pathwise part. `MeshRealization` records, on one outcome and one annulus,
exactly the conclusions of SV-14.11–13 used by the proof:

* SV-14.11: representatives `q_ℓ(x)` for every `x` in the test band, actual
  E-links `q_ℓ(x) → q_(ℓ+1)(x)` of length `≤ U_ℓ(v)` (`v` the level-`ℓ` cell
  center of `x`), inside `V`, within a shrinking distance of `x`;
* SV-14.12: lower charges `Lᴰ_ℓ, Lᴱ_ℓ` bounding every own-metric shell
  crossing, and the ratio bounds (13.6) `U ≤ R β_ℓ Lᴰ`, `U ≤ β_ℓ Lᴱ`;
* SV-14.13: all level-`L₀` representatives lie in one finite menu inside `V`,
  and any two realized representatives are joined in `V` at internal E-cost at
  most the core mass (not every menu point need be joined).

For every D-arm (and every E-arm) the arm is reparametrized by its own
arclength (SV-14.1), SV-14.6–8 select one actual contact paying all mesh
scales, and SV-14.9 completes the shrinking chain to an actual E-path ending
at that contact. The core and the D-arm lower bound then give (13.10) with
strict reserve (`mixed_connector_of_attachments_and_core`), and the
attachment alone gives the seed (`mixed_connector_of_pair`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S14

/-- The pathwise output of SV-14.11–13 at one annulus `A(z,r)`, mesh depth
`L₀`, deterministic mesh spacings `ρ`, ratio sequence `β`, profile ratio `R`, finite
menu and core mass `coreCost`. -/
structure MeshRealization {d : ℕ} (D E : LSCMetric (Fin d → ℝ)) (z : Fin d → ℝ)
    (r : ℝ) (L₀ : ℕ) (ρ β : ℕ → ℝ) (R : ℝ) (menu : Finset (Fin d → ℝ))
    (coreCost : ℝ≥0∞) where
  ρ_mem : ∀ k, 0 < ρ (L₀+k) ∧ ρ (L₀+k) ≤ r/32
  U : ℕ → (Fin d → ℝ) → ℝ
  LD : ℕ → (Fin d → ℝ) → ℝ
  LE : ℕ → (Fin d → ℝ) → ℝ
  U_nonneg : ∀ k i, 0 ≤ U (L₀+k) (meshCenter z (ρ (L₀+k)) i)
  ratioD : ∀ k i, U (L₀+k) (meshCenter z (ρ (L₀+k)) i) ≤
    (R * β (L₀+k)) * LD (L₀+k) (meshCenter z (ρ (L₀+k)) i)
  ratioE : ∀ k i, U (L₀+k) (meshCenter z (ρ (L₀+k)) i) ≤
    β (L₀+k) * LE (L₀+k) (meshCenter z (ρ (L₀+k)) i)
  lowerD : ∀ (k : ℕ) (i : Fin d → ℤ) (P : ℝ → Fin d → ℝ) (a b : ℝ),
    D.toExtMetric.IsCurve P a b → ContinuousOn P (Icc a b) → D.toExtMetric.len P a b < ∞ →
    ‖P a - meshCenter z (ρ (L₀+k)) i‖ = ρ (L₀+k) →
    ‖P b - meshCenter z (ρ (L₀+k)) i‖ = 2*ρ (L₀+k) →
    MapsTo P (Icc a b) (testBand (meshCenter z (ρ (L₀+k)) i) (ρ (L₀+k))) →
    ENNReal.ofReal (LD (L₀+k) (meshCenter z (ρ (L₀+k)) i)) ≤ D.toExtMetric.len P a b
  lowerE : ∀ (k : ℕ) (i : Fin d → ℤ) (P : ℝ → Fin d → ℝ) (a b : ℝ),
    E.toExtMetric.IsCurve P a b → ContinuousOn P (Icc a b) → E.toExtMetric.len P a b < ∞ →
    ‖P a - meshCenter z (ρ (L₀+k)) i‖ = ρ (L₀+k) →
    ‖P b - meshCenter z (ρ (L₀+k)) i‖ = 2*ρ (L₀+k) →
    MapsTo P (Icc a b) (testBand (meshCenter z (ρ (L₀+k)) i) (ρ (L₀+k))) →
    ENNReal.ofReal (LE (L₀+k) (meshCenter z (ρ (L₀+k)) i)) ≤ E.toExtMetric.len P a b
  rep : ℕ → (Fin d → ℝ) → (Fin d → ℝ)
  link : ∀ (k : ℕ) (x : Fin d → ℝ), x ∈ testBand z r →
    Path (E.toExtMetric.pt (rep (L₀+k) x)) (E.toExtMetric.pt (rep (L₀+(k+1)) x))
  link_len : ∀ k x (hx : x ∈ testBand z r),
    pathLength (link k x hx) ≤ ENNReal.ofReal (U (L₀+k) (cellCenter z (ρ (L₀+k)) x))
  link_V : ∀ k x (hx : x ∈ testBand z r) t,
    E.toExtMetric.val (link k x hx t) ∈ workingAnnulus z r
  radius : ℕ → ℝ
  radius_tendsto : Tendsto radius atTop (𝓝 0)
  link_near : ∀ k x (hx : x ∈ testBand z r) t,
    dist (E.toExtMetric.val (link k x hx t)) x ≤ radius k
  rep_tendsto : ∀ x ∈ testBand z r, Tendsto (fun k => rep (L₀+k) x) atTop (𝓝 x)
  rep_menu : ∀ x ∈ testBand z r, rep L₀ x ∈ menu
  menu_V : ∀ q ∈ menu, q ∈ workingAnnulus z r
  core : ∀ x (hx : x ∈ testBand z r) x' (hx' : x' ∈ testBand z r),
    E.toExtMetric.internal (workingAnnulus z r)
      (⟨rep L₀ x, menu_V _ (rep_menu x hx)⟩, ⟨rep L₀ x', menu_V _ (rep_menu x' hx')⟩) ≤
      coreCost

/-- One arm (of either metric `F`) has an actual contact joined by an actual
E-path in `V` to its level-`L₀` representative, at cost the SV-14.8 bound. -/
theorem attachment_of_charges {d : ℕ} (hd : 0 < d) (F E : LSCMetric (Fin d → ℝ))
    {z : Fin d → ℝ} {r : ℝ} (hr : 0 < r) (L₀ : ℕ)
    (ρ B : ℕ → ℝ) (U Lc : ℕ → (Fin d → ℝ) → ℝ)
    (hρ : ∀ k, 0 < ρ (L₀+k) ∧ ρ (L₀+k) ≤ r/32) (hB : ∀ k, 0 ≤ B (L₀+k))
    (hU : ∀ k i, 0 ≤ U (L₀+k) (meshCenter z (ρ (L₀+k)) i))
    (hcharge : ∀ k i, U (L₀+k) (meshCenter z (ρ (L₀+k)) i) ≤
      B (L₀+k) * Lc (L₀+k) (meshCenter z (ρ (L₀+k)) i))
    (hlower : ∀ (k : ℕ) (i : Fin d → ℤ) (P : ℝ → Fin d → ℝ) (a b : ℝ),
      F.toExtMetric.IsCurve P a b → ContinuousOn P (Icc a b) → F.toExtMetric.len P a b < ∞ →
      ‖P a - meshCenter z (ρ (L₀+k)) i‖ = ρ (L₀+k) →
      ‖P b - meshCenter z (ρ (L₀+k)) i‖ = 2*ρ (L₀+k) →
      MapsTo P (Icc a b) (testBand (meshCenter z (ρ (L₀+k)) i) (ρ (L₀+k))) →
      ENNReal.ofReal (Lc (L₀+k) (meshCenter z (ρ (L₀+k)) i)) ≤ F.toExtMetric.len P a b)
    (hsum : Summable (fun k => ρ (L₀+k) * B (L₀+k)))
    (rep : ℕ → (Fin d → ℝ) → (Fin d → ℝ))
    (link : ∀ (k : ℕ) (x : Fin d → ℝ), x ∈ testBand z r →
      Path (E.toExtMetric.pt (rep (L₀+k) x)) (E.toExtMetric.pt (rep (L₀+(k+1)) x)))
    (link_len : ∀ k x (hx : x ∈ testBand z r),
      pathLength (link k x hx) ≤ ENNReal.ofReal (U (L₀+k) (cellCenter z (ρ (L₀+k)) x)))
    (link_V : ∀ k x (hx : x ∈ testBand z r) t,
      E.toExtMetric.val (link k x hx t) ∈ workingAnnulus z r)
    (radius : ℕ → ℝ) (hrad : Tendsto radius atTop (𝓝 0))
    (link_near : ∀ k x (hx : x ∈ testBand z r) t,
      dist (E.toExtMetric.val (link k x hx t)) x ≤ radius k)
    (rep_tendsto : ∀ x ∈ testBand z r, Tendsto (fun k => rep (L₀+k) x) atTop (𝓝 x))
    (A : RectArm F.toExtMetric z r) :
    ∃ u ∈ Icc (0 : ℝ) A.duration, A.curve u ∈ testBand z r ∧
      ActualConnector E.toExtMetric z r (rep L₀ (A.curve u)) (A.curve u)
        (ENNReal.ofReal ((2 * (5 : ℝ)^d * (F.toExtMetric.len A.curve 0 A.duration).toReal /
          (r/2)) * ∑' k, ρ (L₀+k) * B (L₀+k))) := by
  obtain ⟨A', hdur, _, hvals, harc⟩ := RectArm.exists_arclength F hr A
  obtain ⟨t, ht, hsumU, hU'⟩ := exists_actual_contact_summable_charges hd F.toExtMetric A' hr
    L₀ ρ B U Lc hρ hB hU hcharge hlower harc hsum
  obtain ⟨u, hu, hxu⟩ := hvals t ht
  set x := A'.curve t with hxdef
  have hxband : x ∈ testBand z r := A'.contained ht
  have hxV : x ∈ workingAnnulus z r := testBand_subset_workingAnnulus z hr hxband
  have hu0 : ∀ n, 0 ≤ U (L₀+n) (cellCenter z (ρ (L₀+n)) x) := fun n => hU n _
  have hconn := attachment_of_summable_links E hxV (fun n => rep (L₀+n) x)
    (fun n => link n x hxband) (fun n => U (L₀+n) (cellCenter z (ρ (L₀+n)) x)) hu0 hsumU
    (fun n => link_len n x hxband) (rep_tendsto x hxband) radius hrad
    (fun n t => link_near n x hxband t) (fun n t => link_V n x hxband t)
  refine ⟨u, hu, hxu ▸ hxband, ?_⟩
  rw [← hxu]
  refine hconn.mono (ENNReal.ofReal_le_ofReal ?_)
  rw [← hdur]
  exact hU'

/-- The strict-reserve step of SV-14.14 for one arm pair: attachments of the two
contacts to their representatives `qD, qE`, a core route `qE → qD`, and the
D-arm lower bound give an actual connector at `(ε, K R)` when `a ≤ ε/4`,
`a ≤ 1/4` and `K > 1/4 + H/b`. -/
theorem mixed_connector_of_pair {d : ℕ} (D E : ExtMetric (Fin d → ℝ))
    {z : Fin d → ℝ} {r a H b sD R ε K : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) (hH : 0 ≤ H) (hb : 0 < b)
    (hsD : 0 < sD) (hR : 0 < R) (hε : 0 < ε)
    (haε : a ≤ ε/4) (ha1 : a ≤ 1/4) (hK : 1/4+H/b < K)
    (AD : RectArm D z r) (AE : RectArm E z r) {u v : ℝ} {qD qE : Fin d → ℝ}
    (hqD : qD ∈ workingAnnulus z r) (hqE : qE ∈ workingAnnulus z r)
    (hcore : E.internal (workingAnnulus z r) (⟨qE, hqE⟩, ⟨qD, hqD⟩) ≤ ENNReal.ofReal (H*R*sD))
    (hlower : ENNReal.ofReal (b*sD) ≤ D.len AD.curve 0 AD.duration)
    (hconnD : ActualConnector E z r qD (AD.curve u)
      (ENNReal.ofReal (a*R) * D.len AD.curve 0 AD.duration))
    (hconnE : ActualConnector E z r qE (AE.curve v)
      (ENNReal.ofReal a * E.len AE.curve 0 AE.duration)) :
    ActualConnector E z r (AE.curve v) (AD.curve u)
      (ENNReal.ofReal ε * E.len AE.curve 0 AE.duration +
        ENNReal.ofReal (K*R) * D.len AD.curve 0 AD.duration) := by
  have hxD := hconnD.endpoints_mem.2
  have hxE := hconnE.endpoints_mem.2
  refine actualConnector_of_internal_lt E hxE hxD ?_
  let V := workingAnnulus z r
  let xD : V := ⟨AD.curve u, hxD⟩
  let xE : V := ⟨AE.curve v, hxE⟩
  let pD : V := ⟨qD, hqD⟩
  let pE : V := ⟨qE, hqE⟩
  have hd := hconnD.internal_le hqD hxD
  have he := hconnE.internal_le hqE hxE
  have he' : E.internal V (xE, pE) ≤ ENNReal.ofReal a * E.len AE.curve 0 AE.duration := by
    change (E.internalMetric V) (xE, pE) ≤ _
    rw [(E.internalMetric V).comm xE pE]
    exact he
  have ht : E.internal V (xE, xD) ≤
      ENNReal.ofReal a * E.len AE.curve 0 AE.duration +
      ENNReal.ofReal (H*R*sD) +
      ENNReal.ofReal (a*R) * D.len AD.curve 0 AD.duration := by
    calc E.internal V (xE, xD)
        ≤ E.internal V (xE, pE) + E.internal V (pE, xD) :=
          (E.internalMetric V).triangle xE pE xD
      _ ≤ E.internal V (xE, pE) + (E.internal V (pE, pD) + E.internal V (pD, xD)) :=
          add_le_add le_rfl ((E.internalMetric V).triangle pE pD xD)
      _ ≤ _ := by
        exact (add_le_add he' (add_le_add hcore hd)).trans_eq (add_assoc _ _ _).symm
  apply ht.trans_lt
  let LD := (D.len AD.curve 0 AD.duration).toReal
  let LE := (E.len AE.curve 0 AE.duration).toReal
  have hLD : 0 < LD := ENNReal.toReal_pos (ne_of_gt (AD.length_pos hr)) AD.finite_length.ne
  have hLE : 0 ≤ LE := ENNReal.toReal_nonneg
  have hKpos : 0 < K := by have hh := div_nonneg hH hb.le; linarith
  have hlow : b*sD ≤ LD := by
    have hh := ENNReal.toReal_mono AD.finite_length.ne hlower
    simpa only [ENNReal.toReal_ofReal (mul_pos hb hsD).le] using hh
  have hmass : H*R*sD ≤ (H/b)*R*LD := by
    have heq : (H/b)*(b*sD) = H*sD := by field_simp
    have hh := mul_le_mul_of_nonneg_left hlow (div_nonneg hH hb.le)
    rw [heq] at hh
    have hh' := mul_le_mul_of_nonneg_left hh hR.le
    nlinarith
  have hstrict : a*LE+H*R*sD+(a*R)*LD < ε*LE+(K*R)*LD := by
    have heps : a*LE ≤ ε*LE := mul_le_mul_of_nonneg_right (by linarith) hLE
    have hcoef : a+H/b < K := by linarith
    have hsave := mul_lt_mul_of_pos_right hcoef (mul_pos hR hLD)
    nlinarith
  rw [← ENNReal.ofReal_toReal AD.finite_length.ne,
    ← ENNReal.ofReal_toReal AE.finite_length.ne]
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul (mul_nonneg ha hR.le),
    ← ENNReal.ofReal_mul hε.le, ← ENNReal.ofReal_mul (by positivity : 0 ≤ K*R)]
  rw [← ENNReal.ofReal_add (mul_nonneg ha hLE) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (mul_nonneg hε.le hLE) (by positivity)]
  exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr hstrict

/-- SV-14.14, pathwise: a mesh realization with small enough tail charge
`a = (4·5^d/r) Σ ρ_ℓ β_ℓ ≤ min(ε/4, 1/4)`, a core mass `H R sD`, the D-arm
crossing lower bound `b sD`, and E-nonsingular menu points gives mixed
success with coefficients `(ε, K R)`, `K > 1/4 + H/b`, and seed range `3`. -/
theorem mixedSuccess_of_meshRealization {d : ℕ} (hd : 0 < d) (D E : LSCMetric (Fin d → ℝ))
    {z : Fin d → ℝ} {r : ℝ} (hr : 0 < r) {L₀ : ℕ} {ρ β : ℕ → ℝ} {R H b sD ε K : ℝ}
    {menu : Finset (Fin d → ℝ)}
    (M : MeshRealization D E z r L₀ ρ β R menu (ENNReal.ofReal (H*R*sD)))
    (hβ : ∀ k, 0 ≤ β (L₀+k)) (hsum : Summable (fun k => ρ (L₀+k) * β (L₀+k)))
    (haε : (4 * (5 : ℝ)^d / r) * ∑' k, ρ (L₀+k) * β (L₀+k) ≤ ε/4)
    (ha1 : (4 * (5 : ℝ)^d / r) * ∑' k, ρ (L₀+k) * β (L₀+k) ≤ 1/4)
    (hR : 0 < R) (hH : 0 ≤ H) (hb : 0 < b) (hsD : 0 < sD) (hε : 0 < ε) (hK : 1/4 + H/b < K)
    (hlowerArm : ∀ AD : RectArm D.toExtMetric z r,
      ENNReal.ofReal (b*sD) ≤ D.toExtMetric.len AD.curve 0 AD.duration)
    (hnonsing : ∀ q ∈ menu, E.toExtMetric.Nonsingular q) :
    MixedSuccess D.toExtMetric E.toExtMetric ε (K*R) 3 z r ∧
      ∀ AD : RectArm D.toExtMetric z r, ∃ q ∈ menu, E.toExtMetric.Nonsingular q ∧
        ∃ u ∈ Icc (0 : ℝ) AD.duration, ActualConnector E.toExtMetric z r q (AD.curve u)
          (ENNReal.ofReal (K*R) * D.toExtMetric.len AD.curve 0 AD.duration) := by
  set S := ∑' k, ρ (L₀+k) * β (L₀+k) with hS
  set a := (4 * (5 : ℝ)^d / r) * S with ha
  have hS0 : 0 ≤ S := tsum_nonneg fun k => mul_nonneg (M.ρ_mem k).1.le (hβ k)
  have ha0 : 0 ≤ a := by positivity
  -- the D-coefficient sequence `R β`
  have hsumD : Summable (fun k => ρ (L₀+k) * (R * β (L₀+k))) := by
    have := hsum.mul_left R
    refine this.congr fun k => ?_
    ring
  have htsumD : ∑' k, ρ (L₀+k) * (R * β (L₀+k)) = R * S := by
    rw [hS, ← tsum_mul_left]
    exact tsum_congr fun k => by ring
  have hcost : ∀ (len B : ℝ), 0 ≤ len → 0 ≤ B →
      (2 * (5 : ℝ)^d * len / (r/2)) * (B * S) = (a * B) * len := by
    intro len B _ _
    rw [ha]
    field_simp
    ring
  have hD' : ∀ AD : RectArm D.toExtMetric z r, ∃ u ∈ Icc (0 : ℝ) AD.duration,
      ∃ hxb : AD.curve u ∈ testBand z r, ActualConnector E.toExtMetric z r
        (M.rep L₀ (AD.curve u)) (AD.curve u)
        (ENNReal.ofReal (a*R) * D.toExtMetric.len AD.curve 0 AD.duration) := by
    intro AD
    obtain ⟨u, hu, hxb, hc⟩ := attachment_of_charges hd D E hr L₀ ρ (fun k => R * β k)
      M.U M.LD M.ρ_mem (fun k => mul_nonneg hR.le (hβ k)) M.U_nonneg M.ratioD M.lowerD hsumD
      M.rep M.link M.link_len M.link_V M.radius M.radius_tendsto M.link_near M.rep_tendsto AD
    refine ⟨u, hu, hxb, hc.mono ?_⟩
    rw [htsumD, hcost _ R ENNReal.toReal_nonneg hR.le,
      ENNReal.ofReal_mul (mul_nonneg ha0 hR.le), ENNReal.ofReal_toReal AD.finite_length.ne]
  have hE' : ∀ AE : RectArm E.toExtMetric z r, ∃ v ∈ Icc (0 : ℝ) AE.duration,
      ∃ hxb : AE.curve v ∈ testBand z r, ActualConnector E.toExtMetric z r
        (M.rep L₀ (AE.curve v)) (AE.curve v)
        (ENNReal.ofReal a * E.toExtMetric.len AE.curve 0 AE.duration) := by
    intro AE
    obtain ⟨v, hv, hxb, hc⟩ := attachment_of_charges hd E E hr L₀ ρ β
      M.U M.LE M.ρ_mem hβ M.U_nonneg M.ratioE M.lowerE hsum
      M.rep M.link M.link_len M.link_V M.radius M.radius_tendsto M.link_near M.rep_tendsto AE
    refine ⟨v, hv, hxb, hc.mono ?_⟩
    have h1 := hcost (E.toExtMetric.len AE.curve 0 AE.duration).toReal 1
      ENNReal.toReal_nonneg zero_le_one
    rw [one_mul, mul_one] at h1
    rw [← hS, h1, ENNReal.ofReal_mul ha0, ENNReal.ofReal_toReal AE.finite_length.ne]
  have hD : ∀ AD : RectArm D.toExtMetric z r, ∃ u ∈ Icc (0 : ℝ) AD.duration,
      ∃ q ∈ menu, ActualConnector E.toExtMetric z r q (AD.curve u)
        (ENNReal.ofReal (a*R) * D.toExtMetric.len AD.curve 0 AD.duration) := by
    intro AD
    obtain ⟨u, hu, hxb, hc⟩ := hD' AD
    exact ⟨u, hu, _, M.rep_menu _ hxb, hc⟩
  have hHb : 0 ≤ H / b := div_nonneg hH hb.le
  have hseed := seed_of_menu_attachment D.toExtMetric E.toExtMetric
    hR.le (show a ≤ K by linarith) menu hnonsing hD
  refine ⟨⟨fun AD AE => ?_, fun AD => ?_⟩, hseed⟩
  · obtain ⟨u, hu, hxD, hcD⟩ := hD' AD
    obtain ⟨v, hv, hxE, hcE⟩ := hE' AE
    exact ⟨u, hu, v, hv, mixed_connector_of_pair D.toExtMetric E.toExtMetric hr ha0 hH hb hsD
      hR hε haε ha1 hK AD AE _ _ (M.core _ hxE _ hxD) (hlowerArm AD) hcD hcE⟩
  obtain ⟨q, hq, hns, u, hu, hc⟩ := hseed AD
  have hqV := M.menu_V q hq
  refine ⟨q, hns, ?_, u, hu, hc⟩
  have h3 : ‖q - z‖ < 3 * r := hqV.2
  linarith

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.attachment_of_charges
#print axioms PositiveQMetric.S14.mixedSuccess_of_meshRealization
