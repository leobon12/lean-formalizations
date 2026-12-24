import AlmostSureLFPP.SkelVocC

/-!
# Exact statements of the steps J1 to J4 (deterministic comparison of two metrics)

J5 (numbers) is `Itr.main`, `Itr.exists_constants`; J6 (many good scales) is `Mnh.J6`, `Mnh.many_scales_nat`.

**Remarks.**
* J1 has the form for mixed pairs with different centres; contact is the case `F = G`, `κ = 1`, `ρ = 0`.
* J2: the condition on "inner and outer parts" of the constructed curve cannot be a hypothesis. It is replaced by what is used: lower bounds for the length of curves of diameter `≥ r_min/2`, and `2n₁+1` usable radii with `θ^{-n₁}` larger than the quotient of the bounds. The start uses one extra radius `R₀`, 100 times larger than the others.
* J3: the two contacts which bracket the time in `Q_{20r}(z)` have to lie in `Q_{100r}(z) \ Q_{20r}(z)`. So the joining is used in the shell of radius `32r` (buffer `24r < |x-z| < 72r`), not in the shell of radius `r`. In the application these are the levels `j` and `j-5`. The constant is `λ = m/(2H)`: no covering constant, since the disjoint cubes are chosen greedily by size.
* J4 discards the parts of the geodesic within `200 r₁` of its ends (their share is not bounded), so the error at the ends is `1000 r₁`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal

namespace AlmostSureLFPP.Skel
variable {d : ℕ}

/-! ### J1 -/

/-- **J1 (joining through `N` shells, (2.9))**: `N ≥ 1` shells with pairwise disjoint buffers, mixed contact from `F` to `G` with constant `C` in each (`κ_i ≤ K`, gap `≤ ρ`); the `F`-curve `P` and the `G`-curve `A` contain an arm of each. Then in one of the buffers a `G`-curve leads from `A` to the `ρ`-neighbourhood of `P` at cost
`≤ (C/N)(len_G A + K len_F P)`. (The arms of one curve in different shells use disjoint time intervals, so the sum over `i` of the arm lengths is at most the length.) -/
def StJ1 (d : ℕ) : Prop := ∀ (F G : ExtMetric (Space d)) (N : ℕ) (z : Fin N → Space d) (r κ : Fin N → ℝ) (C K ρ : ℝ), 0 < N → 0 ≤ C →
  (∀ i, 0 < r i) → (∀ i, κ i ≤ K) → Pairwise (fun i k => Disjoint (buf (z i) (r i)) (buf (z k) (r k))) → (∀ i, MixedContact F G (κ i) (z i) (r i) C ρ) →
  ∀ (P : ℝ → Space d) (a b : ℝ) (A : ℝ → Space d) (a' b' : ℝ), (∀ i, HasArm F (z i) (r i) P a b) → (∀ i, HasArm G (z i) (r i) A a' b') →
    ∃ i, intSetDist G (buf (z i) (r i)) (tr A a' b') (nb ρ (tr P a b)) ≤ ENNReal.ofReal (C / N) * (G.len A a' b' + ENNReal.ofReal K * F.len P a b)

/-- `P` and `Q` both cross `N` shells with disjoint buffers in `U`, each with contact constant `C` -/
def Linked (G : ExtMetric (Space d)) (C : ℝ) (N : ℕ) (U : Set (Space d)) (P : ℝ → Space d) (a b : ℝ) (Q : ℝ → Space d) (a' b' : ℝ) : Prop :=
  ∃ (z : Fin N → Space d) (r : Fin N → ℝ), (∀ i, 0 < r i ∧ buf (z i) (r i) ⊆ U ∧ Contact G (z i) (r i) C ∧ HasArm G (z i) (r i) P a b ∧ HasArm G (z i) (r i) Q a' b') ∧
    Pairwise fun i k => Disjoint (buf (z i) (r i)) (buf (z k) (r k))

/-- **J1, chain form**: finite curves `P_0, …, P_m`, consecutive ones linked through `N` shells in `U`. Then there is a curve from the start of `P_0` to the end of `P_m` in `U ∪ ⋃ P_i` of length `≤ (1 + 2C/N) Σ len P_i + η`, for every `η > 0` (the joining costs are infima). It uses one interval of each `P_i`, forwards or backwards. -/
def StJ1c (d : ℕ) : Prop := ∀ (G : ExtMetric (Space d)) (C η : ℝ) (N m : ℕ) (U : Set (Space d)) (P : ℕ → ℝ → Space d) (a b : ℕ → ℝ), 0 < N → 0 ≤ C → 0 < η →
  (∀ i ≤ m, G.IsCurve (P i) (a i) (b i) ∧ G.len (P i) (a i) (b i) ≠ ∞) → (∀ i < m, Linked G C N U (P i) (a i) (b i) (P (i + 1)) (a (i + 1)) (b (i + 1))) →
  ∃ (Q : ℝ → Space d) (s t : ℝ), G.IsCurve Q s t ∧ Q s = P 0 (a 0) ∧ Q t = P m (b m) ∧ tr Q s t ⊆ U ∪ ⋃ i ∈ Finset.range (m + 1), tr (P i) (a i) (b i) ∧
    G.len Q s t ≤ ENNReal.ofReal (1 + 2 * C / N) * ∑ i ∈ Finset.range (m + 1), G.len (P i) (a i) (b i) + ENNReal.ofReal η

/-! ### J2 -/

/-- the joining hypothesis of J2 at `(z,r)`: from any `G`-arm `A` to the `ρ`-neighbourhood of any `F`-arm `P'`, in the buffer, at `G`-cost `≤ τ len_G A + c len_F P'` -/
def JoinAt (F G : ExtMetric (Space d)) (z : Space d) (r ρ τ c : ℝ) : Prop :=
  ∀ (P : ℝ → Space d) (a b : ℝ) (A : ℝ → Space d) (a' b' : ℝ), IsArm F z r P a b → IsArm G z r A a' b' →
    intSetDist G (buf z r) (tr A a' b') (nb ρ (tr P a b)) ≤ ENNReal.ofReal τ * G.len A a' b' + ENNReal.ofReal c * F.len P a b

/-- the start hypothesis of J2 at `(z,r)`: from the solid cube `Q_{r/8}(z + r e_1/2)` to the `ρ`-neighbourhood of any `F`-arm, inside `{|x-z| < 9r/4}`, at `G`-cost `≤ c len_F P'` -/
def StartAt (F G : ExtMetric (Space d)) (z : Space d) (r ρ c : ℝ) : Prop :=
  ∀ (P : ℝ → Space d) (a b : ℝ), IsArm F z r P a b → intSetDist G (obox z (9 / 4 * r)) (cbox (z + r • halfPt d) (r / 8)) (nb ρ (tr P a b)) ≤ ENNReal.ofReal c * F.len P a b

/-- **J2 (first comparison)**: `F` source, `G` target; `P` a finite `F`-curve, `L` its length, `K` a bound for the ratios `s_G/s_F` (contained in the constants `H K` of the joining). For every `t` there are a centre `z` close to `P(t)` and `2n₁+1` radii `≤ r₁` with ratios `≥ 100` at which `JoinAt` holds;
at the start there is one radius `R₀ ≥ 100 r₁` for `StartAt`. Curves of diameter `≥ r₀/2` near `P` cost `≥ μ_F`, `≥ μ_G`, and `θ^{-n₁}` beats the quotients. Then `P` has a `G`-partner of length `≤ C K L`, `C = C(θ,H)`, errors `10R₀`.
Proof: finite induction, or largest reachable time; every step gains `≥ θ μ_F` of the length of `P`. (If the end of `P` is in `Q_{2R₀}(z)` the constant curve is a partner.) -/
def StJ2 (d : ℕ) : Prop := 1 ≤ d → ∀ θ H : ℝ, 0 < θ → θ < 1 → 0 < H → ∃ C : ℝ, 0 < C ∧
  ∀ (F G : ExtMetric (Space d)), EucCont F → EucCont G → ∀ (P : ℝ → Space d) (a b : ℝ), FinCurve F univ P a b →
  ∀ (K τ ρ r₀ r₁ R₀ μF μG : ℝ) (n₁ : ℕ), 0 < K → 0 ≤ τ → τ ≤ θ / 2 → 0 ≤ ρ → ρ ≤ r₀ / 20 → 0 < r₀ → r₀ ≤ r₁ → 100 * r₁ ≤ R₀ → 0 < μF → 0 < μG →
  (∀ (Q : ℝ → Space d) (s t : ℝ), FinCurve F (nb (10 * R₀) (tr P a b)) Q s t → Wide Q s t (r₀ / 2) → ENNReal.ofReal μF ≤ F.len Q s t) →
  (∀ (Q : ℝ → Space d) (s t : ℝ), FinCurve G (nb (10 * R₀) (tr P a b)) Q s t → Wide Q s t (r₀ / 2) → ENNReal.ofReal μG ≤ G.len Q s t) →
  (F.len P a b).toReal ≤ μF * θ⁻¹ ^ n₁ → C * K * (F.len P a b).toReal ≤ μG * θ⁻¹ ^ n₁ →
  (∀ t ∈ Icc a b, ∃ z ∈ cbox (P t) (r₀ / 20), ∃ S : Finset ℝ, 2 * n₁ + 1 ≤ S.card ∧ (∀ r ∈ S, r₀ ≤ r ∧ r ≤ r₁ ∧ JoinAt F G z r ρ τ (H * K)) ∧ ∀ r ∈ S, ∀ r' ∈ S, r < r' → 100 * r ≤ r') →
  (∃ z ∈ cbox (P a) (R₀ / 20), StartAt F G z R₀ ρ (H * K)) →
    Partner G P a b (10 * R₀) (ENNReal.ofReal (C * K) * F.len P a b)

/-! ### J3 -/

/-- a usable root `(z,r)` for the length-parametrized curve `P : [0,L] → ℝ^d`, with unit `s`: arms of `A_r(z)` are long, arms of `A_{32r}(z)` are joined at small cost, and `P` does not spend much more time in `Q_{100r}(z)` than in `Q_{20r}(z)` -/
structure Root (F : ExtMetric (Space d)) (P : ℝ → Space d) (L m H τ A₁ : ℝ) (z : Space d) (r s : ℝ) : Prop where
  pos : 0 < s
  lower : ∀ (Q : ℝ → Space d) (a b : ℝ), IsArm F z r Q a b → ENNReal.ofReal (m * s) ≤ F.len Q a b
  join : ∀ (Q : ℝ → Space d) (a b : ℝ) (A : ℝ → Space d) (a' b' : ℝ), IsArm F z (32 * r) Q a b → IsArm F z (32 * r) A a' b' →
    intSetDist F (buf z (32 * r)) (tr A a' b') (tr Q a b) ≤ ENNReal.ofReal (H * s) + ENNReal.ofReal τ * (F.len A a' b' + F.len Q a b)
  time : volume {t ∈ Icc 0 L | P t ∈ cbox z (100 * r)} ≤ ENNReal.ofReal A₁ * volume {t ∈ Icc 0 L | P t ∈ cbox z (20 * r)}

/-- **J3 (improvable fraction)**: `P : [0,L] → S` an `F`-geodesic among the curves in `S`, parametrized by length, `S` contains the `200 r₁`-neighbourhood of `P`; on `[α,β]` the curve is at distance `≥ 200 r₁` from both its ends, and `P(α)`, `P(β)` are not close together. Every point `P(t)`, `t ∈ [α,β]`, has a usable root `(z,r)` with `|z-P(t)| ≤ r/20`,
`r` in a finite set of radii `≤ r₁`, `U z r s` any further property. If `4τA₁ ≤ 1`, there are finitely many of these roots with pairwise disjoint cubes `Q_{4r_k}(z_k)` and intervals `[s_k,t_k] ⊆ [α,β]` on which `P` crosses `A_{r_k}(z_k)` (in one of the two directions), of length `≤ 2H s_k`, with `Σ(t_k - s_k) ≥ (m/2H)(β-α)`. -/
def StJ3 (d : ℕ) : Prop := 1 ≤ d → ∀ (F : ExtMetric (Space d)), EucCont F → ∀ (S : Set (Space d)) (P : ℝ → Space d) (L : ℝ), 0 ≤ L → IsGeod F S P 0 L → LenPar F P L →
  ∀ (m H τ A₁ r₁ : ℝ) (Rad : Finset ℝ), 0 < m → 0 < H → 0 ≤ τ → 0 ≤ A₁ → 4 * τ * A₁ ≤ 1 → (∀ r ∈ Rad, 0 < r ∧ r ≤ r₁) → nb (200 * r₁) (tr P 0 L) ⊆ S →
  ∀ α β : ℝ, 0 ≤ α → α ≤ β → β ≤ L → P β ∉ cbox (P α) (10 * r₁) → (∀ t ∈ Icc α β, P t ∉ obox (P 0) (200 * r₁) ∧ P t ∉ obox (P L) (200 * r₁)) →
  ∀ U : Space d → ℝ → ℝ → Prop, (∀ z r s, U z r s → Root F P L m H τ A₁ z r s) → (∀ t ∈ Icc α β, ∃ (z : Space d), ∃ r ∈ Rad, ∃ s, U z r s ∧ z ∈ cbox (P t) (r / 20)) →
  ∃ (n : ℕ) (z : Fin n → Space d) (r s a b : Fin n → ℝ), (∀ k, r k ∈ Rad ∧ U (z k) (r k) (s k) ∧ α ≤ a k ∧ a k ≤ b k ∧ b k ≤ β ∧ b k - a k ≤ 2 * H * s k ∧
      (IsArm F (z k) (r k) P (a k) (b k) ∨ IsArm F (z k) (r k) (fun u => P (a k + b k - u)) (a k) (b k))) ∧
    Pairwise (fun i k => Disjoint (cbox (z i) (4 * r i)) (cbox (z k) (4 * r k))) ∧ m / (2 * H) * (β - α) ≤ ∑ k, (b k - a k)

/-! ### J4 -/

/-- the further properties of a root which J4 needs: local match with `s_G ≤ K s`, and around every point of `A_r(z)` `N` shells with inner radius `≥ 3ηr`, buffers within `r/40` of the point, and contact for `G` -/
structure Root4 (F G : ExtMetric (Space d)) (H K η ζ C : ℝ) (N : ℕ) (z : Space d) (r s : ℝ) : Prop where
  match_ : ∃ sG : ℝ, 0 < sG ∧ sG ≤ K * s ∧ LocalMatch F G s sG z r (2 * H) η ζ
  junction : ∀ x ∈ shl z r, ∃ (w : Fin N → Space d) (ρ : Fin N → ℝ), (∀ i, 3 * η * r ≤ ρ i ∧ x ∈ cbox (w i) (ρ i / 10) ∧ buf (w i) (ρ i) ⊆ cbox x (r / 40) ∧ Contact G (w i) (ρ i) C) ∧
    Pairwise fun i k => Disjoint (buf (w i) (ρ i)) (buf (w k) (ρ k))

/-- **J4 (one contraction step)**: in the situation of J3 let every point of `P` which is not within `200 r₁` of the ends have a root with the properties `Root` and `Root4`, and let every interval of `P` have a `G`-partner with factor `C_*` and errors `δ ≤ η r₀` (`r₀` a lower bound of the radii). Then `P` has a `G`-partner with errors `1000 r₁` and
factor `(1 + 4C/N) max{(1-λ)C_* + λ(1+ζ')K, (1+ζ')K}`, `λ = m/(2H)`, `ζ' = ζ(1+1/m)`. With `e = 4C/N` this is the map `f` of J5 (`Itr`). (If the ends of `P` are within `500 r₁` of each other the constant curve is a partner.) -/
def StJ4 (d : ℕ) : Prop := 1 ≤ d → ∀ (F G : ExtMetric (Space d)), EucCont F → EucCont G → ∀ (S : Set (Space d)) (P : ℝ → Space d) (L : ℝ), 0 ≤ L → IsGeod F S P 0 L → LenPar F P L →
  ∀ (m H τ A₁ r₀ r₁ K η ζ C Cs δ : ℝ) (N : ℕ) (Rad : Finset ℝ), 0 < m → m ≤ 2 * H → 0 ≤ τ → 0 ≤ A₁ → 4 * τ * A₁ ≤ 1 → 0 < r₀ → (∀ r ∈ Rad, r₀ ≤ r ∧ r ≤ r₁) → nb (200 * r₁) (tr P 0 L) ⊆ S →
  0 < K → 0 < η → η ≤ 1 / 200 → 0 < ζ → 0 < C → 0 < Cs → 0 < N → 0 ≤ δ → δ ≤ η * r₀ →
  (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ L → Partner G P s t δ (ENNReal.ofReal (Cs * (t - s)))) →
  (∀ t ∈ Icc 0 L, P t ∉ obox (P 0) (200 * r₁) → P t ∉ obox (P L) (200 * r₁) → ∃ (z : Space d), ∃ r ∈ Rad, ∃ s, Root F P L m H τ A₁ z r s ∧ Root4 F G H K η ζ C N z r s ∧ z ∈ cbox (P t) (r / 20)) →
    Partner G P 0 L (1000 * r₁) (ENNReal.ofReal ((1 + 4 * C / N) * max ((1 - m / (2 * H)) * Cs + m / (2 * H) * ((1 + ζ * (1 + 1 / m)) * K)) ((1 + ζ * (1 + 1 / m)) * K) * L))

end AlmostSureLFPP.Skel
