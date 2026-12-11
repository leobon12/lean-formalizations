import PositiveQMetric.S17.Hybrid
import PositiveQMetric.S17.ProfileStability

/-!
# SV-17.22 outgoing interface: certificates give membership in the fixed event

Blueprint SV-17, "Outgoing interface and packet boundaries": (iii) pointwise
existence of a strict finite certificate at a successful realization and (iv)
eventual membership in the corresponding fixed working event in an enhanced
coupling. Lemma 13.26 (last paragraph), paper p. 76, text lines 4046–4053.

* `WallCertificate.mem_localWorkingEvent`: a valid certificate places the local
  data point in the fixed local working event of its profile and rational
  constants (all three code sorts: ordinary paths, finite hybrids, eligible
  insertion pairs).
* `WallCertificate.eventually_mem_localWorkingEvent`: with SV-17.17's eventual
  validity, every late approximation lies in the same event.
* `WallCertificate.mem_localWorkingEvent_perturb`: SV-17.19 — for a nearby
  profile from the countable family, membership in that profile's event.

No event is defined through "there exists a certificate"; certificates only
prove membership pointwise (ruling Q7 C2, approved intermediate XR-F15).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped ENNReal

namespace PositiveQMetric.S17

namespace WallCertificate

variable {X : Type*} [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (cert : WallCertificate X)

/-- Membership of one local data point in the fixed local working event. -/
theorem mem_localWorkingEvent {S : Type*} [MeasurableSpace S] (Dm Em : S → LSCMetric X)
    (σ : S) (eligibleX : Set (X × X)) (hv : cert.Valid (Dm σ) (Em σ) eligibleX)
    (hwD : Continuous (cert.weight ∘ (Dm σ).toExtMetric.val))
    {B Bt : Set X} (hconstrB : cert.outerWall.constraint ⊆ B)
    (hleafB : ∀ i, closure (cert.leafOuter i) ⊆ B)
    (hcutB : ∀ R s, closure (cert.cutOuter R s) ⊆ B)
    (hbodyB : cert.body ⊆ B) (hLB : cert.L ⊆ B)
    (other : (n : ℕ) → Fin n → Set X) (hotherW : ∀ n i, Disjoint (other n i) cert.W)
    (hotherU : ∀ n i, Disjoint (other n i) cert.U) (hb : 0 ≤ cert.b)
    (eligible : Set (S × (ArmCode X × ArmCode X)))
    (helig : ∀ p, (σ, p) ∈ eligible → (p.1.1 0, p.2.1 1) ∈ eligibleX) :
    σ ∈ localWorkingEvent Dm Em cert.weight cert.profile B cert.W cert.U Bt cert.Ui cert.A
      cert.b cert.c1 cert.a cert.buffers (ENNReal.ofReal cert.ε₀) (ENNReal.ofReal cert.rRest)
      other eligible :=
  ⟨fun P hP => cert.localPathObligation_of_valid Dm Em σ eligibleX hv hwD hconstrB hleafB hcutB
      hbodyB hLB P hP,
    fun n c hz => cert.localHybridObligation_of_valid Dm Em σ eligibleX hv hwD hconstrB hleafB
      hcutB hbodyB hLB (hotherW n) (hotherU n) hb c hz,
    fun p hp => cert.insertionClause (Dm σ) (Em σ) eligibleX hv _ _ (helig p hp)⟩

/-- SV-17.17 + SV-17.22: eventual validity in an enhanced coupling gives
eventual membership of the approximating local data in the same fixed event. -/
theorem eventually_mem_localWorkingEvent {S : Type*} [MeasurableSpace S]
    (Dm Em : S → LSCMetric X) (σn : ℕ → S) (eligibleX : ℕ → Set (X × X))
    (hv : ∀ᶠ n in atTop, cert.Valid (Dm (σn n)) (Em (σn n)) (eligibleX n))
    (hwD : ∀ n, Continuous (cert.weight ∘ (Dm (σn n)).toExtMetric.val))
    {B Bt : Set X} (hconstrB : cert.outerWall.constraint ⊆ B)
    (hleafB : ∀ i, closure (cert.leafOuter i) ⊆ B)
    (hcutB : ∀ R s, closure (cert.cutOuter R s) ⊆ B)
    (hbodyB : cert.body ⊆ B) (hLB : cert.L ⊆ B)
    (other : (n : ℕ) → Fin n → Set X) (hotherW : ∀ n i, Disjoint (other n i) cert.W)
    (hotherU : ∀ n i, Disjoint (other n i) cert.U) (hb : 0 ≤ cert.b)
    (eligible : Set (S × (ArmCode X × ArmCode X)))
    (helig : ∀ n p, (σn n, p) ∈ eligible → (p.1.1 0, p.2.1 1) ∈ eligibleX n) :
    ∀ᶠ n in atTop, σn n ∈ localWorkingEvent Dm Em cert.weight cert.profile B cert.W cert.U Bt
      cert.Ui cert.A cert.b cert.c1 cert.a cert.buffers (ENNReal.ofReal cert.ε₀)
      (ENNReal.ofReal cert.rRest) other eligible := by
  filter_upwards [hv] with n hn
  exact cert.mem_localWorkingEvent Dm Em (σn n) (eligibleX n) hn (hwD n) hconstrB hleafB hcutB
    hbodyB hLB other hotherW hotherU hb eligible (helig n)

/-- SV-17.19 + SV-17.22: a valid certificate and a nearby profile `g` (from the
countable family of SV-17.18) give membership in `g`'s working event, with the
rescaled constants of the perturbed certificate. -/
theorem mem_localWorkingEvent_perturb {S : Type*} [MeasurableSpace S]
    (Dm Em : S → LSCMetric X) (σ : S) (eligibleX : Set (X × X))
    (hv : cert.Valid (Dm σ) (Em σ) eligibleX)
    (g : X → ℝ) (t : ℝ) (hξ : 0 ≤ cert.ξ) (ht : 0 ≤ t)
    (herr : UniformProfileError cert.profile g t) (hgc : Continuous g)
    (hgsupp : ∀ x, x ∉ cert.collector → g x = 0) (hgpos : ∀ x, 0 < g x → x ∈ cert.Z)
    (hres : cert.PerturbedReserves t)
    (hwD : Continuous ((fun x => Real.exp (-cert.ξ * g x)) ∘ (Dm σ).toExtMetric.val))
    {B Bt : Set X} (hconstrB : cert.outerWall.constraint ⊆ B)
    (hleafB : ∀ i, closure (cert.leafOuter i) ⊆ B)
    (hcutB : ∀ R s, closure (cert.cutOuter R s) ⊆ B)
    (hbodyB : cert.body ⊆ B) (hLB : cert.L ⊆ B)
    (other : (n : ℕ) → Fin n → Set X) (hotherW : ∀ n i, Disjoint (other n i) cert.W)
    (hotherU : ∀ n i, Disjoint (other n i) cert.U) (hb : 0 ≤ cert.b)
    (eligible : Set (S × (ArmCode X × ArmCode X)))
    (helig : ∀ p, (σ, p) ∈ eligible → (p.1.1 0, p.2.1 1) ∈ eligibleX) :
    σ ∈ localWorkingEvent Dm Em (fun x => Real.exp (-cert.ξ * g x)) g B cert.W cert.U Bt cert.Ui
      cert.A cert.b cert.c1 cert.a cert.buffers (ENNReal.ofReal cert.ε₀)
      (ENNReal.ofReal cert.rRest) other eligible :=
  (cert.perturb g t hξ ht herr hgc hgsupp hgpos hres).mem_localWorkingEvent Dm Em σ eligibleX
    (cert.valid_perturb g t hξ ht herr hgc hgsupp hgpos hres hv) hwD hconstrB hleafB hcutB
    hbodyB hLB other hotherW hotherU hb eligible helig

end WallCertificate

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.WallCertificate.mem_localWorkingEvent
#print axioms PositiveQMetric.S17.WallCertificate.eventually_mem_localWorkingEvent
#print axioms PositiveQMetric.S17.WallCertificate.mem_localWorkingEvent_perturb
