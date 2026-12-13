import Mathlib

/-!
# Is there a PDE for this phenomenon?

Source: https://mathoverflow.net/questions/86943
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same
ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the
translation before merging.

Reading choices:
* The source asks, for a closed surface with no boundary: an incompressible
  fluid starts upwelling at a point at a constant rate and spreads across the
  surface; is there a physical law, like the heat equation, describing the
  flow; will the fluid eventually cover the whole surface; and once the
  surface is covered, if sinks are allowed to keep the fluid volume on the
  surface constant, will there be an equilibrium distribution of the flow?
* The MathOverflow answers identify the governing law as the Navier-Stokes
  equations with sources and sinks, a free-boundary problem (answers by
  Christopher A. Wong and Richard Montgomery). Mathlib has no
  Navier-Stokes or free-boundary theory, so the PDE itself is not encoded
  here; that is the concrete blocker for the first question, recorded here
  rather than hidden.
* The second and third questions have precise integral consequences of the
  PDE that are encoded and asked here: incompressibility with constant
  influx is the conservation law saying the covered area grows at the influx
  rate until coverage, so on a closed surface of finite area the fluid
  covers the surface almost everywhere by time area/rate; and a diffusion
  (heat-type) equilibrium with prescribed total volume exists and is given
  by a constant density, since diffusion annihilates constants. The
  Laplacian field below records exactly that diffusion input, and the
  volume field records exactly the conservation law. Neither field states
  the conclusions: coverage is derived from the volume law by measure
  arithmetic, and equilibrium is constructed from the constant density.
-/

namespace OMA.S_mo_86943

open MeasureTheory

/-- Data of the spreading film on a closed surface: the surface is the
measure space `α` with finite positive area `μ`; `covered t` is the covered
region at time `t`; incompressibility with constant influx `rate` is the
volume law, capped at the total area once the surface is covered; and
`laplacian` is the diffusion operator of the spreading law. -/
structure FluidData (α : Type*) [MeasurableSpace α] (μ : Measure α) where
  rate : ℝ
  rate_pos : 0 < rate
  area_pos : 0 < μ Set.univ
  area_ne_top : μ Set.univ ≠ ⊤
  covered : ℝ → Set α
  covered_measurable : ∀ t, MeasurableSet (covered t)
  covered_mono : ∀ s t : ℝ, s ≤ t → covered s ⊆ covered t
  volume : ∀ t : ℝ, 0 ≤ t →
    μ (covered t) = ENNReal.ofReal (min (rate * t) (μ Set.univ).toReal)
  laplacian : (α → ℝ) →ₗ[ℝ] (α → ℝ)
  lap_const : ∀ c : ℝ, laplacian (fun _ => c) = 0

/-- An equilibrium distribution of density `h` at total volume `V0`: the
diffusion vanishes on `h`, the density is nonnegative, and its total volume
is `V0`. -/
def IsEquilibrium {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (D : FluidData α μ) (h : α → ℝ) (V0 : ℝ) : Prop :=
  D.laplacian h = 0 ∧ (∀ x, 0 ≤ h x) ∧ ∫ x, h x ∂μ = V0

theorem main : ∀ (α : Type*) [MeasurableSpace α] (μ : Measure α)
    (D : FluidData α μ),
    (∀ t : ℝ, 0 ≤ t → (μ Set.univ).toReal ≤ D.rate * t →
      μ (D.covered t)ᶜ = 0) ∧
    (∀ V0 : ℝ, 0 ≤ V0 → V0 ≤ (μ Set.univ).toReal →
      ∃ h, IsEquilibrium D h V0) := by
  sorry

end OMA.S_mo_86943
