/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoxIntegral.Oriented.Calculus
public import TauCeti.Analysis.Green.Cell
public import TauCeti.Analysis.Calculus.Deriv.Projection

/-!
# Gauge integrals along graph arcs

For a graph continuous on an interval and differentiable except at countably many points,
the `P dx` integral along a vertical cell graph is the ordinary integral of `P` over the base
interval. A horizontal cell graph satisfies the corresponding `Q dy` formula. These statements
use the actual raw-curve derivative and the Henstock integral, without bounded graph speed or
absolute continuity. Constant-coordinate arcs have zero integral in the unused direction.
Graph reparametrization permits backtracking and unbounded speed, even when exceptional graph
levels have uncountable preimages under the parametrization.

-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti.Green

/-- Gauge integration on a graph depends only on the endpoint graph coordinates. The
parametrization may backtrack and have unbounded speed, and exceptional graph levels may have
uncountable preimages. Both coordinate directions use this same substitution theorem. -/
theorem hasHenstockIntervalIntegral_graph_reparam (d : Coordinate) {a b c e : ℝ}
    {graph θ θ' : ℝ → ℝ} {P : ℂ → ℝ} {s S : Set ℝ} (hs : s.Countable) (hS : S.Countable)
    (hgraph : ContinuousOn graph (Icc c e))
    (hdgraph : ∀ t ∈ Ioo c e \ S, DifferentiableAt ℝ graph t)
    (hP : ContinuousOn P (d.graph graph '' Icc c e))
    (hθ : ContinuousOn θ (uIcc a b)) (hdθ : ∀ t ∈ uIoo a b \ s, HasDerivAt θ (θ' t) t)
    (hmap : MapsTo θ (uIcc a b) (Icc c e)) :
    TauCeti.BoxIntegral.HasHenstockIntervalIntegral
      (fun t ↦ P (d.graph graph (θ t)) * d.proj (deriv (d.graph graph ∘ θ) t))
      a b (∫ t in θ a..θ b, P (d.graph graph t)) := by
  have hc : ContinuousOn (P ∘ d.graph graph) (Icc c e) :=
    hP.comp (d.continuousOn_graph hgraph) (mapsTo_image _ _)
  have hdγ : ∀ t ∈ uIoo a b \ s, θ t ∉ S ∪ {c, e} →
      DifferentiableAt ℝ (d.graph graph ∘ θ) t := by
    intro t ht havoid
    exact d.differentiableAt_graph_comp hdgraph (hdθ t ht).differentiableAt
      (hmap (uIoo_subset_uIcc_self ht.1)) havoid
  have hcoord : d.proj ∘ (d.graph graph ∘ θ) = θ := by
    ext t
    simp only [Function.comp_apply, Coordinate.proj_graph]
  have he := ContinuousLinearMap.apply_deriv_ae_eq (a := min a b) (b := max a b) d.proj hcoord hs
    (hS.union (Set.toFinite ({c, e} : Set ℝ)).countable) hdθ hdγ
  have h := TauCeti.BoxIntegral.hasHenstockIntervalIntegral_deriv_smul_comp hs hθ hdθ
    (hc.mono (image_subset_iff.mpr hmap))
  apply h.congr_ae
  filter_upwards [he] with t ht
  simp only [Function.comp_apply, smul_eq_mul, ht, mul_comm]

/-- Gauge integration on a graph equals the ordinary integral over its base coordinate. -/
theorem hasHenstockIntervalIntegral_graph (d : Coordinate) {a b : ℝ}
    {graph : ℝ → ℝ} {P : ℂ → ℝ} {S : Set ℝ} (hS : S.Countable)
    (hgraph : ContinuousOn graph (uIcc a b))
    (hdgraph : ∀ t ∈ uIoo a b \ S, DifferentiableAt ℝ graph t)
    (hP : ContinuousOn P (d.graph graph '' uIcc a b)) :
    TauCeti.BoxIntegral.HasHenstockIntervalIntegral
      (fun t ↦ P (d.graph graph t) * d.proj (deriv (d.graph graph) t))
      a b (∫ t in a..b, P (d.graph graph t)) := by
  simpa only [Function.comp_id, id_eq] using
    hasHenstockIntervalIntegral_graph_reparam d countable_empty hS hgraph hdgraph hP
      (θ := id) (θ' := fun _ ↦ 1) continuousOn_id (fun t _ ↦ hasDerivAt_id t)
      (fun _ ht ↦ ht)

/-- A raw curve with constant projection contributes zero to that coordinate one-form.
No regularity of its other coordinate or of the field is needed. -/
theorem hasHenstockIntervalIntegral_of_projection_constant (L : ℂ →L[ℝ] ℝ) {a b c : ℝ}
    {γ : ℝ → ℂ} (hγ : ∀ t, L (γ t) = c) (P : ℂ → ℝ) :
    TauCeti.BoxIntegral.HasHenstockIntervalIntegral (fun t ↦ P (γ t) * L (deriv γ t)) a b 0 := by
  have hd (t : ℝ) : L (deriv γ t) = 0 := L.apply_deriv_eq_zero_of_forall_eq hγ t
  simpa only [hd, mul_zero, smul_zero] using
    TauCeti.BoxIntegral.hasHenstockIntervalIntegral_const (0 : ℝ) a b

end TauCeti.Green
