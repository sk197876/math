(** Federer (1969), 4.1.31, p. 391:
    on the tangent plane oriented by
    a simple unit vector, the
    intrinsic Jacobian is the norm
    of its actual exterior image.
    Reuse the orthogonal-frame proof of
    3.2.26(3), p. 262, for the
    original ambient differential. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import Hom TensorUP ModuleQuotient GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct EuclideanLinearMaps InnerNorm
  HilbertFormCompactness ExteriorGrading ExteriorMaps ExteriorMapScaling
  ExteriorNorm ExteriorNormNaturality ExteriorOperatorEstimate
  SimpleUnitPartialExteriorNorm OrthogonalMaps EuclideanLinearJacobian
  EuclideanTopExteriorVolume AssociatedSubspace PartialFunctionUP
  PartialExteriorNormUP PartialExteriorIsometricChart.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [simple_unit_partial_linear_exterior_norm]:
    the intrinsic normalizing denominator
    in the diffeomorphism case of
    4.1.30–4.1.31, pp. 388, 391.
    Only actual tangent-domain values
    enter the partial graph. The
    ambient linear map is not
    substituted outside that graph. *)
Theorem simple_unit_partial_linear_exterior_norm (R : realType) m n k
    (xi : exterior_power (R_n R n) m)
    (L : Hom (R_n R n) (R_n R k))
    (d : partial_function (R_n R n) (R_n R k)) :
  simple xi ->
  exterior_norm (euclidean_two_nonzero R) (@euclidean_inner_productP R n) xi = 1 ->
  (forall v w, partial_function_graph d v w <->
    FedererSimple.T xi v /\ L v=w) ->
  is_partial_exterior_norm m d
    (exterior_norm (euclidean_two_nonzero R) (@euclidean_inner_productP R k)
      (exterior_power_map (hom_as_linear L) m xi)).
Proof.
move=> hSimple hUnit hGraph.
have [f [eta [hF [hRange [hMap hEta]]]]] :=
  @simple_unit_orthogonal_frame_lift R m n xi hSimple hUnit.
pose D := hom_of_linear f.
pose H := hom_comp L D.
have hCoordinate v w : partial_function_graph d v w <->
    exists x,D x=v /\ H x=w.
  split.
  - move=> hValue; have [hv hw] := (hGraph v w).1 hValue.
    have [x hx] := (hRange v).2 hv.
    exists x; split; first exact hx.
    change (L (f x)=w); by rewrite hx.
  - move=> [x [hx hw]]; apply: (hGraph v w).2; split.
    + apply: (hRange v).1; by exists x.
    + rewrite -hx; exact hw.
have hNorm := @partial_exterior_isometric_chart_norm R m n k m D H d hF hCoordinate.
have hImage : exterior_power_map (hom_as_linear H) m eta=
    exterior_power_map (hom_as_linear L) m xi.
  have hLinear : exterior_power_map (hom_as_linear H) m eta=
      exterior_power_map (linear_comp (hom_as_linear L) f) m eta.
    apply: exterior_power_map_ext=> x; reflexivity.
  by rewrite hLinear -exterior_power_map_composition hMap.
have hScale := @euclidean_top_exterior_volume_scale R m k H eta.
rewrite hImage hEta mulr1 in hScale.
by rewrite -hScale in hNorm.
Qed.
