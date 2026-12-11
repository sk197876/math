(** Federer (1969), 5.2.3, p. 536: every fixed coordinate
    two-by-two minor of a compact smooth gradient has
    integral zero on the whole space. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanScalarCoordinateMaps EuclideanDistributionMeasureContext EuclideanLebesgueDimensions
  InnerNorm InnerMetric HilbertFormCompactness NormRegularity NormRegularityLinearMaps
  NormClassOneUP NormDifferentialUP NormDifferentialDirectional ProductInnerDifferential NormDirectionalClassLoss
  CurrentMapDifferential SmoothCompactSet MeasureIntegralUP SummableRealFunctionUP
  EllipticSystemForms EllipticCompactMinor EllipticMixedDirectionals.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section GradientMinorZero.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation NT := (real_norm_metric_space GX).
Local Notation T := (inner_metric_space hX).
Local Notation NR := (fun a : R^o => `|a|).
Local Notation GR := (@scalar_absolute_value_norm R).
Local Notation C1 := (fun f D => is_norm_class_one_field NX NR setT f D).
Local Notation coord := (@euclidean_scalar_coordinate_map R k).
Local Notation e := (@coordinate_basis R m).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Variable theta : X -> Y.
Variables (i0 i1 : 'I_m) (j0 j1 : 'I_k).
Local Notation D := (@current_map_differential R m k setT theta).

(** Source for [elliptic_gradient_coordinate_minor_zero]:
    the vanishing integral used for every frozen coefficient
    in the variable-coefficient example, Federer 5.2.3, p. 536. *)
Theorem elliptic_gradient_coordinate_minor_zero :
  is_elliptic_system_test setT theta ->
  is_measure_integral mu (real_total_integrand (fun x =>
    D x (e i0) j0 * D x (e i1) j1 - D x (e i1) j0 * D x (e i0) j1)) (0 : R)%:E.
Proof.
move=> [hT [K [hK [_ hOff]]]].
have hKN := continuous_compact
  (continuous_subspaceT (@euclidean_distribution_inner_to_norm R m)) hK.
change (@compact NT ((fun x : X => x) @` K)) in hKN.
rewrite image_id in hKN.
pose C := @Build_smooth_compact_set R X NX GX setT K (fun _ _=>Logic.I) hKN.
pose u x := coord j0 (theta x).
pose v x := coord j1 (theta x).
have hCoord j n := @norm_class_postcompose_linear R X Y R^o NX NY NR
  GX GY GR setT theta (coord j) n (euclidean_scalar_coordinate_bounded j) (hT n).
have [F hF] := (@norm_class_firstP R X R^o NX NR GX GR setT u).1 (hCoord j0 1%N).
have [G hG] := (@norm_class_firstP R X R^o NX NR GX GR setT v).1 (hCoord j1 1%N).
have hFu (x : X) : F x = hom_comp (coord j0) (D x).
  apply: (@norm_differential_unique R X R^o NX NR GX GR setT u x (F x)
    (hom_comp (coord j0) (D x))).
  - exact (@norm_class_one_differential R X R^o NX NR setT u F hF x Logic.I).
  exact (@norm_differential_postcompose_linear R X Y R^o NX NY NR GX GY GR setT theta
    x (D x) (coord j0) (euclidean_scalar_coordinate_bounded j0)
    (@current_map_differential_actual R m k setT theta hT x Logic.I)).
have hGv (x : X) : G x = hom_comp (coord j1) (D x).
  apply: (@norm_differential_unique R X R^o NX NR GX GR setT v x (G x)
    (hom_comp (coord j1) (D x))).
  - exact (@norm_class_one_differential R X R^o NX NR setT v G hG x Logic.I).
  exact (@norm_differential_postcompose_linear R X Y R^o NX NY NR GX GY GR setT theta
    x (D x) (coord j1) (euclidean_scalar_coordinate_bounded j1)
    (@current_map_differential_actual R m k setT theta hT x Logic.I)).
have hGd x := @norm_class_one_differential R X R^o NX NR setT v G hG x Logic.I.
have hRegular (w : X) := @norm_directional_class_loss R X R^o NX NR GX GR v G w 1%N
  (hCoord j1 2%N) hGd.
have [G0 hG0] := (@norm_class_firstP R X R^o NX NR GX GR setT
  (fun x => G x (e i0))).1 (hRegular (e i0)).
have [G1 hG1] := (@norm_class_firstP R X R^o NX NR GX GR setT
  (fun x => G x (e i1))).1 (hRegular (e i1)).
have hMix x : G0 x (e i1) = G1 x (e i0).
  exact: (@elliptic_mixed_directionals_commute R X R^o NX NR GX GR v G hGd
    (hCoord j1 2%N) x (e i0) (e i1) (G0 x) (G1 x)
    (@norm_class_one_differential R X R^o NX NR setT (fun y=>G y (e i0)) G0 hG0 x Logic.I)
    (@norm_class_one_differential R X R^o NX NR setT (fun y=>G y (e i1)) G1 hG1 x Logic.I)).
have hu0 x : ~ smooth_compact_carrier C x -> u x=0.
  move=> hx; rewrite /u (hOff x hx).
  change ((0:Y) j0 = 0); by rewrite ffunE.
have hI := @elliptic_compact_minor_integral_zero R m C u v F G G0 G1
  (e i0) (e i1) hF hG hG0 hG1 hMix hu0.
have hEq : (fun x : T => F x (e i0) * G x (e i1) - F x (e i1) * G x (e i0)) =
    (fun x : T => D x (e i0) j0 * D x (e i1) j1 - D x (e i1) j0 * D x (e i0) j1).
  by apply: funext=> x; rewrite (hFu x) (hGv x) !hom_compE.
by rewrite hEq in hI.
Qed.
End GradientMinorZero.
