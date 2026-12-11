(** Giusti (2003), section 10.2, equation (10.20). Multiplying
    a compact smooth approximant by the cutoff or its square gives
    the two tests used in the Caccioppoli calculation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric Hom NormHigherCurveDerivativeUP
  NormRegularity NormRegularityBilinear NormRegularityOperations NormClassOneUP NormDifferentialUP
  EllipticSystemForms EllipticTestExtension EllipticCutoffDifferential CurrentMapDifferential.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryCaccioppoliSmoothTests.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NS := (fun z : R^o => Num.norm z).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation d S f := (@current_map_differential R m k S f).

Theorem giusti_10_20_cutoff_smooth_test (U V : set E) (eta : X -> R^o) (theta : X -> Y) (K : set E) :
  (forall x, V x -> norm_domain_interior NX V x) ->
  compact K -> K `&` U `<=` V -> (forall x, ~ K x -> eta x=0) ->
  norm_class_all_orders GX GS setT eta -> is_elliptic_system_test U theta ->
  is_elliptic_system_test V (fun x => eta x*:theta x).
Proof.
move=> hV hK hKV hEtaOff hEta hTheta.
have hFull := (@elliptic_test_whole_extension R m k U theta hTheta).1.
split.
- move=> j.
  apply: (@norm_class_open_restriction R X Y NX NY GX GY setT V _ j (fun _ _ => Logic.I) hV).
  exact: (@norm_class_scalar_product R X Y NX NY GX GY setT eta theta j (hEta j) (hFull j)).
have [P [hP [hPU hOff]]] := hTheta.2.
exists (K `&` P); split.
- have hKC := compact_closed (@metric_hausdorff R E) hK.
  have hPC := compact_closed (@metric_hausdorff R E) hP.
  exact: (@subclosed_compact E (K `&` P) K (closedI hKC hPC) hK (fun _ hx => hx.1)).
split.
- by move=> x [hKx hPx]; exact: (@hKV x (conj hKx (@hPU x hPx))).
move=> x hx; case: (pselect (K x))=> hk; last by rewrite hEtaOff // scale0r.
have hp : ~ P x by move=> h; exact: hx (conj hk h).
by rewrite hOff // scaler0.
Qed.

Theorem giusti_10_20_cutoff_test_gradients (U : set X) (eta : X -> R^o) (J : X -> Hom X R^o) (theta : X -> Y) :
  is_norm_class_one_field NX NS setT eta J -> is_elliptic_system_test U theta ->
  forall x, let P := hom_comp (scalar_coefficient_linear_map (theta x)) (J x) in
    d setT (fun z => eta z*:theta z) x = P+eta x*:d setT theta x /\
    d setT (fun z => (eta z)^+2*:theta z) x = (2*eta x)*:P+(eta x)^+2*:d setT theta x.
Proof.
move=> hEta hTheta x.
have hFull := (@elliptic_test_whole_extension R m k U theta hTheta).1.
exact: (@elliptic_two_cutoff_differentials R m k setT eta theta x (J x) (d setT theta x)
  (@norm_class_one_differential R X R^o NX NS setT eta J hEta x Logic.I)
  (@current_map_differential_actual R m k setT theta hFull x Logic.I)).
Qed.
End BoundaryCaccioppoliSmoothTests.
