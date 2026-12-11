(** Federer (1969), 4.1.31(1), p. 389:
    the original orientation current belongs
    to the locally rectifiable class.
    Cut to a compact neighbourhood and
    use the earlier integer-density theorem.
    This also treats points outside B
    at which the manifold accumulates. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormBoundedLinearTopology InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct ExteriorGrading AlternatingForms AlternatingPairing PairingLinear
  CurrentCoefficientNorms CurrentSpaces CurrentEvaluation CurrentSupportGeometry
  CurrentSupportAgreement SmoothFunctionSpaceUP SmoothFunctionSupport
  SmoothTestSpaces SmoothCompactSet SmoothCompactNeighbourhoods
  EuclideanSubmanifoldUP SubmanifoldOrientationUP
  SubmanifoldOrientationExtension SubmanifoldOrientationCompactField
  SubmanifoldOrientationCurrentUP SubmanifoldOrientationAmbientAction
  CurrentRectifiableFieldUP CurrentRectifiableSourceUP CurrentRectifiableSourceExistence
  CurrentRectifiableSourceLocalAgreement
  CurrentIntegerSimpleDensityRectifiable IntegralCurrentClassesUP
  HausdorffMeasure InnerOwnNormTopology MeasureUP MeasureIntegralUP
  MeasureIntegralUniqueness SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [submanifold_orientation_current_locally_rectifiable]:
    the locally rectifiable assertion in
    4.1.31(1), p. 389, with
    the exact germ definition of
    4.1.24, p. 381. The only
    measure assumption is the printed
    finiteness on compact subsets of U. *)
Theorem submanifold_orientation_current_locally_rectifiable
    (R : realType) (h2 : (1+1 : R) != 0) n m
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (B : set (R_n R n))
    (zeta : set_type (B : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m))
    (T : @current_space R h2 n U hU m) :
  (0<m)%N -> @is_euclidean_submanifold R n m 1 B ->
  B `<=` U ->
  (forall K : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))),
    compact K -> K `<=` U ->
    (@hausdorff_measure R
      (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)))
      m (B `&` K) < +oo)%E) ->
  @is_submanifold_orienting_field R h2 n m B zeta ->
  @is_submanifold_orientation_current R h2 n m U hU B zeta T ->
  @is_locally_rectifiable_current R h2 n U hU m T.
Proof.
move=> hM hB hBU hFinite hZeta hT x hUx.
pose X := R_n R n.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose XT := real_norm_metric_space hNX.
pose BT := [the topologicalType of set_type (B : set XT)].
pose J := @smooth_compact_singleton R X NX hNX U x hUx.
have [K hInterior] := @smooth_compact_neighbourhood_exists R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) U hU J.
have hFin : (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m
    (B `&` smooth_compact_carrier K) < +oo)%E.
  rewrite -inner_own_norm_hausdorff.
  exact: (@hFinite _ (smooth_compact_is_compact K) (smooth_compact_in_domain K)).
have [xi [hXi [hXiOn [hXiOff hInteger]]]] :=
  @submanifold_orientation_compact_field R h2 n m U B zeta K hB hZeta hFin.
have [S hS] := @current_rectifiable_source_exists R h2 n m U hU K xi hXi.
have [L hRect] := @current_integer_simple_density_rectifiable
  R h2 n m U hU K xi S hXi hS hInteger.
have [g [hOn [hOff _]]] :=
  @submanifold_orientation_measurable_extension R h2 n m B zeta hB hZeta.
have hAmbient := @submanifold_orientation_current_ambient_action
  R h2 n m U hU B zeta g T hB hOn hOff hT.
have [r [hR hBall]] := @hInterior x (erefl x).
pose W := [set y : X | NX (y-x) < r].
have hW : @open XT W.
  rewrite openE=> y hY.
  apply: (@norm_domain_interior_neighbourhood R X NX hNX W y).1.
  exact (@norm_open_ball_domain_interior R X NX hNX x r y hY).
have hWx : W x.
  change (is_true (NX (x-x) < r)).
  have hZero : NX 0 = 0 := real_seminorm_zero hNX.1.
  by rewrite subrr hZero.
have hWK : W `<=` smooth_compact_carrier K.
  move=> y hY; have hInside := hBall (y-x) hY.
  have hPoint : x+(y-x)=y by rewrite addrC subrK.
  by rewrite hPoint in hInside.
have hFieldAgreement y (hWy : W y) : g y = xi y.
  case: (pselect (B y))=> hBY.
  - pose b : BT := exist _ y (mem_set hBY).
    exact (eq_trans (hOn b) (esym (hXiOn b (@hWK y hWy)))).
  - exact (eq_trans (hOff y hBY)
      (esym (hXiOff y (fun hy : (B `&` smooth_compact_carrier K) y => hBY hy.1)))).
have hAgree := @current_rectifiable_source_local_agreement R h2 n m U W hU g xi T S
  hAmbient hS hFieldAgreement.
have hOutside := @current_support_difference_agreement R h2 n m U hU T S W hW hAgree.
exists S; split; first by exists L.
move=> hSupport; exact: (hOutside x hSupport).2 hWx.
Qed.
