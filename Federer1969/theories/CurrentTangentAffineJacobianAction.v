(** Federer (1969), 4.3.17(1), p. 457. The actual linear
    chart limit has the oriented Hausdorff action of its affine
    plane. Its top Jacobian is the exact normalizing coefficient. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear GrassmannAbbreviations
  EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  InnerMetric HilbertFormCompactness FiniteCoordinates ExteriorGrading
  FiniteExteriorPowers ExteriorMaps AlternatingPairing PairingLinear
  OrthogonalMaps AdjointUP Adjoint AdjointLaws InnerProductLaws
  PolarFactorisationUP EuclideanLinearJacobian EuclideanLinearIntrinsicFactor
  EuclideanLebesgueDimensions EuclideanHausdorffLebesgue
  EuclideanLebesgueDeterminant HausdorffMeasure HausdorffIsometricEmbedding
  CurrentSpaces CurrentDensityAction CurrentTangentAffineModel
  CurrentTangentAffineIsometricAction MeasureUP MeasureRestriction
  MeasurePushforward MeasureScaleIntegral SummableRealFunctionUP
  MeasureFiniteRealScaleIntegral
  MeasureIntegralUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentAffineJacobianAction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X i := (R_n R i).
Local Notation NX i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation IT i := (inner_metric_space (@euclidean_inner_productP R i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun (x : X i) (_ : True) =>
  @norm_full_domain_interior R (X i) (NX i) x).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation H := (@hausdorff_measure R (IT n) m).
Local Notation top := (e_lambda (@coordinate_basis R m) (ord_tuple m)).
Variable i : Hom (X m) (X n).
Variable b : X n.
Local Notation f := (fun x : X m => b + i x).
Local Notation U := (f @` (Full m)).
Local Notation w := (exterior_power_map (hom_as_linear i) m top).
Local Notation J := (@euclidean_linear_jacobian R m n m i).
Local Notation mu := (measure_pushforward f Leb).

(** Source for [current_tangent_affine_jacobian_measure]:
    The all-set Hausdorff model follows from the actual polar factorization
    in 1.7.3, the Euclidean determinant image law in 2.7.16, and 2.10.11.
    This supplies the normalization in Federer 4.3.17(1), p. 457, even for
    the unbounded full plane. *)
Lemma current_tangent_affine_jacobian_measure : (m <= n)%N ->
  measure_restrict H U = measure_scale J mu.
Proof.
move=> hmn.
have [K [O [hFactor hJacobian]]] := euclidean_linear_intrinsic_factor_exists i
  hmn.
pose F (x : X m) := b + O x.
pose p := @inner_adjoint R (X m) (X n)
  (@euclidean_inner_product R m) (@euclidean_inner_product R n)
  (@euclidean_inner_productP R m) (@euclidean_inner_productP R n)
  m (@coordinate_basis R m) (@coordinate_basisP R m) O.
pose g (y : X n) := p (y - b).
have hAdj : is_adjoint (@euclidean_inner_product R m)
    (@euclidean_inner_product R n) O p.
  exact: (@inner_adjointP R (X m) (X n)
    (@euclidean_inner_product R m) (@euclidean_inner_product R n)
    (@euclidean_inner_productP R m) (@euclidean_inner_productP R n)
    m (@coordinate_basis R m) (@coordinate_basisP R m) O).
have hOrth := injection_factor_orthogonal hFactor.
have hCancel : cancel F g.
  move=> x; rewrite /g /F (addrC b (O x)) addrK.
  apply: (inner_vectors_ext (@euclidean_inner_productP R m))=> y.
  by rewrite hAdj hOrth.
have hDist x y : mdist (F x : IT n) (F y : IT n) =
    mdist (x : IT m) (y : IT m).
  rewrite !inner_metric_distanceE /F opprD addrACA subrr add0r -linearB.
  exact: (orthogonal_map_norm (@euclidean_inner_productP R m)
    (@euclidean_inner_productP R n) hOrth (x - y)).
have hI x : F (K x) = f x.
  by rewrite /F (injection_factor_equation hFactor) hom_as_linearE.
apply: funext=> A.
rewrite /measure_restrict /measure_scale /measure_pushforward.
have e : (f @` (f @^-1` A)) = U `&` A.
  apply/seteqP; split=> y.
  - move=> [x hx <-]; split; first by exists x.
    exact hx.
  move=> [[x _ <-] hx]; by exists x.
have eF : f @` (f @^-1` A) = F @` ((K : X m -> X m) @` (f @^-1` A)).
  apply/seteqP; split=> y.
  - move=> [x hx <-]; exists (K x); [by exists x|exact: hI].
  move=> [u [x hx <-] <-]; exists x; [exact hx|exact: esym (hI x)].
rewrite -e eF (@hausdorff_isometric_embedding_invariance R (IT m) (IT n)
  F g hCancel hDist m ((K : X m -> X m) @` (f @^-1` A))).
rewrite (@euclidean_hausdorff_spherical_lebesgue R m _).1.
by rewrite euclidean_lebesgue_linear_image hJacobian.
Qed.

Variable j : Hom (X n) (X m).
Hypothesis hi : cancel i j.
Local Notation S := (@current_tangent_affine_model R h2 n m i j hi b).

(** Source for [current_tangent_affine_jacobian_action]: the actual
    limiting affine chart in Federer 4.3.17(1), p. 457, integrates
    its normalized constant vector against the actual Hausdorff
    measure on the associated plane. *)
Theorem current_tangent_affine_jacobian_action : (m <= n)%N ->
  @is_current_density_action R h2 n m (measure_restrict H U)
    (fun _ => J^-1 *: w) S.
Proof.
move=> hmn phi.
have hJ : 0 < J := (@euclidean_linear_jacobian_top_positive R m n i).2
  (can_inj hi).
pose ev := @current_test_value R h2 n (Full n) (hFull n) m.
pose F x := pairing w (ev phi x).
pose v := @current_value R h2 n (Full n) (hFull n) m S phi.
have hI := @current_tangent_affine_image_action R h2 n m i j hi b phi.
have hm := @measure_pushforward_is_measure R (X m) (X n) f Leb
  (euclidean_lebesgue_is_measure R m).
have hScaled := @measure_finite_real_total_scale_integral R (X n) mu hm
  F v J^-1 hI.
have hIntegral := @measure_scale_integral R (X n) mu hm J hJ
  (real_total_integrand (fun x => J^-1 * F x)) (J^-1 * v)%:E hScaled.
rewrite -EFinM mulrA mulfV ?(gt_eqF hJ) // mul1r in hIntegral.
rewrite -(current_tangent_affine_jacobian_measure hmn) in hIntegral.
have e : (fun x : X n => pairing (J^-1 *: w) (ev phi x)) =
    (fun x : X n => J^-1 * F x).
  apply: funext=> x; exact: (bilZl (@pairing_bilinear R (X n) R^o m)).
change (is_measure_integral (measure_restrict H U)
  (real_total_integrand (fun x => pairing (J^-1 *: w) (ev phi x))) v%:E).
by rewrite e.
Qed.
End CurrentTangentAffineJacobianAction.
