(** Federer (1969), 5.2.8(1), p. 544: the flux of
    θ e_i through a sphere equals the integral of D_i θ over
    the ball. The normal coordinate is w_i/|w|. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions classical_sets
  reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormClassOneUP InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct InnerNormConnectedAdapter
  InnerNormTopologyAdapters EuclideanSphereMeasurable EuclideanSphereConnected
  EuclideanBallGaussGeometry
  GaussGreenCoordinateBoundary GaussGreenOrientationSealed
  EuclideanLebesgueDimensions ExteriorGrading AlternatingZero AlternatingPairing
  CurrentSpaces CurrentDualityCoefficients
  MeasureUP MeasureIntegralUP MeasureSubsetIntegral SummableRealFunctionUP SummableRealArithmetic
  HausdorffMeasure BorelRegularMeasureUP TopologicalBorel
  OpenSubspaceMeasure OpenSubspaceExtension OpenSubspaceTotalZeroExtension RealSubsetIntegralGraph.
From Federer Require Import GradedComponents ExteriorHomogeneousProducts ExteriorPowers
  FiniteExteriorPowers CurrentCoefficientNorms BorelRegularMeasureUP HausdorffClosedCoverAgreement
  BallRadialBoundaryOrientation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ScalarBallBoundaryFlux.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Variable k : nat.
Local Notation j := k.+1.
Local Notation hj := (ltn0Sn k).
Local Notation n := j.+1.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm ip).
Local Notation hNX := (inner_norm_real_norm ip).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space ip).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun x (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation TE := (@current_test_space R h2 n Full hFull 0).
Local Notation theta := (@current_test_value R h2 n Full hFull 0).
Local Notation mu := (@euclidean_lebesgue_measure R n).
Local Notation H := (@hausdorff_measure R XT j).
Local Notation e := (@coordinate_basis R n).

(** Source for [scalar_ball_boundary_flux]: the one-ball formula
    whose difference is Federer's first equality on p. 544,
    5.2.8(1), using his Gauss–Green action in 4.1.31, p. 391.
    The two parity factors from 4.1.33 and the Hodge pairing cancel. *)
Theorem scalar_ball_boundary_flux r (i : 'I_n) (phi : TE) (D : X -> Hom X R^o) :
  0 < r ->
  is_norm_class_one_field NX NS Full (fun x => zero_form_value (theta phi x)) D ->
  exists a : R,
    is_measure_subset_integral mu [set x | NX x < r]
      (real_total_integrand (fun x => D x (e i))) a%:E /\
    is_measure_subset_integral H [set x | NX x = r]
      (real_total_integrand (fun x : X => r^-1 * x i * zero_form_value (theta phi x))) a%:E.
Proof.
move=>hr hD.
pose A : set X := [set x | NX x < r].
pose S : set X := [set x | NX x = r].
pose B : set X := @closure XT A `\` A.
have [hOpen [hBound [hNonempty [hSphere [_ hManifold]]]]] :=
  @euclidean_origin_ball_gauss_geometry R j r hr.
have hConnected : @connected XT B.
  rewrite /B hSphere; apply: (inner_norm_connectedP ip S).1.
  have hS : S = [set x : IT | mdist (0 : IT) x = r].
    apply/seteqP; split=>x; by rewrite /S /= inner_metric_distanceE sub0r inner_normN.
  rewrite hS; exact: (@euclidean_sphere_connected R k (0 : IT) r hr).
have [a [hVol hSurf]] := @gauss_green_coordinate_boundary_action R h2 j A
  hOpen hBound hNonempty hConnected hManifold i phi D hD.
pose f (x : X) := r^-1 * x i * zero_form_value (theta phi x).
pose p := (-1:R)^+j.
pose F (x : set_type (B : set XT)) := f (set_val x).
have hFluxPoint (b : set_type (B : set XT)) :
    pairing
      (@GaussGreenOrientation.value R h2 j A hOpen hBound hNonempty hConnected hManifold b)
      (form_reindex (subn1 n) (@current_duality_lower_coefficient R h2 n 1 (ltn0Sn j)
        ((zero_form_value (theta phi (set_val b)) : R) *: exterior_first_inclusion X (e i))))
    = p * F b.
  rewrite (@ball_radial_boundary_coordinate_pairing R h2 j r hOpen hBound
    hNonempty hConnected hManifold i _ b hj hr hSphere).
  by rewrite /p /F /f /= [X in _ * X = _]mulrC.
have hMeas : measure_measurable H B.
  apply: (@borel_regular_borel_measurable R XT H
    (@hausdorff_measure_is_measure R XT j) (@hausdorff_measure_borel_regular R XT j)).
  apply: closed_borel_set; rewrite /B hSphere.
  exact: (inner_norm_closedP ip S).1 (@euclidean_norm_sphere_closed R n r).
have hH := @hausdorff_measure_is_measure R XT j.
have hRelative :
    is_measure_integral (@open_subspace_measure R XT B H)
      (real_total_integrand (fun b => p * F b)) (p * a)%:E.
  have hFun := funext hFluxPoint.
  by rewrite hFun in hSurf.
have hScale := @real_total_integral_scale R (set_type (B : set XT))
  (@open_subspace_measure R XT B H) (@open_subspace_measure_is_measure R XT B H hH)
  (fun b => p * F b) (p * a) p hRelative.
have hp2 : p * p = 1 by rewrite /p -exprMn mulrNN mul1r expr1n.
have hProd (x : R) : p * (p * x) = x by rewrite mulrA hp2 mul1r.
have hFun : (fun b => p * (p * F b)) = F by apply:funext=>b; exact: hProd.
rewrite hFun hProd in hScale.
have hZero := @open_subspace_total_zero_extension_integral R XT B H hH hMeas F a%:E hScale.
have hOn x : B x -> @open_extension R XT B F x = f x.
  move=>hx; pose b : set_type (B : set XT) := exist _ x (mem_set hx).
  exact: (@open_extensionE R XT B F b).
have hOff x : ~ B x -> @open_extension R XT B F x = 0.
  exact: open_extension_out.
have hSub := (@real_subset_integral_total R X H B f (@open_extension R XT B F) a%:E hOn hOff).2 hZero.
exists a; split; first exact hVol.
by rewrite /B hSphere in hSub.
Qed.
End ScalarBallBoundaryFlux.
