(** Giusti (2003), section 8.5 and Theorem 10.3. Apply the
    boundary rotation to the smooth zero-trace approximants,
    preserving the quadratic errors of their values and gradients. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanOrthogonalAdjointInverse EuclideanRectangularAdjoint OrthogonalMaps InnerProductUP
  InnerNorm InnerMetric InnerNormedTopology Bilinear
  HilbertFormCompactness RealNormUP NormMetric Hom
  NormDifferentialUP CurrentMapDifferential
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP
  MeasureIntegralAlmostEquality MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality
  AdmissibleDeformationRectifiableRestriction MeasurableAlmostModification
  PartialFunctionBasic SummableRealFunctionUP EllipticSystemForms.
From Giusti2003 Require Import BoundaryRoundPatchMeasure.
From Giusti2003 Require Import BoundaryOrthogonalBallImage BoundaryOrthogonalTest BoundaryOrthogonalMoments.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryOrthogonalApproximation.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation dot := (@euclidean_inner_product R m).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable r : R.
Local Notation B := [set x : E | `|x| < r].
Local Notation mu := (measure_restrict Leb B).
Local Notation hm := (measure_restrict_is_measure hLeb B).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation M T f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation d S f := (@current_map_differential R m k S f).
Variable Q : Hom X X.
Hypothesis hQ : is_orthogonal_map dot dot (hom_as_linear Q).
Local Notation inv := (euclidean_rectangular_adjoint Q).
Local Notation F_Q F := (fun x => hom_comp (F (inv x)) inv).
Local Notation F_0 u := (fun x => u (inv x)).
Local Notation SqY f := (fun x => (NY (f x))^+2).
Local Notation SqH f := (fun x => (NH (f x))^+2).

Theorem giusti_10_3_orthogonal_ball_approximation (u : X -> Y) (F : X -> H)
    (theta : X -> Y) a b :
  is_elliptic_system_test B theta ->
  M YT (fun x => theta x-u x) -> I (SqY (fun x => theta x-u x)) a ->
  M HT (fun x => d B theta x-F x) -> I (SqH (fun x => d B theta x-F x)) b ->
  let phi := F_0 theta in
  is_elliptic_system_test B phi /\
  M YT (fun x => phi x-F_0 u x) /\ I (SqY (fun x => phi x-F_0 u x)) a /\
  M HT (fun x => d B phi x-F_Q F x) /\ I (SqH (fun x => d B phi x-F_Q F x)) b.
Proof.
move=> hTheta hY0 hA hH0 hB phi.
have hInv := @euclidean_orthogonal_adjoint_orthogonal R m Q hQ.
have ePre := @giusti_10_3_orthogonal_ball_preimage R m inv hInv r.
have eIm := @giusti_10_3_orthogonal_ball_image R m inv hInv r.
have hBO x (hx : B x) : norm_domain_interior NX B x.
  have e : B = [set y : E | NX y < r].
    by apply/seteqP; split=> y; rewrite /= inner_norm_topologyE.
  rewrite e; apply: (@giusti_10_3_round_patch_interior R n r x).
  by move: hx; rewrite e.
have hPre x (hx : B (inv x)) : norm_domain_interior NX [set y : E | B (inv y)] x.
  rewrite ePre; apply: hBO.
  by move: hx; change ([set y : E | B (inv y)] x -> B x); rewrite ePre.
have [hPhi hdPhi] := @giusti_10_3_orthogonal_system_test R m k inv hInv B hPre theta hTheta.
rewrite ePre in hPhi hdPhi.
split; first exact: hPhi.
have hYR := @giusti_10_3_orthogonal_square_pullback R m inv hInv B Y dotY hY
  (fun x => theta x-u x) a.
rewrite eIm in hYR.
have [hYM hYI] := hYR hY0 hA.
split; first exact: hYM.
split; first exact: hYI.
have hHq := @giusti_10_3_orthogonal_gradient_square R m inv hInv B k (fun x => d B theta x-F x) b.
rewrite eIm in hHq.
have [hHM hHI] := hHq hH0 hB.
pose G x := hom_comp (d B theta (inv x)-F (inv x)) inv.
have eG x (hx : B x) : G x = d B phi x-F_Q F x.
  by rewrite /G (linB (hom_precompose_linear (W:=Y) inv)) (@hdPhi x hx).
have hOnly := @measure_restrict_almost_everywhere_set R E Leb hLeb B.
split.
- apply: (@measurable_function_almost_equal R E HT mu hm _ _ hHM).
  apply: (@measure_almost_equal_total R E HT mu _ _).2.
  apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hOnly)=> x hx.
  exact: (@eG x hx).
apply: (@measure_integral_almost_equal R E mu hm _ _ _ hHI).
apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hOnly)=> x hx.
exists ((NH (G x))^+2)%:E; rewrite !real_total_integrand_graph; split; first by [].
change (((NH (d B phi x-F_Q F x))^+2)%:E=((NH (G x))^+2)%:E).
by rewrite (@eG x hx).
Qed.
End BoundaryOrthogonalApproximation.
