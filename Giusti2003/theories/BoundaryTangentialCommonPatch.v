(** Giusti (2003), Theorem 10.5, p. 354. Restrict a finite order of
    the tangential derivatives to a common smaller patch before
    recovering the normal derivatives. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts FiniteCoordinates InnerNorm InnerMetric RealNormUP NormMetric
  HilbertFormCompactness NormDifferentialUP NormRegularity NormRegularityOperations
  EuclideanLebesgueDimensions CurrentMapDifferential SymmetricForms EllipticSystemForms EllipticTestExtension
  MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP PartialFunctionBasic
  SummableRealFunctionUP RadialHolderExtensionPolar TotalScalarLpUP.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundarySquareRestriction BoundaryQuotientComponentBound BoundaryWeakDerivativeRestriction.
From Giusti2003 Require Import BoundaryHomogeneousTestRestriction BoundaryHomogeneousNormalLayers.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryTangentialCommonPatch.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation dotH := (@euclidean_hom_inner_product R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation e := (@coordinate_basis R m).
Variables (U half : set T) (P : nat -> set T) (A : S_m H R^o 2) (d : nat).
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb U) (hUH : U `<=` half)
  (hP : forall j x, P j x -> norm_domain_interior NX (P j) x)
  (hUP : forall j, (j <= d)%N -> U `<=` P j).
Local Notation nu := (measure_restrict Leb U).
Local Notation mu := (measure_restrict Leb half).
Local Notation hNu := (measure_restrict_is_measure hLeb U).
Local Notation Weak j i := (has_weak_derivative (@hP j) (gt_one_coordinate_multiindex i)).
Local Notation coord F i j := (fun x => F x (e i) j).
Local Notation entry u j := (fun x : X => (u x : Y) j).
Local Notation D f := (@current_map_differential R m k setT f).
Local Notation I rho f a := (is_measure_integral rho (real_total_integrand f) a%:E).
Local Notation M f := (is_measure_measurable_function mu (partial_function_total (f : T -> HT))).
Local Notation equation j F := (forall theta, is_elliptic_system_test (P j) theta ->
  I mu (fun x => elliptic_form_value A (F x) (D theta x)) 0).

Theorem giusti_10_5_tangential_derivatives_on_common_patch
    (v : seq 'I_n -> X -> Y) (F : seq 'I_n -> X -> H) :
  (forall w, (size w <= d)%N -> exists b, M (F w) /\ I mu (fun x => (NH (F w x))^+2) b) ->
  (forall w, (size w <= d)%N -> equation (size w) (F w)) ->
  (forall w i j, (size w <= d)%N -> Weak (size w) i (entry (v w) j) (coord (F w) i j)) ->
  (forall w s i j, (size w < d)%N -> Weak (size w).+1 (lift ord0 s) (coord (F w) i j) (coord (F (s::w)) i j)) ->
  @giusti_10_5_homogeneous_normal_layer R n k U hU A d v F.
Proof.
move=> hMoment hEquation hGrad hTangent.
have hLocal w (hw : (size w <= d)%N) : forall i j, total_scalar_lp nu (2:R)%:E (coord (F w) i j).
  have [b [hF hB]] := hMoment w hw.
  have [hW [a [ha _]]] := @giusti_10_3_square_moment_restrict R T H dotH hH Leb hLeb half U hUH hUM (F w) b hF hB.
  have hA0 : 0 <= a.
    by move: (@total_integral_nonnegative R T nu _ _ hNu (fun x => sqr_ge0 (NH (F w x))) ha); rewrite lee_fin.
  move=> i j.
  exact: (@giusti_10_3_square_moment_entry_bound R T m k nu hNu (F w) hW a (Num.sqrt a) i j
     (sqrtr_ge0 _) ha ltac:(by rewrite sqr_sqrtr)).1.
split.
- move=> w hw; split; last first.
    move=> i j; split; first exact: hLocal w hw i j.
    exact: (@giusti_10_3_weak_derivative_restrict R m U (P (size w)) hU (@hP (size w))
      (@hUP (size w) hw) 1%N (gt_one_coordinate_multiindex i) _ _ (hGrad w i j hw)).
  move=> theta hTheta.
  have hThetaP : is_elliptic_system_test (P (size w)) theta.
    split.
    - have hFull := (@elliptic_test_whole_extension R m k U theta hTheta).1.
      move=> j.
      exact: (@norm_class_open_restriction R X Y NX NY GX GY setT (P (size w)) theta j
        (fun _ _ => Logic.I) (@hP (size w)) (hFull j)).
    have [K [hK [hKU hOff]]] := hTheta.2.
    by exists K; split=> //; split; first exact: subset_trans hKU (@hUP (size w) hw).
  exact: (@giusti_10_5_homogeneous_test_restriction R m k half U hUH hUM A (F w) theta hTheta).1
    (@hEquation w hw theta hThetaP).
move=> w s hw i j.
exact: (@giusti_10_3_weak_derivative_restrict R m U (P (size w).+1) hU (@hP (size w).+1)
  (@hUP (size w).+1 hw) 1%N (gt_one_coordinate_multiindex (lift ord0 s)) _ _ (hTangent w s i j hw)).
Qed.
End BoundaryTangentialCommonPatch.
