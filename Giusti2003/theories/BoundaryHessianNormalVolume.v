(** Giusti (2003), Theorem 10.3, equations (10.10)–(10.12).
    Recover the missing normal derivative and identify all mixed
    derivatives using the same tangential fields as in (10.11). *)
From mathcomp Require Import finmap all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates EuclideanHomInnerCharts InnerNorm InnerMetric HilbertFormCompactness
  RealNormUP NormMetric LocalUniquenessExample NormDifferentialUP Distributions
  DistributionIteratedDerivative SymmetricMonomialTuples EuclideanLebesgueDimensions
  MeasureUP MeasureRestriction MeasureSubsetIntegral MeasureAlmostUP MeasureAlmostBasic
  SummableRealFunctionUP RealSubsetIntegralAgreement TotalScalarLpUP
  SymmetricForms SymmetricOperatorNorm EllipticSymbolOperator.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryMixedFluxProduct BoundaryStrongFluxIdentity.
From Federer Require Import CurrentMapDifferential MeasureIntegralUP EllipticSystemForms.
From GT2001 Require Import SobolevMixedWeakDerivative.
From Giusti2003 Require Import BoundaryNormalEquation.
From Giusti2003 Require Import BoundaryVolumeCoordinateEquation.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHessianNormalVolume.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation hH := (@euclidean_hom_inner_productP R n.+1 k).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation hm := (@euclidean_lebesgue_is_measure R n.+1).
Local Notation e := (@coordinate_basis R n.+1).
Local Notation norm := (symmetric_operator_norm GH.1 NS).
Variable U : set X.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb (U : set T)).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hMu := (measure_restrict_is_measure hm (U : set T)).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation E := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation D := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation Q := (@distribution_test_iterated_derivative R X R^o NX NS GX GS U hU E ev hE D hD).
Local Notation deriv i theta := (tv (Q (symmetric_monomial_tuple e (gt_one_coordinate_multiindex i)) theta)).
Local Notation Weak i := (has_weak_derivative hU (gt_one_coordinate_multiindex i)).
Local Notation Sub f a := (is_measure_subset_integral Leb (U : set T) (real_total_integrand f) a%:E).
Variables (p mass : R).
Hypotheses (hp : 1 < p) (hMass0 : 0 <= mass) (hMass : mu setT=mass%:E).
Local Notation LP := (total_scalar_lp mu p%:E).
Variables (A : X -> S_m H R^o 2) (gvol : X -> Y) (u : X -> Y) (G : X -> H).
Variable V : 'I_n -> 'I_n.+1 -> 'I_k -> X -> R.
Local Notation d S f := (@current_map_differential R n.+1 k S f).
Local Notation dot := (@euclidean_inner_product R k).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation g l b := (fun x : X => G x (e l) b).
Local Notation g0 b := (fun x : X => u x b).
Local Notation rhs := (fun x => -gvol x).

Theorem giusti_10_3_complete_weak_hessian_volume (c M L : R) :
  0 < c -> 0 <= M -> 0 <= L ->
  (forall x, U x -> (norm (A x) <= M%:E)%E) ->
  (forall x, U x -> is_strong_ellipticity_bound (A x) c) ->
  (forall x y, U x -> U y ->
    (norm (A x-A y)%R <= (L*NX (x-y))%:E)%E) ->
  (forall l b, LP (g l b) /\ Weak l (g0 b) (g l b)) ->
  (forall s l b, LP (V s l b) /\ Weak (lift ord0 s) (g l b) (V s l b)) ->
  (forall j, LP (fun x => rhs x j)) ->
  (forall phi, is_elliptic_system_test U phi -> exists s : R,
    I (fun x => elliptic_form_value (A x) (G x) (d U phi x)) s /\
    I (fun x => dot (gvol x) (phi x)) s) ->
  exists W : 'I_n.+1 -> 'I_n.+1 -> 'I_k -> X -> R,
    (forall i l b, LP (W i l b) /\ Weak i (g l b) (W i l b)) /\
    (forall s l b, W (lift ord0 s) l b = V s l b) /\
    (forall s b, W ord0 (lift ord0 s) b = V s ord0 b).
Proof.
move=> hc hM hL hA hStrong hLip hG hV hF hTest.
have hEq := @giusti_10_3_coordinate_volume_equation R n.+1 k U hU hUM A G gvol hTest.
have hCoord j theta :
    exists q : R, Sub (fun x => rhs x j*tv theta x) q /\
    Sub (fun x => \sum_(i < n.+1) \sum_(l < n.+1) \sum_(b < k)
      elliptic_coefficient (A x) i j l b*g l b x*deriv i theta x) (-q).
  have [q [hq h0]] := hEq j theta.
  have eN : (fun x => rhs x j*tv theta x) = fun x => (-gvol x j)*tv theta x.
    by apply: funext=> x; rewrite ffunE.
  by exists q; rewrite eN.
have [N hN] := @giusti_10_3_recover_normal_from_weak_equation R n k U hU hUM p mass hp hMass0 hMass
  A u G V rhs c M L hc hM hL hA hStrong hLip hG hV hF hCoord.
pose W i l b := match unlift ord0 i, unlift ord0 l with
  | Some s, _ => V s l b
  | None, Some s => V s ord0 b
  | None, None => N b
  end.
exists W; split.
- move=> i l b.
  case: (unliftP ord0 i)=> [s ->|->]; first by rewrite /W liftK.
  case: (unliftP ord0 l)=> [s ->|->]; last by rewrite /W unlift_none.
  rewrite /W unlift_none liftK; split; first exact (hV s ord0 b).1.
  exact: (@gt_7_3_mixed_coordinate_weak_derivative R n.+1 U hU ord0 (lift ord0 s)
    (g0 b) (g ord0 b) (g (lift ord0 s) b) (V s ord0 b)
    (hG ord0 b).2 (hG (lift ord0 s) b).2 (hV s ord0 b).2).
split.
- by move=> s l b; rewrite /W liftK.
by move=> s b; rewrite /W unlift_none liftK.
Qed.
End BoundaryHessianNormalVolume.
