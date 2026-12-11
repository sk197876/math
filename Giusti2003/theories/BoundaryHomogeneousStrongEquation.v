(** Giusti (2003), equations (10.10), (10.18) and (10.19).
    For the differentiated homogeneous solution the coefficients are
    constant, so the coefficient-derivative terms and the load in
    the strong equation vanish. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts FiniteCoordinates InnerNorm InnerMetric RealNormUP NormMetric
  HilbertFormCompactness NormDifferentialUP EuclideanLebesgueDimensions CurrentMapDifferential
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms EllipticSymbolOperator Distributions SmoothTestEvaluation
  DistributionIteratedDerivative SymmetricMonomialTuples
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral MeasureAlmostUP MeasureAlmostBasic
  SummableRealFunctionUP RealSubsetIntegralAgreement RestrictedIntegralIdentity LatticeL1ApproximationLaws
  TotalScalarLpUP.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryStrongEquation.
From Giusti2003 Require Import BoundaryHomogeneousVectorEquation.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHomogeneousStrongEquation.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation e := (@coordinate_basis R m).
Local Notation norm := (symmetric_operator_norm GH.1 (fun z : R^o => `|z|)).
Variable U : set T.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb U).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation Weak s := (has_weak_derivative hU (gt_one_coordinate_multiindex s)).
Local Notation D f := (@current_map_differential R m k setT f).
Variables (A : S_m H R^o 2) (p mass M : R).
Hypotheses (hp : 1 < p) (hMass : 0 <= mass) (hMassE : mu setT=mass%:E)
  (hM : 0 <= M) (hA : (norm A <= M%:E)%E).
Local Notation LP := (total_scalar_lp mu p%:E).
Local Notation coord F i j := (fun x => F x (e i) j).
Local Notation coeff := (elliptic_coefficient A).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation DS := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hDS := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation DD := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hDD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation Q := (@distribution_test_iterated_derivative R X R^o NX NS GX GS U hU DS ev hDS DD hDD).
Local Notation deriv i theta := (tv (Q (symmetric_monomial_tuple e (gt_one_coordinate_multiindex i)) theta)).
Local Notation Sub g a := (is_measure_subset_integral Leb U (real_total_integrand g) a%:E).

Theorem giusti_10_18_homogeneous_strong_equation (F : X -> H) (W : 'I_m -> 'I_m -> 'I_k -> X -> R) :
  (forall l z, LP (coord F l z)) ->
  (forall i l z, LP (W i l z) /\ Weak i (coord F l z) (W i l z)) ->
  (forall theta, is_elliptic_system_test U theta ->
    is_measure_integral mu (real_total_integrand (fun x => elliptic_form_value A (F x) (D theta x))) 0%:E) ->
  measure_almost_everywhere mu [set x : T | forall j,
    \sum_(i < m) \sum_(l < m) \sum_(z < k) coeff i j l z*W i l z x = 0].
Proof.
move=> hF hW hEq.
have hLip x y (hx : U x) (hy : U y) : (norm (A-A)%R <= (0*NX (x-y))%:E)%E.
  rewrite subrr mul0r.
  apply: (@symmetric_operator_norm_bound R H R^o (inner_norm hH) GH.1 (fun z : R^o => `|z|) 2 _ 0).2=> t _.
  by rewrite sform_zeroE normr0.
have hSigned j (theta : DT) : exists r : R,
    Sub (fun x => (0:Y) j*tv theta x) r /\
    Sub (fun x => \sum_(i < m) \sum_(l < m) \sum_(z < k)
      coeff i j l z*F x (e l) z*deriv i theta x) (-r).
  exists 0; split; last rewrite oppr0.
  - apply: (@real_subset_integral_agreement R T Leb U _ _ _ _
      ((@restricted_integral_zero_extension_iff R T Leb hLeb U _ _ hUM).1 (@real_total_zero_integral R T mu hm))).
    by move=> x _; rewrite ffunE mul0r.
  apply: (@real_subset_integral_agreement R T Leb U _ _ _ _
    (@giusti_10_5_homogeneous_coordinates_from_vector R m k U hU hUM A F hEq j theta))=> x _.
  apply: eq_bigr=> i _; rewrite mulr_suml; apply: eq_bigr=> l _.
  by rewrite mulr_suml.
have [delta [hDelta [_ hS]]] := @giusti_10_10_strong_equation_of_weak_derivatives R n k U hU hUM p mass hp hMass hMassE
  (fun _ => A) (fun _ => 0) F W M 0 hM (lexx _) (fun _ _ => hA) hLip hF hW hSigned.
apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hS)=> x hx j.
have eZero : (\sum_(q : ('I_m * 'I_m * 'I_k)%type) delta j q x*F x (e q.1.2) q.2) = 0.
  apply: big1=> q _.
  by move: (hDelta j q x); rewrite normr_le0=> /eqP ->; rewrite mul0r.
have h := hx j.
change ((\sum_(q : ('I_m * 'I_m * 'I_k)%type) coeff q.1.1 j q.1.2 q.2*W q.1.1 q.1.2 q.2 x) =
  (0:Y) j - (\sum_(q : ('I_m * 'I_m * 'I_k)%type) delta j q x*F x (e q.1.2) q.2)) in h.
rewrite eZero ffunE subr0 in h.
by rewrite !pair_bigA.
Qed.
End BoundaryHomogeneousStrongEquation.
