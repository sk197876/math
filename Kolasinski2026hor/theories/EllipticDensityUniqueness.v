(** MK2, Remark 6.4, p. 16. The exact coordinate divergence and
    any other density of the same distribution agree almost
    everywhere on the open domain. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates CoordinateProjection Bilinear InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP NormMetric LocalUniquenessExample NormDifferentialUP
  NormBoundedLinearTopology EuclideanDistributionMeasureContext
  EuclideanLebesgueDimensions Distributions
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic RestrictedAlmostEverywhere
  MeasureIntegralUP MeasureSubsetIntegral RestrictedIntegralIdentity
  RealSubsetIntegralAgreement SummableRealFunctionUP SummableRealArithmetic.
From MK2 Require Import EllipticCoordinateTest.
From GT2001 Require Import WeakDensityLocal.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DensityUniqueness.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation dot := (@euclidean_inner_product R k).
Local Notation basis := (@coordinate_basis R k).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hMu := (measure_restrict_is_measure hm (U : set T)).
Local Notation ST := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation sv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation VT := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation vv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation Int f a := (is_measure_subset_integral Leb (U : set T) (real_total_integrand f) a%:E).

Variables F G : X -> Y.
Variable action : VT -> R.
Hypotheses (hF : forall theta, Int (fun x => dot (vv theta x) (F x)) (action theta))
  (hG : forall theta, Int (fun x => dot (vv theta x) (G x)) (action theta)).

Local Lemma mk2_6_4_coordinate_density_test (j : 'I_k) (phi : ST) :
  Int (fun x => (F x j-G x j)*sv phi x) 0.
Proof.
have [theta hTheta] := @mk2_6_4_coordinate_test R m k U hU phi j.
have hOpen : @open T U.
  rewrite openE=> x hx.
  exact: (norm_domain_interior_neighbourhood GX U x).1 (@hU x hx).
have hMeas := @euclidean_distribution_measure_open R m U hOpen.
have hEquiv f a := @restricted_integral_zero_extension_iff R T Leb hm U
  (real_total_integrand f) a%:E hMeas.
have hI := real_total_integral_subtract hMu
  ((hEquiv _ _).2 (hF theta)) ((hEquiv _ _).2 (hG theta)).
rewrite subrr in hI.
have hSub := (hEquiv _ 0).1 hI.
apply: (@real_subset_integral_agreement R T Leb U _ _ 0%:E _ hSub)=> x hx.
rewrite (@hTheta x hx) !(bilZl (@euclidean_inner_bilinear R k))
  ![dot (basis j) _]euclidean_inner_symmetric !euclidean_inner_basis.
by rewrite -mulrBr mulrC.
Qed.

Theorem mk2_6_4_distribution_density_unique :
  measure_almost_everywhere_on Leb (U : set T) [set x : T | F x = G x].
Proof.
have hEach j : measure_almost_everywhere mu [set x : T | F x j = G x j].
  have hZero := @gt_7_3_zero_test_density R m U hU (fun x => F x j-G x j)
    (mk2_6_4_coordinate_density_test j).
  change (measure_almost_everywhere_on Leb (U : set T) [set x : T | F x j = G x j]).
  apply: (@measure_null_subset R T Leb hm _ _ _)=> [x [hx hn]|]; last exact: hZero.
  by split=> // hz; apply: hn; exact: subr0_eq hz.
change (measure_almost_everywhere mu [set x : T | F x = G x]).
have hAll := @measure_almost_everywhere_countable R T 'I_k mu hMu setT
  (fun j => [set x : T | F x j = G x j]) (finite_set_countable (@finite_finset [the finType of 'I_k] setT)) (fun j _ => hEach j).
apply: (@measure_almost_everywhere_mono R T mu hMu _ _ _ hAll)=> x hx.
by apply/ffunP=> j; exact: (hx j I).
Qed.
End DensityUniqueness.
