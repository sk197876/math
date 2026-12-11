(** Giusti (2003), Theorem 10.3, p. 353, (10.10).
    Move the terms with known weak partials in the signed
    equation to the right-hand side of the normal flux equation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric LocalUniquenessExample
  NormDifferentialUP Distributions DistributionIteratedDerivative SymmetricMonomialTuples
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral
  RestrictedIntegralIdentity RealSubsetIntegralAgreement EllipticFiniteTestIntegrals
  SummableRealFunctionUP SummableRealArithmetic TotalScalarLpUP TotalScalarLpClosure TotalScalarLpLattice.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevLocalIntegrability.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Lemma giusti_10_3_finite_scalar_lp_sum (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (hMu : is_measure mu) (p : R) (hp : 1 < p)
    (I : finType) (V : I -> X -> R) :
  (forall j, total_scalar_lp mu p%:E (V j)) ->
  total_scalar_lp mu p%:E (fun x => \sum_j V j x).
Proof.
move=> hV.
have hSeq (r : seq I) : total_scalar_lp mu p%:E (fun x => \sum_(j <- r) V j x).
  elim: r=> [|j r ih].
  - have e0 : (fun x : X => \sum_(j <- [::]) V j x) = fun _ => 0.
      by apply: funext=> x; rewrite big_nil.
    rewrite e0; apply: (@total_scalar_lp_zero R X mu hMu); by rewrite lee_fin ltW.
  have eS : (fun x : X => \sum_(b <- j::r) V b x) =
      fun x => V j x + \sum_(b <- r) V b x.
    by apply: funext=> x; rewrite big_cons.
  rewrite eS; exact: (@total_scalar_lp_add R X mu hMu p%:E _ _ (hV j) ih).
exact: (hSeq (index_enum I)).
Qed.

Section BoundaryNormalFluxIdentity.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation e := (@coordinate_basis R m).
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
Variable i : 'I_m.
Variable I : finType.
Variable direction : I -> 'I_m.
Variables (F load : X -> R) (G V : I -> X -> R).
Local Notation rhs := (fun x : X => load x-\sum_j V j x).

Theorem giusti_10_3_normal_flux_weak_partial :
  LP F -> LP load ->
  (forall j, LP (V j) /\ Weak (direction j) (G j) (V j)) ->
  (forall theta : DT, exists b : R, Sub (fun x => load x*tv theta x) b /\
    Sub (fun x => F x*deriv i theta x+\sum_j G j x*deriv (direction j) theta x) (-b)) ->
  LP rhs /\ Weak i F rhs.
Proof.
move=> hF hLoad hV hEq.
have hSumLp := @giusti_10_3_finite_scalar_lp_sum R T mu hMu p hp I V (fun j => (hV j).1).
have hR := @total_scalar_lp_subtract R T mu hMu p%:E _ _ hLoad hSumLp.
split=> //; split.
- exact: (@gt_7_22_lp_locally_integrable R m U p mass _ hp hMass0 hMass hF).
- exact: (@gt_7_22_lp_locally_integrable R m U p mass _ hp hMass0 hMass hR).
move=> theta.
have hSigned j : exists a, Sub (fun x => G j x*deriv (direction j) theta x) a /\
    Sub (fun x => V j x*tv theta x) (-a).
  have [_ _ hTest] := (hV j).2.
  have [a [h1 h2]] := hTest theta.
  exists a; split=> //.
  by rewrite expr1 mulN1r in h2.
have [a hA] := choice hSigned.
have hSum1 := @elliptic_finite_test_subset_integrals_sum R T Leb hm U I _ a (fun j => (hA j).1).
have hSum2 := @elliptic_finite_test_subset_integrals_sum R T Leb hm U I _
  (fun j => -a j) (fun j => (hA j).2).
rewrite sumrN in hSum2.
have [b [hL0 hTotal]] := hEq theta.
have hI f c := @restricted_integral_zero_extension_iff R T Leb hm U (real_total_integrand f) c%:E hUM.
have hLeft := real_total_integral_subtract hMu ((hI _ _).2 hTotal) ((hI _ _).2 hSum1).
have hRight := real_total_integral_subtract hMu ((hI _ _).2 hL0) ((hI _ _).2 hSum2).
exists (-b-\sum_j a j); split.
- apply: (@real_subset_integral_agreement R T Leb U _ _ _ _ ((hI _ _).1 hLeft)).
  by move=> x hx; rewrite addrK.
have eS : (-1)^+1*(-b-\sum_j a j) = b-(-\sum_j a j) by rewrite expr1; ring.
rewrite eS.
apply: (@real_subset_integral_agreement R T Leb U _ _ _ _ ((hI _ _).1 hRight)).
move=> x hx; rewrite /rhs mulrBl mulr_suml.
reflexivity.
Qed.
End BoundaryNormalFluxIdentity.
