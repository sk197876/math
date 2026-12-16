(** MK2, Lemma 6.11, p. 18. Construct the actual Lp
    density S_t(z) for smooth coefficients from the weak
    gradient, the second partials and the product rule. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanRankOneInner
  FiniteCoordinates InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric LocalUniquenessExample
  NormDifferentialUP NormRegularity NormClassOneUP Distributions
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureSubsetIntegral SummableRealFunctionUP
  MeasurableFunctionUP TotalScalarLpUP TotalScalarLpClosure SymmetricForms EllipticSystemForms EllipticSymbolOperator.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevGradientLength.
From MK2 Require Import EllipticOperators.
From MK2 Require Import WeakFluxDivergence WeakEllipticDensity.
From MK2 Require Import WeakEllipticFlux.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmoothDirichletDensity.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation ex := (@coordinate_basis R m).
Local Notation dot := (@euclidean_inner_product R k).
Variable U : set X.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb (U : set T)).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hMu := (measure_restrict_is_measure hm (U : set T)).
Local Notation VT := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation DD := (@distribution_space R X Y NX NY GX GY U hU).
Local Notation tv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation dv := (@distribution_value R X Y NX NY GX GY U hU).
Local Notation Sub f a := (is_measure_subset_integral Leb (U : set T) (real_total_integrand f) a%:E).
Variables (p mass : R).
Hypotheses (hp : 1 < p) (hMass0 : 0 <= mass) (hMass : mu setT=mass%:E).
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation M f := (is_measure_measurable_function mu (total_scalar_function f)).
Local Notation Weak i := (has_weak_derivative hU (gt_one_coordinate_multiindex i)).
Variables (A : X -> S_m H R^o 2) (Dz : X -> H) (W : 'I_m -> 'I_m -> 'I_k -> X -> R).
Variable DA : 'I_m -> 'I_k -> 'I_m -> 'I_k -> X -> Hom X R^o.
Local Notation coeff i j a b := (fun x => elliptic_coefficient (A x) i j a b).
Local Notation entry a b := (fun x => Dz x (ex a) b).
Local Notation Q := (@mk2_6_11_weak_flux_partial R m k A Dz W DA).
Local Notation density := (@mk2_6_11_weak_flux_density R m k Q).

Theorem mk2_6_11_flux_density_coordinate_lp (P : 'I_m -> 'I_k -> X -> R) :
  (forall i j, L (P i j)) ->
  forall j, L (fun x => @mk2_6_11_weak_flux_density R m k P x j).
Proof.
move=> hP j.
have e : (fun x => @mk2_6_11_weak_flux_density R m k P x j) = fun x => \sum_(i < m) P i j x.
  by apply: funext=> x; rewrite /mk2_6_11_weak_flux_density ffunE.
rewrite e.
have hSeq (r : seq 'I_m) : L (fun x => \sum_(i <- r) P i j x).
  elim: r=> [|i r ih].
  - have e0 : (fun x => \sum_(a <- [::]) P a j x) = fun _ => 0.
      by apply: funext=> x; rewrite big_nil.
    rewrite e0; apply: (@total_scalar_lp_zero R T mu hMu); by rewrite lee_fin ltW.
  have eS : (fun x => \sum_(a <- i::r) P a j x) = fun x => P i j x+\sum_(a <- r) P a j x.
    by apply: funext=> x; rewrite big_cons.
  rewrite eS; exact: (@total_scalar_lp_add R T mu hMu p%:E _ _ (hP i j) ih).
exact: (hSeq (index_enum 'I_m)).
Qed.

Theorem mk2_6_11_dirichlet_density_of_weak_flux (S : DD) :
  @mk2_6_2_T_action R m k U hU U A Dz S ->
  (forall i j, L (Q i j) /\ Weak i
    (fun x => elliptic_form_value (A x)
      (@euclidean_rank_one_hom R m k (ex i) (@coordinate_basis R k j)) (Dz x)) (Q i j)) ->
  L (fun x => NY (density x)) /\
  forall theta : VT, Sub (fun x => dot (tv theta x) (density x)) (dv S theta).
Proof.
move=> hAction hQ.
split.
- apply: (@gt_sobolev_gradient_length_lp R T k mu hMu p (ltW hp))=> j.
  exact: (mk2_6_11_flux_density_coordinate_lp (fun i j => (hQ i j).1) j).
apply: (@mk2_6_11_T_density_of_weak_flux R m k U hU hUM A Dz Q S hAction)=> i j.
exact: (hQ i j).2.
Qed.

Theorem mk2_6_11_smooth_dirichlet_density (S : DD) (B C : R) :
  @mk2_6_2_T_action R m k U hU U A Dz S -> 0 <= B -> 0 <= C ->
  (forall i j a b, norm_class_all_orders GX GS U (coeff i j a b) /\
    is_norm_class_one_field NX NS U (coeff i j a b) (DA i j a b) /\
    (forall x, `|coeff i j a b x| <= B) /\ (forall x, `|DA i j a b x (ex i)| <= C) /\
    M (coeff i j a b) /\ M (fun x => DA i j a b x (ex i))) ->
  (forall a b, L (entry a b)) ->
  (forall i a b, L (W i a b) /\ Weak i (entry a b) (W i a b)) ->
  L (fun x => NY (density x)) /\
  forall theta : VT, Sub (fun x => dot (tv theta x) (density x)) (dv S theta).
Proof.
move=> hAction hB hC hA hG hW.
have hQ := @mk2_6_11_smooth_weak_flux_partial R m k U hU hUM p mass hp hMass0 hMass
  A Dz W DA B C hB hC hA hG hW.
apply: (mk2_6_11_dirichlet_density_of_weak_flux hAction)=> i j.
exact: (hQ i j).2.
Qed.
End SmoothDirichletDensity.
