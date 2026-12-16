(** MK2, Lemma 6.11, p. 18. The weak derivative of the actual flux is the finite sum of the coefficient
    times the second derivative and its partial times the gradient. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanRankOneInner
  FiniteCoordinates InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric LocalUniquenessExample
  NormDifferentialUP NormRegularity NormClassOneUP
  MeasureUP MeasureRestriction EuclideanLebesgueDimensions MeasurableFunctionUP TotalScalarLpUP
  SymmetricForms EllipticSystemForms EllipticSymbolOperator.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From MK2 Require Import EllipticCoordinates.
From MK2 Require Import WeakCoefficientProduct WeakFiniteSum.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeakEllipticFlux.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation ex := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation r1 i j := (@euclidean_rank_one_hom R m k (ex i) (ey j)).
Variable U : set X.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb (U : set T)).
Local Notation mu := (measure_restrict Leb (U : set T)).
Variables (p mass : R).
Hypotheses (hp : 1 < p) (hMass0 : 0 <= mass) (hMass : mu setT=mass%:E).
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation M f := (is_measure_measurable_function mu (total_scalar_function f)).
Local Notation Weak i := (has_weak_derivative hU (gt_one_coordinate_multiindex i)).
Variable A : X -> S_m H R^o 2.
Variable G : X -> H.
Variable W : 'I_m -> 'I_m -> 'I_k -> X -> R.
Variable DA : 'I_m -> 'I_k -> 'I_m -> 'I_k -> X -> Hom X R^o.
Local Notation coeff i j a b := (fun x => elliptic_coefficient (A x) i j a b).
Local Notation entry a b := (fun x => G x (ex a) b).
Local Notation flux i j := (fun x => elliptic_form_value (A x) (r1 i j) (G x)).
Local Definition flux_derivative_term (i : 'I_m) (j : 'I_k)
    (a : 'I_m) (b : 'I_k) (x : X) :=
  coeff i j a b x * W i a b x + DA i j a b x (ex i) * entry a b x.

Definition mk2_6_11_weak_flux_partial (i : 'I_m) (j : 'I_k) (x : X) : R :=
  \sum_(a < m) \sum_(b < k) flux_derivative_term i j a b x.

Theorem mk2_6_11_weak_flux_partial_of_products :
  (forall i j a b,
    L (fun x => coeff i j a b x * entry a b x) /\
    L (flux_derivative_term i j a b) /\
    Weak i (fun x => coeff i j a b x * entry a b x) (flux_derivative_term i j a b)) ->
  forall i j, L (flux i j) /\ L (mk2_6_11_weak_flux_partial i j) /\
    Weak i (flux i j) (mk2_6_11_weak_flux_partial i j).
Proof.
move=> hTerm i j.
pose I := [the finType of ('I_m * 'I_k)%type].
pose f (ab : I) x := coeff i j ab.1 ab.2 x * entry ab.1 ab.2 x.
pose d (ab : I) x := flux_derivative_term i j ab.1 ab.2 x.
have hProd ab : L (f ab) /\ L (d ab) /\ Weak i (f ab) (d ab) := hTerm i j ab.1 ab.2.
have hSum := @mk2_6_11_finite_weak_sum R m U hU p mass hp hMass0 hMass i I f d hProd.
have eFlux : (fun x => \sum_(ab : I) f ab x) = flux i j.
  apply: funext=> x.
  by rewrite mk2_6_4_linear_flux_component /f pair_bigA.
have ePart : (fun x => \sum_(ab : I) d ab x) = mk2_6_11_weak_flux_partial i j.
  by apply: funext=> x; rewrite /mk2_6_11_weak_flux_partial /d pair_bigA.
by rewrite eFlux ePart in hSum.
Qed.

Theorem mk2_6_11_smooth_weak_flux_partial (B C : R) :
  0 <= B -> 0 <= C ->
  (forall i j a b, norm_class_all_orders GX GS U (coeff i j a b) /\
    is_norm_class_one_field NX NS U (coeff i j a b) (DA i j a b) /\
    (forall x, `|coeff i j a b x| <= B) /\
    (forall x, `|DA i j a b x (ex i)| <= C) /\
    M (coeff i j a b) /\ M (fun x => DA i j a b x (ex i))) ->
  (forall a b, L (entry a b)) ->
  (forall i a b, L (W i a b) /\ Weak i (entry a b) (W i a b)) ->
  forall i j, L (flux i j) /\ L (mk2_6_11_weak_flux_partial i j) /\
    Weak i (flux i j) (mk2_6_11_weak_flux_partial i j).
Proof.
move=> hB hC hA hG hW.
apply: mk2_6_11_weak_flux_partial_of_products=> i j a b.
have [hClass [hDiff [hAB [hDB [hAM hDM]]]]] := hA i j a b.
have [hWab hDer] := hW i a b.
exact: (@mk2_6_11_weak_smooth_coefficient_product R m U hU hUM p mass hp hMass0 hMass
  (coeff i j a b) (entry a b) (W i a b) (DA i j a b) i B C
  hClass hDiff hB hC hAB hDB hAM hDM (hG a b) hWab hDer).
Qed.
End WeakEllipticFlux.
