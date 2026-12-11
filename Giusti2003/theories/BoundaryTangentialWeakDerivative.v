(** Giusti (2003), Theorem 10.3, p. 353.
    On the region where the cutoff is one and its derivative is
    zero, the quadratic-mean quotient bound gives the actual first
    weak derivatives of the gradient entries in a tangential direction. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormMetric EuclideanLebesgueDimensions FiniteCoordinates
  NormDifferentialUP SmoothCompactSet LpConjugatePair ConjugateExponents
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureAlmostUP MeasureAlmostBasic
  AdmissibleDeformationRectifiableRestriction MeasurableFunctionUP SummableRealFunctionUP
  PartialFunctionUP PartialFunctionBasic MeasureLpAlmostEquality
  TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarCutoff TotalScalarLpAlmostEquality.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From GT2001 Require Import SobolevQuotientIntegration SobolevDifferenceQuotientCriterion.
From Giusti2003 Require Import BoundaryPrincipalEnergy.
From Giusti2003 Require Import BoundaryQuotientComponentBound.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TangentialDerivative.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation H := (Hom X (R_n R k)).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation W := (inner_metric_space hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation ex := (@coordinate_basis R m).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Hypothesis hUM : measure_measurable Leb (U : set T).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation cut C := (measure_restrict Leb (smooth_compact_carrier C : set T)).
Local Notation hc C := (measure_restrict_is_measure hm (smooth_compact_carrier C : set T)).
Local Notation L rho := (total_scalar_lp rho (2:R)%:E).
Local Notation N rho := (finite_total_scalar_lp_norm rho (2:R)%:E).
Variables (G : X -> H) (zeta : X -> R) (Z : R -> X -> H).
Variable (d i : 'I_m) (j : 'I_k).
Local Notation entry F := (fun x : X => F x (ex i) j).
Local Notation f := (entry G).
Local Definition g0 (x : X) : H := if pselect (U x) then G x else 0.
Local Definition delta (h : R) (x : X) : H := h^-1*:(g0 (x+h*:ex d)-g0 x).
Local Notation E h := (@giusti_10_1_cutoff_gradient R T H zeta (delta h) (Z h)).
Local Notation q h := (@gt_7_24_difference_quotient R m (ex d) h (total_scalar_cutoff U f)).

Theorem giusti_10_3_tangential_component_weak_derivative (mass K : R) :
  0 <= mass -> mu setT=mass%:E -> 0 <= K -> L mu f ->
  (forall x, U x -> zeta x = 1) ->
  (forall h x, U x -> Z h x = 0) ->
  (forall C : smooth_compact_set GX U, exists d0 : R, 0 < d0 /\ forall h, 0 < h -> h < d0 ->
    is_measure_measurable_function (cut C) (partial_function_total (E h : X -> W)) /\
    exists a : R, is_measure_integral (cut C) (real_total_integrand (fun x => (NH (E h x))^+2)) a%:E /\ a <= K^+2) ->
  exists w : X -> R, L mu w /\ N mu w <= K /\ has_weak_derivative hU (gt_one_coordinate_multiindex d) f w.
Proof.
move=> hMass0 hMass hK hf hZeta hZ hBound.
have hPair : is_lp_conjugate_pair (2:R)%:E (2:R)%:E.
  left; exists 2; split; first by rewrite ltr1n.
  split=> //.
  have he : (2:R) - 1 = 1 by lra.
  by rewrite /finite_conjugate_exponent he divr1.
apply: (@gt_7_24_difference_quotient_criterion R m U hU hUM 2 2 mass K f d
  _ hPair hMass0 hMass hK hf); first by rewrite ltr1n.
move=> C.
have [r [hr hR]] := hBound C.
exists r; split=> // h hh hhr.
have [hE [a [hA hB]]] := hR h hh hhr.
have [hLp hNorm] := @giusti_10_3_square_moment_entry_bound R T m k (cut C) (hc C)
  (E h) hE a K i j hK hA hB.
have eZero x : g0 x (ex i) j = total_scalar_cutoff U f x.
  rewrite /g0; case: pselect=> hx.
  - by rewrite total_scalar_cutoff_on.
  by rewrite total_scalar_cutoff_off // hom_zeroE ffunE.
have eqField x : U x -> entry (E h) x = q h x.
  move=> hx.
  rewrite /giusti_10_1_cutoff_gradient (@hZeta x hx) (@hZ h x hx) scale1r addr0.
  rewrite /delta hom_scaleE ffunE.
  have eSub : (g0 (x+h*:ex d)-g0 x) (ex i) = g0 (x+h*:ex d) (ex i)-g0 x (ex i).
    by rewrite -[(-g0 x)]scaleN1r hom_addE hom_scaleE scaleN1r.
  rewrite eSub !ffunE !eZero.
  by [].
pose E0 := entry (E h).
have hEq : measure_almost_everywhere (cut C) [set x : T | E0 x = q h x].
  apply: (@measure_almost_everywhere_mono R T (cut C) (hc C) _ _ _
    (@measure_restrict_almost_everywhere_set R T Leb hm (smooth_compact_carrier C)))=> x hx.
  exact: eqField (smooth_compact_in_domain C x hx).
have hAlmost : measure_almost_equal (cut C) (total_scalar_function E0) (total_scalar_function (q h)).
  apply: (@measure_almost_everywhere_mono R T (cut C) (hc C) _ _ _ hEq)=> x hx.
  exists (E0 x); split=> //; by rewrite hx.
have hL0 := (@total_scalar_lp_finite_equivalence R T (cut C) (hc C) 2 E0).1 hLp.
have hL' := @measure_lp_function_almost_equal R T R^o NS GS (cut C) (hc C) 2 _ _ hL0 hAlmost.
have hL := (@total_scalar_lp_finite_equivalence R T (cut C) (hc C) 2 (q h)).2 hL'.
split=> //.
rewrite /finite_total_scalar_lp_norm -(@total_scalar_lp_norm_almost_equal R T (cut C) (hc C)
  (2:R)%:E E0 (q h) hLp hL hEq).
exact: hNorm.
Qed.
End TangentialDerivative.
