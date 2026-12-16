(** Kolasiński, Lemma 9.19, equations (THXg-v) and (decay:remainders).
    The difference of the frozen and averaged sheet Hessians
    gives the actual signed remainder integral. Its absolute
    value is bounded by half the Hessian Lipschitz bound times
    the squared gradient error on that sheet. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  Hom InnerMetric InnerNorm HilbertFormCompactness RealNormUP MetricProductBackground
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms EllipticEnergyComparison
  EuclideanLebesgueDimensions MeasureUP MeasurableFunctionUP MeasureIntegralUP MeasureSubsetIntegral
  RealSubsetIntegralGraph SummableRealFunctionUP SummableRealArithmetic VectorDaniellPairingMeasurability
  NonnegativeSum NonnegativeSumScale NumericalSum NumericalSumAbsolute.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySheetQuadraticIntegral.
Variables (R : realType) (m k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation H := (Hom (R_n R m) (R_n R k)).
Local Notation IP := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm IP).
Local Notation hNH := (inner_norm_real_norm IP).
Local Notation W := (inner_metric_space IP).
Local Notation P := (metric_product W W).
Local Notation A := (S_m H R^o 2).
Local Notation op := (@symmetric_operator_norm R H R^o NH hNH.1 (fun t : R^o => `|t|) 2).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation measure_Leb := (@euclidean_lebesgue_is_measure R m).
Variables (E : set X) (Df Du Z : X -> H) (dG : H -> Hom H R^o) (Hess : H -> A) (B : P -> A) (L e : R).
Local Notation w x := (Df x-Du x).
Local Notation A_x x := ((B (Du x,w x)-Hess (Du x))%R).
Local Notation rem x := (elliptic_form_value (Hess (Du x)) (Z x) (w x) - (dG (Df x) (Z x)-dG (Du x) (Z x))).
Local Notation raw0 := (fun x : X => if pselect (E x) then rem x else 0).
Local Notation energy0 := (fun x : X => if pselect (E x) then (NH (w x))^+2 else 0).

Theorem mk2_9_19_sheet_quadratic_integral :
  0 <= L -> (forall x, E x -> NH (Z x) <= 1) ->
  (forall x, E x -> (op (A_x x) <= (L/2*NH (w x))%:E)%E) ->
  (forall x, E x -> dG (Df x) (Z x)-dG (Du x) (Z x) = elliptic_form_value (B (Du x,w x)) (Z x) (w x)) ->
  is_measure_measurable_function Leb (real_total_integrand raw0) ->
  is_elliptic_gradient_square E (fun x => w x) e ->
  exists a : R, is_measure_subset_integral Leb E (real_total_integrand (fun x => rem x)) a%:E /\
    `|a| <= (L/2)*e.
Proof.
move=> L0 unit remainder segment measurable square.
have energy_on x : E x -> energy0 x=(NH (w x))^+2.
  by move=> hx; case: (pselect (E x)).
have energy_off x : ~ E x -> energy0 x=0.
  by move=> hx; case: (pselect (E x)).
have energy := (@real_subset_integral_total R X Leb E (fun x => (NH (w x))^+2) energy0 e%:E energy_on energy_off).1 square.
have upper := @real_total_integral_scale R X Leb measure_Leb _ _ (L/2) energy.
have point x : `|raw0 x| <= L/2*energy0 x.
  case: (pselect (E x))=> h; last by rewrite normr0 mulr0.
  rewrite (segment x h) -opprB -elliptic_form_value_sub normrN.
  have size := @elliptic_form_value_bound R H NH hNH (A_x x) _ (remainder x h) (Z x) (w x).
  have w0 := inner_norm_nonnegative IP (w x).
  have const0 := mulr_ge0 (divr_ge0 L0 (ler0n R 2)) w0.
  have unit_gain := @ler_wpM2l R (L/2*NH (w x)) const0 _ _ (unit x h).
  rewrite mulr1 in unit_gain.
  have bound := le_trans size (@ler_wpM2r R (NH (w x)) w0 _ _ unit_gain).
  by rewrite expr2 mulrA.
have [a [integral bound]] := @real_total_dominated_integral R X Leb measure_Leb _ _ _ measurable upper point.
exists a; split; last exact bound.
have raw_on x : E x -> raw0 x=rem x.
  by move=> hx; case: (pselect (E x)).
have raw_off x : ~ E x -> raw0 x=0.
  by move=> hx; case: (pselect (E x)).
exact: (@real_subset_integral_total R X Leb E (fun x => rem x) raw0 a%:E raw_on raw_off).2 integral.
Qed.

End DecaySheetQuadraticIntegral.

Section DecaySheetQuadraticSum.
Variables (R : realType) (m k : nat) (J : choiceType).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation H := (Hom (R_n R m) (R_n R k)).
Local Notation IP := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm IP).
Local Notation hNH := (inner_norm_real_norm IP).
Local Notation W := (inner_metric_space IP).
Local Notation P := (metric_product W W).
Local Notation A := (S_m H R^o 2).
Local Notation op := (@symmetric_operator_norm R H R^o NH hNH.1 (fun t : R^o => `|t|) 2).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Variables (E : J -> set X) (Df : J -> X -> H) (Du Z : X -> H).
Variables (dG : H -> Hom H R^o) (Hess : H -> A) (B : P -> A) (L total : R) (e : J -> R).
Local Notation w j x := (Df j x-Du x).
Local Notation A_x j x := ((B (Du x,w j x)-Hess (Du x))%R).
Local Notation rem j x := (elliptic_form_value (Hess (Du x)) (Z x) (w j x) - (dG (Df j x) (Z x)-dG (Du x) (Z x))).
Local Notation raw0 j := (fun x : X => if pselect (E j x) then rem j x else 0).

Theorem mk2_9_19_sheet_quadratic_sum :
  0 <= L -> (forall j, 0 <= e j) -> nonnegative_sum setT (fun j => (e j)%:E)=total%:E ->
  (forall j x, E j x -> NH (Z x) <= 1) ->
  (forall j x, E j x -> (op (A_x j x) <= (L/2*NH (w j x))%:E)%E) ->
  (forall j x, E j x -> dG (Df j x) (Z x)-dG (Du x) (Z x) = elliptic_form_value (B (Du x,w j x)) (Z x) (w j x)) ->
  (forall j, is_measure_measurable_function Leb (real_total_integrand (raw0 j))) ->
  (forall j, is_elliptic_gradient_square (E j) (fun x => w j x) (e j)) ->
  exists (a : J -> R) (r : R),
    (forall j, is_measure_subset_integral Leb (E j) (real_total_integrand (fun x => rem j x)) (a j)%:E /\
      `|a j| <= (L/2)*e j) /\ numerical_sum setT (fun j => (a j)%:E)=Some r%:E.
Proof.
move=> L0 e0 energy unit remainder segment measured square.
have each j := @mk2_9_19_sheet_quadratic_integral R m k (E j) (Df j) Du Z dG Hess B L (e j)
  L0 (unit j) (remainder j) (segment j) (measured j) (square j).
have [a integral] := choice each.
have finite : (nonnegative_sum setT (fun j => `|(a j)%:E|) < +oo)%E.
  have scale0 := divr_ge0 L0 (ler0n R 2).
  have estimate : (nonnegative_sum setT (fun j => `|(a j)%:E|) <=
      nonnegative_sum setT (fun j => (L/2)%:E*(e j)%:E)%E)%E.
    apply: nonnegative_sum_mono=> j _.
    change (is_true ((`|a j|%:E <= (L/2)%:E*(e j)%:E)%E)).
    by rewrite -EFinM lee_fin; exact: (integral j).2.
  apply: le_lt_trans estimate _.
  have pos j : (0 <= (e j)%:E)%E by rewrite lee_fin.
  by rewrite (@nonnegative_sum_scale R J setT (fun j => (e j)%:E) (L/2) scale0 (fun j _ => pos j)) energy -EFinM ltry.
have [r sum] := (@numerical_sum_finite_iff_absolute R J setT (fun j => (a j)%:E)).2 finite.
by exists a,r.
Qed.

End DecaySheetQuadraticSum.
