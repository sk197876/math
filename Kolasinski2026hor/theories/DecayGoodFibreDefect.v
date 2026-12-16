(** Kolasiński, Lemma 9.19, equations (THXg-v) and (decay:remainders).
    Construct the signed sheet remainder values used in the
    good-base equation. The actual first-variation flux values
    are the other signed series in that equation. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts Hom
  InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormDifferentialUP MetricProductBackground
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms EllipticEnergyComparison EuclideanLebesgueDimensions MeasureUP
  MeasureRestriction MeasureAlmostUP MeasureSubsetIntegral MeasurableFunctionUP PartialFunctionBasic
  SummableRealFunctionUP NumericalSum NonnegativeSum.
From MK2 Require Import DecayHessianAverageError DecaySheetRemainderFromHessian
  DecaySheetQuadraticIntegral DecayGoodFibreBoundedEquation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayGoodFibreDefect.
Variables (R : realType) (m k Q : nat) (J : countType).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation H := (Hom (R_n R m) (R_n R k)).
Local Notation IP := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm IP).
Local Notation hNH := (inner_norm_real_norm IP).
Local Notation W := (inner_metric_space IP).
Local Notation P := (metric_product W W).
Local Notation B := (S_m H R^o 2).
Local Notation op := (@symmetric_operator_norm R H R^o NH hNH.1 (fun t : R^o => `|t|) 2).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Variables (G : set X) (A : J -> set X) (Dg Du Z : X -> W) (Df : J -> X -> W).
Variables (dG : H -> Hom H R^o) (Hess : H -> B) (e v : J -> R) (L total : R).
Local Notation q := (Q%:R : R).
Local Notation hess x F := (elliptic_form_value (Hess (Du x)) (Z x) F).
Local Notation flux x F := (dG F (Z x)).
Local Notation frozen := (fun x : X => hess x (Dg x-Du x)).
Local Notation flux_u := (fun x : X => flux x (Du x)).
Local Notation diff j x := (Df j x-Du x).
Local Notation remainder j x := (hess x (diff j x)-(flux x (Df j x)-flux x (Du x))).
Local Notation Ig g a := (is_measure_subset_integral Leb G (real_total_integrand g) a%:E).
Local Notation IJ j g a := (is_measure_subset_integral Leb (A j) (real_total_integrand g) a%:E).
Local Notation sum a := (numerical_sum setT (fun j => (a j)%:E)).
Local Notation M j F := (is_measure_measurable_function (measure_restrict Leb (A j)) (partial_function_total F)).

Theorem mk2_9_19_good_base_defect_from_sheet_data (a c V volume C : R) :
  (0 < Q)%N -> 0 <= C -> 0 <= L -> measure_measurable Leb G -> Leb G=volume%:E ->
  (forall j, measure_measurable Leb (A j) /\ A j `<=` G) ->
  (forall z, (op (Hess z) <= 2)%E) -> (forall z t, `|dG z t| <= 2*NH z*NH t) ->
  (forall z z', (op (Hess z-Hess z')%R <= (L*NH (z-z'))%:E)%E) ->
  (forall t, exists D : H -> Hom H R^o,
    (forall z, has_norm_differential NH (fun y : R^o => `|y|) setT (fun z' => dG z' t) z (D z)) /\
    forall z w, D z w = elliptic_form_value (Hess z) w t) ->
  (forall j x, A j x -> NH (Z x) <= 1 /\ NH (Du x) <= C /\ NH (Df j x) <= C) ->
  Ig frozen a -> Ig flux_u (-c) ->
  measure_almost_everywhere_on Leb G [set x | exists enum : 'I_Q -> J,
    injective enum /\ [set j | A j x] = enum @` setT /\ Dg x = q^-1 *: (\sum_i Df (enum i) x)] ->
  (forall j, M j (Df j) /\ M j Du /\ M j Z) ->
  (forall j, is_elliptic_gradient_square (A j) (fun x => diff j x) (e j)) ->
  (forall j, 0 <= e j) -> nonnegative_sum setT (fun j => (e j)%:E)=total%:E ->
  (forall j, IJ j (fun x => flux x (Df j x)) (v j)) -> sum v=Some V%:E ->
  exists (r : J -> R) (S : R),
    (forall j, IJ j (fun x => remainder j x) (r j) /\ `|r j| <= (L/2)*e j) /\
    sum r=Some S%:E /\ q*a = S+V+q*c.
Proof.
move=> Q0 C0 L0 measured_G mass supports hessian flux_bound lip derivative slopes frozen_value hom_value mean
  measured square e0 e_sum flux_integrals v_sum.
have [avg [borel_avg [err line]]] := @mk2_9_19_averaged_hessian_remainder R m k dG Hess 2 L
  (ler0n R 2) L0 hessian lip derivative.
have diagonal z t w : elliptic_form_value (avg (z,0)) t w=elliptic_form_value (Hess z) t w.
  have size := err z z.
  rewrite subrr inner_norm0 mulr0 in size.
  have value := @elliptic_form_value_bound R H NH hNH (avg (z,0)-Hess z)%R 0 size t w.
  by rewrite mul0r mul0r elliptic_form_value_sub normr_le0 subr_eq0 in value; move/eqP: value.
have measured_remainder j : is_measure_measurable_function Leb
    (real_total_integrand (fun x => if pselect (A j x) then remainder j x else 0)).
  have [Df_j [Du_j Z_j]] := measured j.
  exact: (@mk2_9_19_measurable_sheet_remainder R m k (A j) (Df j) Du Z dG Hess avg
    (supports j).1 Df_j Du_j Z_j diagonal borel_avg (fun x _ => line (Du x) (Df j x) (Z x))).
have [r [S [remainder_integrals r_sum]]] := @mk2_9_19_sheet_quadratic_sum R m k J A Df Du Z dG Hess avg L total e
  L0 e0 e_sum (fun j x inside => (slopes j x inside).1) (fun j x _ => err (Du x) (Df j x))
  (fun j x _ => line (Du x) (Df j x) (Z x)) measured_remainder square.
exists r,S; split=> //; split=> //.
apply: (@mk2_9_19_good_base_sheet_equation_of_bounded_gradients R m k Q J G A Dg Du Z Df dG Hess
  a c S V volume C r v Q0 C0 measured_G mass supports (fun x => hessian (Du x)) flux_bound
  slopes frozen_value hom_value mean _ r_sum v_sum).
by move=> j; split; [exact: (remainder_integrals j).1|exact: flux_integrals j].
Qed.

End DecayGoodFibreDefect.
