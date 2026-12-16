(** Kolasiński, Lemma 9.19, equation (THXg-v).
    On each good fibre the frozen Hessian applied to the
    barycentre differential equals the average of its actions
    on the active sheets. The signed sheet integrals give the
    resulting equation on the good base. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric Hom
  HilbertFormCompactness SymmetricForms EllipticSystemForms EuclideanLebesgueDimensions
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic RestrictedAlmostEverywhere
  MeasureIntegralUP MeasureSubsetIntegral SummableRealFunctionUP NumericalSum NonnegativeSum.
From MK2 Require Import DecayGoodFibrePointwise DecayGoodFibreBalance.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayGoodFibreEquation.
Variables (R : realType) (m k Q : nat) (J : countType).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation H := (Hom (R_n R m) (R_n R k)).
Local Notation B := (S_m H R^o 2).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Variables (G : set X) (A : J -> set X) (Dg Du Z : X -> H) (Df : J -> X -> H).
Variables (dG : H -> Hom H R^o) (Hess : H -> B).
Local Notation q := (Q%:R : R).
Local Notation mu := (measure_restrict Leb G).
Local Notation hess x F := (elliptic_form_value (Hess (Du x)) (Z x) F).
Local Notation flux x F := (dG F (Z x)).
Local Notation frozen := (fun x : X => hess x (Dg x-Du x)).
Local Notation flux_u := (fun x : X => flux x (Du x)).
Let r j x := if pselect (A j x) then hess x (Df j x-Du x)-(flux x (Df j x)-flux x (Du x)) else 0.
Let v j x := if pselect (A j x) then flux x (Df j x) else 0.
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation Ig g a := (is_measure_subset_integral Leb G (real_total_integrand g) a%:E).
Local Notation sum a := (numerical_sum setT (fun j => (a j)%:E)).

Theorem mk2_9_19_good_base_sheet_equation (a c P V M N : R) (r_value v_value pos neg : J -> R) :
  (0 < Q)%N -> measure_measurable Leb G -> Ig frozen a -> Ig flux_u (-c) ->
  measure_almost_everywhere_on Leb G [set x | exists e : 'I_Q -> J,
    injective e /\ [set j | A j x] = e @` setT /\ Dg x = q^-1 *: (\sum_i Df (e i) x)] ->
  (forall j, I (r j) (r_value j) /\ I (v j) (v_value j) /\
    I (fun x => Num.max (r j x+v j x) 0) (pos j) /\
    I (fun x => Num.max (-(r j x+v j x)) 0) (neg j)) ->
  nonnegative_sum setT (fun j => (pos j)%:E) = M%:E ->
  nonnegative_sum setT (fun j => (neg j)%:E) = N%:E ->
  sum r_value = Some P%:E -> sum v_value = Some V%:E ->
  q*a = P+V+q*c.
Proof.
move=> Q0 measured_G I_frozen I_flux average sheet_values pos_sum neg_sum remainder_sum flux_sum.
have measure_Leb := euclidean_lebesgue_is_measure R m.
apply: (@mk2_9_19_integrated_good_fibre_balance R X J Leb G frozen flux_u r v r_value v_value pos neg
  a c q P V M N measure_Leb measured_G I_frozen I_flux sheet_values pos_sum neg_sum remainder_sum flux_sum).
apply/(@restricted_almost_everywhere_iff R X Leb G _).
apply: (measure_almost_everywhere_mono measure_Leb _ ((measure_almost_everywhere_on_implication _ _ _).1 average)).
move=> x fibres Gx.
have [e [inj [active mean]]] := fibres Gx.
have linear_H : linear (fun F : H => (hess x F : R^o)) := (elliptic_form_symmetric_bilinear (Hess (Du x))).1.2 (Z x).
pose F : Hom H R^o := @HomMap R H R^o (fun w : H => hess x w) (ltac:(by apply/asboolP; exact: linear_H)).
have point := @mk2_9_19_good_fibre_pointwise_sum R H J Q [set j | A j x] e (Dg x) (Du x) (fun j => Df j x)
  F (fun w => flux x w) Q0 inj active mean.
have equal : (fun j => (r j x+v j x)%:E) =
    (fun j => ((if pselect (A j x) then
      hess x (Df j x-Du x)-(flux x (Df j x)-flux x (Du x))+flux x (Df j x) else 0)%R)%:E).
  by apply: funext=> j; rewrite /r /v; case: (pselect (A j x))=> Ax; rewrite ?add0r.
by rewrite /mkset equal; exact point.
Qed.

End DecayGoodFibreEquation.
