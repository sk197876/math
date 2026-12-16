(** Kolasiński, Lemma 9.19, equation (THXg-v).
    The uniform slope and test bounds make the integrated
    variations of the good-base equation summable. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerMetric InnerNorm InnerNormInequalities Hom HilbertFormCompactness SymmetricForms SymmetricOperatorNorm
  EllipticSystemForms EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureAlmostUP
  MeasureAlmostBasic RestrictedAlmostEverywhere MeasureIntegralUP MeasureSubsetIntegral
  RestrictedSubsetIntersectionIntegral RealSubsetIntegralGraph
  SummableRealFunctionUP SummableRealArithmetic NumericalSum NonnegativeSumProduct CountingMeasure CountingFinitePredicate.
From MK2 Require Import DecayGoodFibreEquation DecayGoodFibreVariations.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayGoodFibreBoundedEquation.
Variables (R : realType) (m k Q : nat) (J : countType).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation H := (Hom (R_n R m) (R_n R k)).
Local Notation IP := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm IP).
Local Notation hNH := (inner_norm_real_norm IP).
Local Notation B := (S_m H R^o 2).
Local Notation op := (@symmetric_operator_norm R H R^o NH hNH.1 (fun t : R^o => `|t|) 2).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Variables (G : set X) (A : J -> set X) (Dg Du Z : X -> H) (Df : J -> X -> H).
Variables (dG : H -> Hom H R^o) (Hess : H -> B).
Local Notation q := (Q%:R : R).
Local Notation mu := (measure_restrict Leb G).
Local Notation hess x F := (elliptic_form_value (Hess (Du x)) (Z x) F).
Local Notation flux x F := (dG F (Z x)).
Local Notation frozen := (fun x : X => hess x (Dg x-Du x)).
Local Notation flux_u := (fun x : X => flux x (Du x)).
Local Notation raw j x := (hess x (Df j x-Du x)-(flux x (Df j x)-flux x (Du x))).
Local Notation r j x := (if pselect (A j x) then raw j x else 0).
Local Notation v j x := (if pselect (A j x) then flux x (Df j x) else 0).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation Ig g a := (is_measure_subset_integral Leb G (real_total_integrand g) a%:E).
Local Notation IJ j g a := (is_measure_subset_integral Leb (A j) (real_total_integrand g) a%:E).
Local Notation sum a := (numerical_sum setT (fun j => (a j)%:E)).

Theorem mk2_9_19_good_base_sheet_equation_of_bounded_gradients
    (a c P V volume C : R) (r_value v_value : J -> R) :
  (0 < Q)%N -> 0 <= C -> measure_measurable Leb G -> Leb G=volume%:E ->
  (forall j, measure_measurable Leb (A j) /\ A j `<=` G) ->
  (forall x, (op (Hess (Du x)) <= 2)%E) -> (forall z t, `|dG z t| <= 2*NH z*NH t) ->
  (forall j x, A j x -> NH (Z x) <= 1 /\ NH (Du x) <= C /\ NH (Df j x) <= C) ->
  Ig frozen a -> Ig flux_u (-c) ->
  measure_almost_everywhere_on Leb G [set x | exists e : 'I_Q -> J,
    injective e /\ [set j | A j x] = e @` setT /\ Dg x = q^-1 *: (\sum_i Df (e i) x)] ->
  (forall j, IJ j (fun x => raw j x) (r_value j) /\ IJ j (fun x => flux x (Df j x)) (v_value j)) ->
  sum r_value = Some P%:E -> sum v_value = Some V%:E -> q*a = P+V+q*c.
Proof.
move=> Q0 C0 measured_G mass supports hessian flux_bound slopes frozen_value hom_value mean subset_integrals r_sum v_sum.
have measure_Leb := euclidean_lebesgue_is_measure R m.
have measure_mu := measure_restrict_is_measure measure_Leb G.
have counts : measure_almost_everywhere mu [set x | @counting_measure R J [set j | A j x] = q%:E].
  apply/(@restricted_almost_everywhere_iff R X Leb G _).
  apply: (measure_almost_everywhere_mono measure_Leb _ ((measure_almost_everywhere_on_implication _ _ _).1 mean)).
  move=> x fibres Gx; have [e [inj [active _]]] := fibres Gx.
  change (@counting_measure R J [set j | A j x] = q%:E).
  rewrite active counting_measure_sum nonnegative_sum_injective_image; last first.
  - by move=> i _; rewrite lee_fin ler01.
  - by move=> i j _ _; exact: inj.
  by rewrite -counting_measure_sum counting_finite_whole card_ord.
pose combined j x := r j x+v j x.
have cutoff_integral j (g : X -> R) b : IJ j g b -> I (fun x => if pselect (A j x) then g x else 0) b.
  move=> integral.
  have [measured inside] := supports j.
  have meet : G `&` A j=A j by apply/seteqP; split=> x; [by move=> []|move=> Ax; split=> //; exact: inside x Ax].
  have restricted := @restricted_subset_intersection_integral_iff R X Leb measure_Leb G (A j)
    measured_G measured (real_total_integrand g) b%:E.
  rewrite meet in restricted.
  pose extension x := if pselect (A j x) then g x else 0.
  have on_sheet x : A j x -> extension x=g x by move=> Ax; rewrite /extension; case: (pselect (A j x)).
  have off_sheet x : ~ A j x -> extension x=0 by move=> Ax; rewrite /extension; case: (pselect (A j x)).
  exact: (@real_subset_integral_total R X mu (A j) g extension b%:E on_sheet off_sheet).1 (restricted.2 integral).
have each j : I (fun x => r j x) (r_value j) /\ I (fun x => v j x) (v_value j).
  by split; apply: cutoff_integral; [exact: (subset_integrals j).1|exact: (subset_integrals j).2].
have on_sheet j x : A j x -> `|combined j x| <= 6*C.
  move=> Ax; have [unit [cap_Du cap_Df]] := slopes j x Ax.
  have point : combined j x=hess x (Df j x-Du x)+flux x (Du x).
    rewrite /combined; case: (pselect (A j x))=> [inside|off]; last by exfalso; exact: off Ax.
    change (hess x (Df j x-Du x)-(flux x (Df j x)-flux x (Du x))+flux x (Df j x)=
      hess x (Df j x-Du x)+flux x (Du x)).
    by ring.
  have diff_cap : NH (Df j x-Du x) <= 2*C.
    apply: le_trans (inner_norm_triangle IP (Df j x) (-Du x)) _.
    have twice : 2*C=C+C by ring.
    by rewrite inner_normN twice; exact: lerD cap_Df cap_Du.
  have h_cap := @elliptic_form_value_bound R H NH hNH (Hess (Du x)) 2 (hessian x) (Z x) (Df j x-Du x).
  have f_cap := flux_bound (Du x) (Z x).
  have h_small : 2*NH (Z x)*NH (Df j x-Du x) <= 4*C.
    apply: le_trans (ler_pM (mulr_ge0 (ler0n R 2) (inner_norm_nonnegative IP _)) (inner_norm_nonnegative IP _)
      (ler_wpM2l (ler0n R 2) unit) diff_cap) _.
    have algebra : 2*1*(2*C)=4*C by ring.
    by rewrite algebra.
  have f_small : 2*NH (Du x)*NH (Z x) <= 2*C.
    apply: le_trans (ler_pM (mulr_ge0 (ler0n R 2) (inner_norm_nonnegative IP _)) (inner_norm_nonnegative IP _)
      (ler_wpM2l (ler0n R 2) cap_Du) unit) _.
    by rewrite mulr1.
  rewrite point; apply: le_trans (ler_normD _ _) _.
  apply: le_trans (lerD (le_trans h_cap h_small) (le_trans f_cap f_small)) _.
  have algebra : 4*C+2*C=6*C by ring.
  by rewrite algebra.
have off_sheet j x : ~ A j x -> combined j x=0.
  move=> off; rewrite /combined; case: (pselect (A j x))=> inside.
  - by exfalso; exact: off inside.
  by rewrite add0r.
have I_combined j : I (combined j) (r_value j+v_value j) :=
  @real_total_integral_add R X mu measure_mu _ _ _ _ (each j).1 (each j).2.
have [pos [neg [M [N [values [pos_sum neg_sum]]]]]] :=
  @mk2_9_19_good_base_sheet_variations R X J Leb G A combined (fun j => r_value j+v_value j) Q volume (6*C)
    measure_Leb (fun j => (supports j).1) mass counts (mulr_ge0 (ler0n R 6) C0) on_sheet off_sheet I_combined.
apply: (@mk2_9_19_good_base_sheet_equation R m k Q J G A Dg Du Z Df dG Hess a c P V M N
  r_value v_value pos neg Q0 measured_G frozen_value hom_value mean _ pos_sum neg_sum r_sum v_sum).
by move=> j; have [hr hv] := each j; have [hp hn] := values j.
Qed.

End DecayGoodFibreBoundedEquation.
