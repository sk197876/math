(** Menne (2012), 2.3, p. 12. The average of the approximate
    affine model has the average of the active sheet differentials
    as its linear part. The Lipschitz bound in 2.1 passes the
    approximate remainder estimate to the single-valued average. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  RealMetricBackground HilbertFormCompactness LipschitzUP EuclideanLebesgueDimensions
  CenteredBallRelations EuclideanApproximateContext MeasureSetDensity LocalZeroDensity
  ApproximateDifferentialUP ApproximateDifferentialUniqueness NormDifferentialUP OrdinaryDifferentialOnDensityDomain
  DensityMeasurableSets PartialFunctionUP MeasureUP MeasureAlmostUP MeasureAlmostBasic CountingMeasure.
From Menne2010 Require Import MultiplePoints MatchingMetric AffineMultiplePoints ApproximateAffineUniqueness
  ActiveSheetCount LipschitzSheetApproximation.
From Menne2012 Require Import MultiplePointAverage.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultiplePointAverageDifferential.
Variables (R : realType) (n m Q : nat).
Local Notation E d := (R_n R d).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R m)).
Local Notation L := (Hom (E n) (E m)).
Local Notation M := (menne_multiple_point_space Y Q).
Local Notation mu := (@euclidean_lebesgue_measure R n).
Local Notation V := (@centered_closed_ball_relation R [the metricType R of X]).
Local Notation q := (Q%:R : R).
Local Notation average := (@menne_multiple_point_average R m Q).

Lemma menne_2_3_average_affine_model (w : 'I_Q -> E m) (D : 'I_Q -> L) v :
  average (menne_affine_multiple_point w D v) =
    q^-1 *: (\sum_j w j) + (q^-1 *: (\sum_j D j)) v.
Proof.
rewrite /menne_affine_multiple_point menne_multiple_point_averageE hom_scaleE.
under eq_bigr do rewrite tnth_mktuple.
rewrite big_split scalerDr; congr (_ + (_ *: _)); symmetry.
elim/big_ind2: _ => [|D1 e1 D2 e2 h1 h2|j _].
- exact: hom_zeroE.
- by rewrite hom_addE h1 h2.
by [].
Qed.

Theorem menne_2_3_average_of_approximate_affine_model
    (A : set X) (f : X -> M) (g : X -> E m) (a : X)
    (w : 'I_Q -> E m) (D : 'I_Q -> L) :
  (0 < Q)%N -> (forall x, A x -> g x = average (f x)) ->
  f a = menne_qpoint_of_tuple [tuple (w i : Y) | i < Q] ->
  menne_approximate_affine_model A f a (menne_affine_multiple_point w D) ->
  has_approximate_differential NY A g a (q^-1 *: (\sum_i D i)).
Proof.
move=> Q0 agreement value model.
have at_a : A a := model.1.
have ga : g a = q^-1 *: (\sum_i w i).
  rewrite (agreement a at_a) value menne_multiple_point_averageE.
  by under eq_bigr do rewrite tnth_mktuple.
split=> // W W_near.
have [e e0 ball_W] := (metricType_numDomainType.nbhs_mdistP (0 : real_line_metric R) W).1 W_near.
pose c := (Num.sqrt q)^-1.
have c0 : 0 <= c by rewrite /c invr_ge0 sqrtr_ge0.
have den0 : 0 < 1+c by rewrite ltr_pwDl.
pose d := e/(1+c).
have d0 : 0 < d by rewrite /d divr_gt0.
have cd : c*d < e.
  by rewrite /d mulrA [c*e]mulrC ltr_pdivrMr // mulrDr mulr1 ltrDr.
have model_density := menne_affine_model_good_density model d0.
apply: (@local_zero_density_mono R X mu V _ _ setT a (euclidean_approximate_context R n)
  openT I _ model_density).
move=> x _ bad [Ax [xa close]].
have nx : 0 < NX (x-a) by rewrite inner_norm_gt0 subr_eq0.
pose h := q^-1 *: (\sum_i D i).
pose error := NY (g x-g a-h (x-a)).
have bound : error <= c*menne_matching_distance (f x) (menne_affine_multiple_point w D (x-a)).
  rewrite /error (agreement x Ax) ga -addrA -opprD -menne_2_3_average_affine_model.
  exact: menne_multiple_point_average_lipschitz Q0 _ _.
apply: bad; exists (error/NX (x-a) : real_line_metric R); split; first by split.
apply: ball_W.
change (`|0-error/NX (x-a)| < e).
have quotient0 : 0 <= error/NX (x-a) by apply: divr_ge0 (ltW nx); exact: inner_norm_nonnegative.
rewrite sub0r normrN (ger0_norm quotient0) ltr_pdivrMr //.
apply: le_lt_trans (le_trans bound (@ler_wpM2l R c c0 _ _ (ltW close))) _.
by rewrite mulrA ltr_pM2r.
Qed.

End MultiplePointAverageDifferential.

Section MultiplePointAverageOfSheets.
Variables (R : realType) (n m Q : nat) (J : countType).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n.+1)).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n.+1)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation L := (Hom (R_n R n.+1) (R_n R m)).
Local Notation M := (menne_multiple_point_space Y Q).
Local Notation mu := (@euclidean_lebesgue_measure R n.+1).
Variables (A : set X) (f : X -> M) (g : X -> Y) (A_i : J -> set X) (f_i : J -> X -> Y).
Local Notation active a := [set i | A_i i a].

Theorem menne_2_3_approximate_differential_of_average :
  (0 < Q)%N -> measure_measurable mu A ->
  (forall i, measure_measurable mu (A_i i)) -> (forall i, is_metric_lipschitz (A_i i) (f_i i)) ->
  (forall x, A x -> forall y, @counting_measure R J [set i | A_i i x /\ f_i i x = y] =
    (menne_multiplicity (f x) y)%:R%:E) ->
  (forall x, A x -> g x = menne_multiple_point_average (f x)) ->
  measure_almost_everywhere_on mu A [set a |
    exists (e : 'I_Q -> J) (D : 'I_Q -> L), injective e /\ active a = e @` setT /\
      (forall i, has_approximate_differential NY (A_i (e i)) (f_i (e i)) a (D i)) /\
      has_approximate_differential NY A g a ((Q%:R:R)^-1 *: (\sum_i D i))].
Proof.
move=> Q0 measured_A measured_sheets lips counts agreement.
have at_sheets := @menne_sheet_approximate_affine_formula R n m Q J A f A_i f_i measured_A measured_sheets lips counts.
apply: (measure_almost_everywhere_on_implication _ _ _).2.
apply: (measure_almost_everywhere_mono (euclidean_lebesgue_is_measure R n.+1) _
  ((measure_almost_everywhere_on_implication _ _ _).1 at_sheets)).
move=> a data in_A; have [e [D [inj_e [active_e [derivatives [_ model]]]]]] := data in_A.
have at_a : A a := model.1.
have value : f a = menne_qpoint_of_tuple [tuple f_i (e i) a | i < Q].
  apply: menne_qpoint_ext=> y.
  have h := counts a at_a y.
  change (@counting_measure R J [set i | active a i /\ f_i i a = y] =
    (menne_multiplicity (f a) y)%:R%:E) in h.
  rewrite active_e (menne_sheet_tuple_count (f_i ^~ a) y inj_e) in h.
  by case: h=> /eqP; rewrite eqr_nat=> /eqP <-.
exists e,D; split=> //; split=> //; split=> //.
exact: (@menne_2_3_average_of_approximate_affine_model R n.+1 m Q A f g a
  (fun i => f_i (e i) a) D Q0 agreement value model).
Qed.

Corollary menne_2_3_differential_of_average (Dg : X -> L) :
  (0 < Q)%N -> measure_measurable mu A ->
  (forall i, measure_measurable mu (A_i i)) -> (forall i, is_metric_lipschitz (A_i i) (f_i i)) ->
  (forall x, A x -> forall y, @counting_measure R J [set i | A_i i x /\ f_i i x = y] =
    (menne_multiplicity (f x) y)%:R%:E) ->
  (forall x, A x -> g x = menne_multiple_point_average (f x)) ->
  measure_almost_everywhere_on mu A [set a | has_norm_differential NX NY setT g a (Dg a)] ->
  measure_almost_everywhere_on mu A [set a |
    exists (e : 'I_Q -> J) (D : 'I_Q -> L), injective e /\ active a = e @` setT /\
      (forall i, has_approximate_differential NY (A_i (e i)) (f_i (e i)) a (D i)) /\
      Dg a = (Q%:R:R)^-1 *: (\sum_i D i)].
Proof.
move=> Q0 measured_A measured_sheets lips counts agreement actual.
have measure_mu := euclidean_lebesgue_is_measure R n.+1.
have models := menne_2_3_approximate_differential_of_average Q0 measured_A measured_sheets lips counts agreement.
have density := (density_complement_zero_points_conclusions A
  (euclidean_approximate_context R n.+1)).2.2.2.1 measured_A.
have good := measure_almost_everywhere_and measure_mu ((measure_almost_everywhere_on_implication _ _ _).1 models)
  (measure_almost_everywhere_and measure_mu ((measure_almost_everywhere_on_implication _ _ _).1 density)
    ((measure_almost_everywhere_on_implication _ _ _).1 actual)).
apply: (measure_almost_everywhere_on_implication _ _ _).2.
apply: (measure_almost_everywhere_mono measure_mu _ good)=> a [models_a [density_a actual_a]] Aa.
have [e [D [inj_e [active_e [derivatives compare]]]]] := models_a Aa.
have approximate := @ordinary_differential_on_density_domain R n (R_n R m) NY hNY A g g a (Dg a)
  (fun _ _ => erefl _) Aa (density_a Aa) (actual_a Aa).
exists e,D; split=> //; split=> //; split=> //.
exact: (@approximate_differential_unique R n.+1 (R_n R m) NY hNY A g a _ _ approximate compare).
Qed.

End MultiplePointAverageOfSheets.
