(** Gilbarg and Trudinger (2001), Theorem 7.26(ii), p. 171.
    Apply the ball estimate to every first derivative of the actual
    second-order Sobolev family and bound the Euclidean gradient. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities
  HilbertFormCompactness RealNormUP NormMetric FiniteCoordinates FieldCoordinateExpansion
  EuclideanCoordinateMetric EuclideanLebesgueDimensions EuclideanBallVolume
  RealPower MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  ConjugateExponents TotalScalarLpUP TotalScalarLpFiniteSeminorm.
From GT2001 Require Import WeakDerivative SobolevSpaces SobolevTraceGradientApproximation.
From GT2001 Require Import PotentialMorreyMollification PotentialMorreyWeakBall SobolevSecondDerivative.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevGradient.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation ex := (@coordinate_basis R n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation omega := (@euclidean_unit_ball_volume R n).
Variables (c : T) (p r : R).
Local Notation U := [set x : T | NX (x-c) < r].
Local Notation hU := (@gt_ball_norm_domain_interior R n c r).
Local Notation mu := (measure_restrict Leb U).
Local Notation hM := (measure_restrict_is_measure hm U).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation m s := (omega*s^+n).
Local Notation q := (finite_conjugate_exponent p).
Local Notation eta := (n%:R+(1-n%:R)*q).
Local Notation gamma := (1-n%:R/p).
Local Notation C := ((2:R)^+n/(n%:R*omega)).
Local Notation factor := (real_power ((n%:R*omega)*eta^-1) q^-1).
Local Notation a := (real_power (m r) q^-1/m (r/2)).
Local Notation b := ((2*C*factor)*real_power r gamma).
Variables (f : X -> R) (D : @sobolev_derivatives R n 2%N).
Local Notation first := (@Ordinal 3 1 erefl).
Local Notation w i := (@D first (gt_one_coordinate_multiindex i)).
Local Notation H i j := (@D ord_max (gt_7_22_two_coordinate_multiindex i j)).
Local Notation W x := ([ffun i => w i x] : X).
Local Notation Hrow i x := ([ffun j => H i j x] : X).
Local Notation K i := (a*N (w i) + b*N (fun x => NX (Hrow i x))).

Theorem gt_7_26_weak_ball_sobolev_gradient_bound :
  (0 < n)%N -> n%:R < p -> 0 < r -> @is_sobolev_derivative_family R n U hU 2%N p f D ->
  measure_almost_everywhere mu [set x : T | NX (W x) <= \sum_(i < n) K i].
Proof.
move=> hn hp hr hD.
have hCoord i : measure_almost_everywhere mu [set x : T | `|w i x| <= K i].
  have [hW hWL] := hD.2 first (gt_one_coordinate_multiindex i).
  have hGrad j : total_scalar_lp mu p%:E (H i j) /\
      @has_weak_derivative R n U hU 1%N (gt_one_coordinate_multiindex j) (w i) (H i j).
    have [hH hHL] := hD.2 ord_max (gt_7_22_two_coordinate_multiindex i j).
    split=> //.
    exact: (@gt_7_22_first_weak_derivative_has_first_weak_derivative R n U hU f _ _ i j hW hH).
  exact: (@gt_7_26_weak_ball_essential_value_bound R n c p r (w i) (fun j => H i j) hn hp hr hWL hGrad).1.
have hAll := @measure_almost_everywhere_countable R T [the choiceType of 'I_n] mu hM setT
  (fun i => [set x : T | `|w i x| <= K i]) (finite_set_countable (@finite_finset [the finType of 'I_n] setT)) (fun i _ => hCoord i).
apply: (@measure_almost_everywhere_mono R T mu hM _ _ _ hAll)=> x hx.
have hExpand : W x = \sum_(i < n) w i x *: ex i.
  rewrite -{1}(@field_coordinate_expansion R n (W x)).
  by apply: eq_bigr=> i _; rewrite ffunE.
change (is_true (NX (W x) <= \sum_(i < n) K i)).
rewrite hExpand.
apply: le_trans (@real_seminorm_sum R X NX (inner_norm_real_norm hX).1
  'I_n (fun i => w i x *: ex i)) _.
apply: ler_sum=> i _.
rewrite inner_normZ euclidean_coordinate_unit_norm mulr1.
exact: hx i Logic.I.
Qed.
End SobolevGradient.
