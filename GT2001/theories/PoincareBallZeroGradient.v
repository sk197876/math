(** Gilbarg and Trudinger (2001), (7.45), p. 164: on a ball B, a
    function u in W^{1,2}(B) with Du = 0 almost everywhere is almost
    everywhere equal to a constant, namely its mean u_B, since
    ||u - u_B||_1 <= C ||Du||_1 = 0. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm HilbertFormCompactness EuclideanLebesgueDimensions
  EuclideanBallVolume MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureRestriction TotalScalarLpUP TotalScalarLpFiniteSeminorm
  TotalScalarLpNormLaws TotalScalarLpZeroCriterion TotalScalarLpAlmostEquality.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative
  PotentialMorreyMollification PotentialMeanPoincareWeakBallLone.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BallZeroGradient.
Variables (R : realType) (m : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation T := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable c : T.
Local Notation B r := [set x : T | NX (x-c) < r].
Local Notation hB r := (@gt_ball_norm_domain_interior R m c r).
Local Notation mu r := (measure_restrict Leb (B r)).
Local Notation hm r := (measure_restrict_is_measure hLeb (B r)).
Local Notation L r p := (total_scalar_lp (mu r) p%:E).

(** Source for [gt_7_45_ball_zero_gradient_constant]: (7.45), p. 164,
    with Du = 0: a function in W^{1,2} of a ball whose weak gradient
    vanishes almost everywhere is almost everywhere constant. *)
Theorem gt_7_45_ball_zero_gradient_constant (r : R) (f : X -> R)
    (w : 'I_m -> X -> R) :
  (0 < m)%N -> 0 < r -> L r (2:R) f ->
  (forall j, L r (2:R) (w j) /\
    has_weak_derivative (hB r) (gt_one_coordinate_multiindex j) f (w j)) ->
  (forall j, measure_almost_everywhere (mu r) [set x | w j x = 0]) ->
  exists k : R, measure_almost_everywhere (mu r) [set x | f x = k].
Proof.
move=> hm0 hr hf hw hz.
have [a [_ [hg1 [hW1 hN]]]] :=
  gt_7_45_weak_ball_mean_poincare_lone hm0 hr hf hw.
have hall := @measure_almost_everywhere_countable R T 'I_m (mu r) (hm r)
  setT (fun j => [set x | w j x = 0]) (countableP _) (fun j _ => hz j).
have hWz : measure_almost_everywhere (mu r)
    [set x | NX ([ffun j => w j x] : X) = 0].
  apply: (measure_almost_everywhere_mono (hm r) _ hall)=> x hx.
  have e : ([ffun j => w j x] : X) = 0.
    by apply/ffunP=> j; rewrite !ffunE; exact: hx j Logic.I.
  by rewrite /= e inner_norm0.
have hNW := total_scalar_lp_almost_zero_norm (hm r) hW1 hWz.
rewrite /finite_total_scalar_lp_norm hNW /= mulr0 in hN.
pose P := a / (@euclidean_unit_ball_volume R m * r ^+ m).
have hE := finite_total_scalar_lp_norm_exact (hm r) hg1.
have h0 := total_scalar_lp_norm_nonnegative (hm r) (lexx _) hg1.2.1.
have hN0 : finite_total_scalar_lp_norm (mu r) 1%:E (fun x => f x - P) = 0.
  by apply/eqP; rewrite eq_le hN /=; exact: fine_ge0.
have hZ : total_scalar_lp_norm (mu r) 1%:E (fun x => f x - P) = 0.
  by rewrite -hE hN0.
exists P.
apply: (measure_almost_everywhere_mono (hm r) _
  (total_scalar_lp_zero_norm_almost_zero (hm r) hg1 hZ))=> x /= hx.
exact: subr0_eq hx.
Qed.

End BallZeroGradient.
