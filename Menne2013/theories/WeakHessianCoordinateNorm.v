(** Menne (2013), Lemma 3.6, p. 725. Use uniqueness of
    scalar weak derivatives to compare the Hessian on subballs. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric InnerNormedTopology EuclideanLebesgueDimensions EuclideanBallVolume
  Hom HilbertFormCompactness FiniteCoordinates SphereIntegralParametric
  MeasureUP MeasureRestriction MeasureAlmostUP TotalScalarLpUP TotalScalarLpFiniteSeminorm
  TotalScalarLpAlmostEquality.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative
  PotentialMorreyMollification SobolevDerivativeUniqueness.
From Menne2013 Require Import InteriorCoordinateLpSum.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeakHessianCoordinateNorm.
Variables (R : realType) (m k : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation T := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation B a r := [set x : T | NX (x-a) < r].
Local Notation hB a r := (@gt_ball_norm_domain_interior R m a r).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation L W p := (total_scalar_lp (mu W) p%:E).
Local Notation N W p := (finite_total_scalar_lp_norm (mu W) p%:E).
Local Notation e := (@coordinate_basis R m).
Local Notation Wk a r i := (has_weak_derivative (hB a r) (gt_one_coordinate_multiindex i)).
Local Notation JJ := [the finType of ('I_m * 'I_k)%type].
Local Notation JJJ := [the finType of (JJ * 'I_m)%type].
Local Notation HessLen w := (fun x : X => \sum_(j : JJJ) `|w j.1.1 j.1.2 j.2 x|).

Theorem menne_3_6_weak_hessian_coordinate_norm (a : T) r p (F : X -> H)
    (w : 'I_m -> 'I_k -> 'I_m -> X -> R) b :
  0 < r -> 1 < p ->
  (forall i j d, L (B a r) p (w i j d) /\ Wk a r d (fun x => F x (e i) j) (w i j d)) ->
  (forall i j d, exists v : X -> R, L (B a r) p v /\ N (B a r) p v <= b /\
    Wk a r d (fun x => F x (e i) j) v) ->
  L (B a r) p (HessLen w) /\ N (B a r) p (HessLen w) <= (#|JJJ|%:R : R)*b.
Proof.
move=> hr hp hW hLocal.
pose U := B a r.
pose mass := @euclidean_unit_ball_volume R m*r^+m.
have hMass : mu U setT=mass%:E.
  rewrite /measure_restrict setIT.
  have eU : U = [set x : T | `|x-a| < r] by apply/seteqP; split=> x; rewrite /= inner_norm_topologyE.
  by rewrite eU euclidean_ball_measure.
have hM0 : 0 <= mass := mulr_ge0 (ltW (euclidean_unit_ball_volumeE R m).2) (exprn_ge0 _ (ltW hr)).
have hUM := @gt_ball_lebesgue_measurable R m a r.
have hEach i j d : N U p (w i j d) <= b.
  have [v [hv [hN hDV]]] := hLocal i j d.
  have [hLP hDW] := hW i j d.
  have hEq := @gt_7_22_weak_derivative_unique_lp R m 1%N U (hB a r) hUM p mass
    (gt_one_coordinate_multiindex d) _ _ _ hp hM0 hMass hDW hDV hLP hv.
  rewrite /finite_total_scalar_lp_norm (@total_scalar_lp_norm_almost_equal R T
    (mu U) (hm U) p%:E _ _ hLP hv hEq).
  exact hN.
have [hL hN] := @menne_3_6_interior_coordinate_abs_sum R T JJJ (mu U) (hm U) p
  (fun j => w j.1.1 j.1.2 j.2) (ltW hp) (fun j => (hW j.1.1 j.1.2 j.2).1).
split; first exact hL.
have hSum : (\sum_(j : JJJ) N U p (w j.1.1 j.1.2 j.2)) <= \sum_(j : JJJ) b.
  by apply: ler_sum=> j _; exact: hEach.
apply: le_trans hN _.
rewrite sumr_const cardT -cardE in hSum.
rewrite (mulr_natl b #|JJJ|).
exact hSum.
Qed.
End WeakHessianCoordinateNorm.
