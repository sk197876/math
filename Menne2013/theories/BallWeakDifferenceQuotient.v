(** Menne (2013), Lemma 3.6, p. 725. The common translate
    domain contains the ball of radius r-h, and the actual
    vector quotient and its gradient have quadratic data there. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions EuclideanBallVolume Hom FiniteCoordinates
  InnerNorm InnerNormInequalities InnerMetric InnerNormedTopology HilbertFormCompactness
  NormDifferentialUP MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence SummableRealFunctionUP
  TotalScalarLpUP TotalScalarLpFiniteSeminorm.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative
  PotentialMorreyMollification.
From Giusti2003 Require Import DirichletEuclideanMeasurability BoundaryCoordinateSquareMoment
  BoundaryTangentialGradientMoment.
From Menne2013 Require Import WeakDifferenceQuotientGradient InteriorValueLoneBound.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BallWeakDifferenceQuotient.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation ex := (@coordinate_basis R m).
Local Notation B a r := [set x : T | NX (x-a) < r].
Local Notation hB a r := (@gt_ball_norm_domain_interior R m a r).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I W f c := (is_measure_integral (mu W) (real_total_integrand f) c%:E).
Local Notation L2 W := (total_scalar_lp (mu W) (2:R)%:E).

Lemma menne_3_6_ball_mass (a : T) r :
  0 < r -> mu (B a r) setT = (@euclidean_unit_ball_volume R m*r^+m)%:E.
Proof.
move=> hr; rewrite /measure_restrict setIT.
have e : B a r = [set x : T | `|x-a| < r] by apply/seteqP; split=> x; rewrite /= inner_norm_topologyE.
by rewrite e euclidean_ball_measure.
Qed.

Theorem menne_3_6_ball_weak_difference_quotient (a : T) (r h : R) (z : X)
    (u : X -> Y) (F : X -> H) :
  (0 < m)%N -> 0 < h -> h < r -> NX z <= h ->
  (forall j, L2 (B a r) (fun x => u x j)) ->
  (forall i j, L2 (B a r) (fun x => F x (ex i) j) /\
    has_weak_derivative (hB a r) (gt_one_coordinate_multiindex i) (fun x => u x j) (fun x => F x (ex i) j)) ->
  let v := fun x => h^-1*:(u (z+x)-u x) in
  let G := fun x => h^-1*:(F (z+x)-F x) in
  (forall j, L2 (B a (r-h)) (fun x => v x j)) /\
  (forall i j, L2 (B a (r-h)) (fun x => G x (ex i) j) /\
    has_weak_derivative (hB a (r-h)) (gt_one_coordinate_multiindex i)
      (fun x => v x j) (fun x => G x (ex i) j)) /\
  exists c, I (B a (r-h)) (fun x => NY (v x)) c.
Proof.
move=> hm0 hh hhr hz hu hWeak v G.
have hr := lt_trans hh hhr.
have hw : 0 < r-h by rewrite subr_gt0.
pose U := B a r.
pose W := B a (r-h).
pose P := B (a-z) r.
pose tau (x : T) : T := z+x.
have eS (x : T) : x-(a-z)=tau x-a by rewrite /tau opprB addrCA addrA.
have hUP : tau @` P=U.
  apply/seteqP; split.
  - by move=> y [x hx <-]; move: hx; rewrite /P /U /= eS.
  move=> y hy; exists (y-z); last by rewrite /tau addrC subrK.
  by rewrite /P /= eS /tau [z+(y-z)]addrC subrK.
have hWU : W `<=` U.
  move=> x; rewrite /W /U /= => hx.
  lra.
have hWP : W `<=` P.
  move=> x hx.
  rewrite /P /= eS /tau -addrA.
  apply: le_lt_trans (inner_norm_triangle hX z (x-a)) _.
  change (is_true (NX (x-a) < r-h)) in hx; lra.
pose mass q := @euclidean_unit_ball_volume R m*q^+m.
have hMass0 q : 0 < q -> 0 <= mass q.
  move=> hq; exact: mulr_ge0 (ltW (euclidean_unit_ball_volumeE R m).2) (exprn_ge0 _ (ltW hq)).
have hUM := @gt_ball_lebesgue_measurable R m a r.
have hPM := @gt_ball_lebesgue_measurable R m (a-z) r.
have hWM := @gt_ball_lebesgue_measurable R m a (r-h).
have hCoord i j : L2 W (fun x => v x j) /\
  L2 W (fun x => G x (ex i) j) /\
  has_weak_derivative (hB a (r-h)) (gt_one_coordinate_multiindex i)
    (fun x => v x j) (fun x => G x (ex i) j).
  have [hF hD] := hWeak i j.
  have hi := (@giusti_10_3_scalar_lp_quadratic_moment R T (mu U) (hm U) _ hF).1.
  have hQ := @menne_3_6_scalar_weak_difference_quotient R m z h U P W
    (hB a r) (hB (a-z) r) (hB a (r-h)) hUP hWU hWP hUM hPM hWM
    (mass r) (mass (r-h)) (hMass0 r hr) (hMass0 (r-h) hw)
    (@menne_3_6_ball_mass (a-z) r hr) (@menne_3_6_ball_mass a (r-h) hw)
    i _ _ _ (hu j) hF hi hD.
  have eU : (fun x : X => v x j) = (fun x : X => h^-1*(u (tau x) j-u x j)).
    by apply: funext=> x; rewrite /v /tau ffunE ffunE ffunE.
  have eG : (fun x : X => G x (ex i) j) = (fun x : X => h^-1*(F (tau x) (ex i) j-F x (ex i) j)).
    apply: funext=> x; rewrite /G hom_scaleE ffunE.
    have e : (F (tau x)-F x) (ex i)=F (tau x) (ex i)-F x (ex i).
      by rewrite -[(-F x)]scaleN1r hom_addE hom_scaleE scaleN1r.
    by rewrite e !ffunE.
  by rewrite -eU -eG in hQ.
have hValue j : L2 W (fun x => v x j) := (hCoord (@Ordinal m 0 hm0) j).1.
split; first exact hValue.
split; first by move=> i j; exact: (hCoord i j).2.
have hvM := @giusti_10_61_euclidean_value_measurable R T k (mu W) (hm W) v
  (fun j => (hValue j).2.1).
pose valueN j := finite_total_scalar_lp_norm (mu W) (2:R)%:E (fun x => v x j).
have hvI0 := @giusti_10_3_coordinate_lp_square_moment R T k (mu W) (hm W)
  (fun j x => v x j) hValue.
have hvI : I W (fun x => (NY (v x))^+2) (\sum_j (valueN j)^+2).
  apply: (measure_integral_graph_equivalent _ hvI0)=> x y.
  have eV : [ffun j : 'I_k => v x j]=v x.
    by apply/ffunP=> j; rewrite ffunE.
  by rewrite !real_total_integrand_graph eV.
have [c [hc _]] := @menne_3_4_quadratic_value_lone_bound R T Y (@euclidean_inner_product R k)
  hY (mu W) (hm W) v (\sum_j (valueN j)^+2) (mass (r-h)) (hMass0 (r-h) hw)
  (@menne_3_6_ball_mass a (r-h) hw) hvM hvI.
by exists c.
Qed.
End BallWeakDifferenceQuotient.
