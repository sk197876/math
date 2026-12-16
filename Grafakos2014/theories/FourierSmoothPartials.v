(** Grafakos (2014), Proposition 2.2.11(9), pp. 109–110.
    Iteration in a single coordinate gives the Fourier multiplier
    of every even pure partial derivative of a compactly supported
    smooth real function. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  RealNormUP RealMetricBackground Hom EuclideanLebesgueDimensions MetricClosedBalls SubmanifoldCompactChartExistence
  HilbertFormCompactness EuclideanDistributionMeasureContext FiniteCoordinates
  NormRegularity NormClassOneUP NormDifferentialUP NormPartialDerivative NormedCurveDerivativeUP
  SphereIntegralOpenClass SphereIntegralParametric CoordinatePartials
  CircularTrigonometrySealed.
From Grafakos2014 Require Import FourierDerivative.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FourierSmoothPartials.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation T := (inner_metric_space hX).
Local Notation N := (inner_norm hX).
Local Notation hN := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation hS := (@scalar_absolute_value_norm R).
Local Notation e := (@coordinate_basis R n).
Local Notation TF := (@grafakos_fourier_real_function R n).
Local Notation tau := (2*@CircularTrigonometry.half_period R).
Local Notation partial := (@coordinate_partial_value R n R^o NS).
Local Notation partials := (@coordinate_partials R n R^o NS).
Local Notation Smooth g := (norm_class_all_orders hN hS setT g).

Variable B : R.
Local Notation K := ([set x : T | N x <= B]).

Local Lemma compact_support_ball : compact K.
Proof.
have h := @euclidean_inner_closed_ball_compact R n 0 B.
have eK : metric_closed_ball (0:T) B = K.
  apply: funext=> x.
  change ((mdist (0:T) x <= B) = (N x <= B) :> Prop).
  by rewrite inner_metric_distanceE sub0r inner_normN.
by rewrite eK in h.
Qed.

Lemma grafakos_smooth_partial_zero_off_ball (g : X -> R^o) (j : 'I_n) :
  (forall x, B < N x -> g x = 0) ->
  forall x, B < N x -> partial g j x = 0.
Proof.
move=> hOff x hx.
apply: (@coordinate_partial_valueE R n R^o NS hS).
rewrite /has_norm_partial_derivative /punctured_norm_limit.
move=> eps he; exists (N x-B); split; first by rewrite subr_gt0.
move=> t /andP[_ ht].
have hNear : B < N (x+t*:e j).
  have hTri := @real_seminorm_triangle R X N hN.1 (x+t*:e j) (-(t*:e j)).
  rewrite addrK inner_normN inner_normZ coordinate_basis_inner_norm mulr1 in hTri.
  lra.
by rewrite (hOff _ hNear) (hOff _ hx) subrr ?scaler0 ?mulr0 ?subr0 ?normr0.
Qed.

Lemma grafakos_smooth_partials_zero_off_ball (g : X -> R^o) s :
  (forall x, B < N x -> g x = 0) ->
  forall x, B < N x -> partials g s x = 0.
Proof.
move=> hOff; elim: s=> [|j s ih] //=.
exact: grafakos_smooth_partial_zero_off_ball.
Qed.

Local Lemma transform_partial (g : X -> R^o) (j : 'I_n) xi :
  Smooth g -> (forall x, B < N x -> g x = 0) ->
  TF (partial g j) xi = (-(tau*xi j)*(TF g xi).2, (tau*xi j)*(TF g xi).1).
Proof.
move=> hg hOff.
have [D hD] := (@norm_class_firstP R X R^o N NS hN hS setT g).1 (hg 1%N).
have hEq : partial g j = fun x => D x (e j).
  apply: funext=> x.
  apply: (@coordinate_partial_valueE R n R^o NS hS).
  exact: (@norm_differential_partial R n R^o N NS hN hS setT g x (D x) (norm_class_one_differential hD I) j).
rewrite hEq.
apply: (@grafakos_2_2_11_compact_coordinate R n K g D compact_support_ball hD).
by move=> x /negP hx; apply: hOff; rewrite ltNge.
Qed.

Theorem grafakos_2_2_11_even_partial_multiplier (f : X -> R^o) (j : 'I_n) xi k :
  Smooth f -> (forall x, B < N x -> f x = 0) ->
  let p := partials f (nseq (k.*2) j) in
  TF p xi = (((-(tau*xi j)^+2)^+k)*(TF f xi).1,
             ((-(tau*xi j)^+2)^+k)*(TF f xi).2).
Proof.
move=> hf hOff; elim: k=> [|k ih].
  change (TF f xi = (1*(TF f xi).1,1*(TF f xi).2)).
  rewrite !mul1r; by case: (TF f xi).
pose g := partials f (nseq k.*2 j).
change (TF (partial (partial g j) j) xi =
  (((-(tau*xi j)^+2)^+k.+1)*(TF f xi).1,
   ((-(tau*xi j)^+2)^+k.+1)*(TF f xi).2)).
cbv zeta in ih; fold g in ih.
have hg : Smooth g := @coordinate_partials_smooth R n R^o NS hS setT f _ hf.
have hgj := (@open_class_partial_smooth R n R^o NS hS setT g j hg).1.
have hGo : forall x, B < N x -> g x = 0 := grafakos_smooth_partials_zero_off_ball _ hOff.
have hJo := grafakos_smooth_partial_zero_off_ball j hGo.
rewrite (@transform_partial _ _ xi hgj hJo) (@transform_partial _ _ xi hg hGo) ih /= !exprS.
congr (_, _); ring.
Qed.
End FourierSmoothPartials.
