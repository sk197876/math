(** Kolasiński, Lemma 9.14. Integrate the pointwise tilt
    comparison and insert the geometric tilt estimate at s/2. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  SummableRealFunctionUP SummableRealArithmetic MeasureIntegralScaleLaw.
From MK2 Require Import DecayExcess DecaySetupScalars DecayComparisonTiltNorms DecayComparisonHeightTiltScale.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonHeightTiltIntegral.
Variables (R : realType) (X : choiceType) (V : set X -> \bar R) (n k : nat).
Variables (f g d : X -> R) (s t u h : R).
Local Notation integral a b := (is_measure_integral V (real_total_integrand a) b%:E).
Local Notation psi := (fine (@mk2_9_8_normalised_excess R (s/2) k t%:E)).
Local Notation beta := (fine (@mk2_9_8_normalised_excess R s k.+2 h%:E)).
Local Notation CHT := (@mk2_9_2_height_tilt_constant R n k).

Theorem mk2_9_14_height_controls_graph_tilt_integral :
  is_measure V -> 0 < s -> 0 <= t -> 0 <= u -> 0 <= h ->
  (forall z, 0 <= f z) -> (forall z, 0 <= g z) -> (forall z, 0 <= d z) ->
  integral (fun z => (f z)^+2) t -> integral (fun z => (g z)^+2) u ->
  integral (fun z => (d z)^+2) h ->
  (forall z, f z <= g z+s^-1*d z) ->
  Num.sqrt u <= (2*(4+n%:R)/s)*Num.sqrt h -> psi <= CHT*beta.
Proof.
move=> measure_V s0 t0 u0 h0 f0 g0 d0 I_f I_g I_d compare geometric.
have inv0 : 0 <= s^-1 by rewrite invr_ge0 ltW.
have residual := @real_total_integral_scale R X V measure_V (fun z => (d z)^+2) h ((s^-1)^+2) I_d.
have I_residual : integral (fun z => (s^-1*d z)^+2) ((s^-1)^+2*h).
  apply: (@measure_integral_graph_equivalent R X V _ _ _ _ residual)=> z value.
  by rewrite !real_total_integrand_graph exprMn.
have bound := @mk2_9_14_squared_geometric_tilt_bound R X V f g (fun z => s^-1*d z)
  t u ((s^-1)^+2*h) measure_V t0 u0 (mulr_ge0 (sqr_ge0 _) h0) f0 g0
  (fun z => mulr_ge0 inv0 (d0 z)) I_f I_g I_residual compare.
rewrite (@sqrtrM R _ _ (sqr_ge0 (s^-1))) sqrtr_sqr (ger0_norm inv0) in bound.
have combined := le_trans bound (ler_wpM2l (sqrtr_ge0 (2:R)) (lerD geometric (lexx (s^-1*Num.sqrt h)))).
apply: (@mk2_9_14_geometric_height_tilt_scale R k n s t h s0 t0 h0).
rewrite div1r -mulrA.
by move: combined; rewrite -mulrDl.
Qed.

End ComparisonHeightTiltIntegral.
