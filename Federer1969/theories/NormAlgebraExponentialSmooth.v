(** Federer (1969), 5.4.11, p. 633. The exponential is smooth.
    Integer scaling reduces each bounded neighborhood to the
    homogeneous series about zero, using the addition law on a line. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals topology.
From Federer Require Import TensorUP Hom AlgebraUP AlgebraPowers RealNormUP NormMetric
  NormDifferentialUP NormDifferentialLinear NormRegularity NormRegularityOperations
  NormRegularityLocal NormOpenDomainLaws NormAnalyticUP.
From Federer Require Import NormAlgebraExponentialSeries
  NormAlgebraExponentialAddition NormAlgebraExponentialPolynomial.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ExponentialSmooth.
Variables (R : realType) (A : algebra R) (N : A -> R) (hN : is_real_norm N).
Hypothesis hM : forall x y, N (alg_mul A x y) <= N x * N y.
Local Notation S := (@norm_algebra_exponential_partial R A).
Local Notation P := (@algebra_power R A).
Local Notation T := (real_norm_metric_space hN).
Variable E : A -> A.
Hypothesis hE : forall x, (fun n => (S x n : T)) @ \oo --> (E x : T).

(** Source for [norm_algebra_exponential_integer_scale]:
    5.4.11, p. 633. The addition identity in the opening paragraph. This
    supporting consequence expresses the exponential of an integer
    multiple as a power. *)
Lemma norm_algebra_exponential_integer_scale (x : A) n : E (n%:R *: x) = P (E x) n.
Proof.
elim: n=> [|n ih]; first by rewrite scale0r (norm_algebra_exponential_zero hE).
have en : (n.+1%:R:R) = 1+n%:R by rewrite -add1n natrD nat1r.
rewrite en (@norm_algebra_exponential_scaled_add R A N hN hM E hE x 1 n%:R) scale1r ih.
by [].
Qed.

(** Source for [norm_algebra_exponential_smooth]:
    5.4.11, p. 633. Smoothness used in the definition of the corrected
    frame. This supporting proof rescales a neighbourhood into the domain
    of the series criterion at zero and takes an integer power. *)
Theorem norm_algebra_exponential_smooth :
  @norm_analytic_at R A A N N hN hN setT E 0 ->
  norm_class_all_orders hN hN setT E.
Proof.
move=> [U [C [hU [_ [hClass _]]]]] k.
have hZeroClass := @norm_class_continuous R A A N N hN hN U E 0%N (hClass 0%N).
have [d [hd hBall]] := (hZeroClass 0 hU).1.
apply: norm_class_local_representatives=> x _.
have hx0 := real_seminorm_nonnegative hN.1 x.
have hRatio : 0 <= N x/d := divr_ge0 hx0 (ltW hd).
pose j := Num.Def.archi_bound (N x/d).
have hj : N x/d < j%:R := archi_boundP hRatio.
have hj0 : 0 < (j%:R:R) := le_lt_trans hRatio hj.
pose c := (j%:R:R)^-1.
have hc : 0 < c by rewrite /c invr_gt0.
pose V := [set y : A | N (y-0) < j%:R*d].
have hxV : V x.
  rewrite /V /= subr0.
  by move: hj; rewrite ltr_pdivrMr.
have hOpen y (hy : V y) : norm_domain_interior N V y.
  exact: (@norm_open_ball_domain_interior R A N hN 0 (j%:R*d) y hy).
have hIn y (hy : V y) : U (c *: y).
  have hs : N (c *: y) < d.
    rewrite (real_seminorm_scale hN.1) (ger0_norm (ltW hc)) /c.
    rewrite mulrC ltr_pdivrMr //.
    by move: hy; rewrite /V /= subr0 mulrC.
  by move: (@hBall (c *: y) hs); rewrite add0r.
pose D := hom_of_linear (linear_id A).
have hD : norm_bounded_linear N N D.
  exists 1; split; first exact ler01; by move=> y; rewrite /D hom_of_linearE mul1r.
have hLinear := norm_bounded_linear_scale hN c hD.
have hAffine : norm_class hN hN V (fun y => c *: y) k.
  have he := @norm_class_linear R A A N N hN hN V (c *: D) k hOpen hLinear.
  apply: (@norm_class_domain_agreement R A A N N hN hN V (c *: D) (fun y=>c*:y) k _ he).
  by move=> y _; rewrite hom_scaleE /D hom_of_linearE.
have hComp := @norm_class_compose_on R A A A N N N hN hN hN V U (fun y=>c*:y) E k hIn hAffine (hClass k).
have hPow := @norm_algebra_power_class R A N hN hM V k (fun y=>E (c*:y)) hOpen hComp j.
exists V,(fun y => P (E (c *: y)) j); split; first exact hxV.
split; first by move=> y _.
split; first exact hPow.
move=> y _.
by rewrite -(@norm_algebra_exponential_integer_scale (c *: y) j) scalerA /c (mulfV (lt0r_neq0 hj0)) scale1r.
Qed.
End ExponentialSmooth.
