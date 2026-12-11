(** Federer (1969), 5.2.5, p. 539. The factorial
    identity for grouped derivatives has the same
    equality under integration over the original ball.
    Taking nonnegative roots converts it to the local
    L² norm identity used in the Sobolev estimate. *)
From mathcomp Require Import all_boot all_order all_algebra reals classical_sets
  constructive_ereal topology.
From Federer Require Import MeasureUP MeasureSubsetIntegral MeasureIntegralUP MeasureIntegralUniqueness
  SummableRealFunctionUP RealSubsetIntegralGraph RealSubsetFiniteScale.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [harmonic_factorial_local_norm_identity]: the
    squared factorial identity integrated in Federer 5.2.5,
    p. 539. The same identity with square-root factorials
    replaces the norms of D^i(D^q f) by those of D^(i+q)f. *)
Lemma harmonic_factorial_local_norm_identity (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (hm : is_measure mu) (U : set X)
    (f g : X -> R) (a b c d : R) :
  0 <= a -> 0 <= b -> 0 < c -> 0 < d ->
  (forall x, U x -> c*(f x)^+2 = d*(g x)^+2) ->
  is_measure_subset_integral mu U (real_total_integrand (fun x => (f x)^+2)) (a^+2)%:E ->
  is_measure_subset_integral mu U (real_total_integrand (fun x => (g x)^+2)) (b^+2)%:E ->
  Num.sqrt c*a = Num.sqrt d*b.
Proof.
move=> ha hb hc hd hValues hF hG.
pose w x := c*(f x)^+2.
have hI := @real_subset_integral_multiply_finite_scale R X mu hm U w
  (fun x => (f x)^+2) (a^+2) c (lt0r_neq0 hc) (fun _ _ => erefl _) hF.
have hJ := @real_subset_integral_multiply_finite_scale R X mu hm U w
  (fun x => (g x)^+2) (b^+2) d (lt0r_neq0 hd) hValues hG.
have hValues2 : c*a^+2 = d*b^+2.
  have h := measure_integral_unique hI hJ.
  exact: (congr1 (@fine R) h).
have hLeft : 0 <= Num.sqrt c*a := mulr_ge0 (sqrtr_ge0 _) ha.
have hRight : 0 <= Num.sqrt d*b := mulr_ge0 (sqrtr_ge0 _) hb.
apply/eqP; rewrite eq_le -(ler_sqr hLeft hRight) -(ler_sqr hRight hLeft).
by rewrite !exprMn !(sqr_sqrtr (ltW hc)) !(sqr_sqrtr (ltW hd)) hValues2 lexx.
Qed.

(** Source for [harmonic_factorial_local_norm_transfer]:
    the grouped local squared integral in Federer 5.2.5,
    p. 539, is finite whenever the original higher jet's
    squared integral is finite. Its nonnegative root
    has the stated factorial weight. *)
Lemma harmonic_factorial_local_norm_transfer (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (hm : is_measure mu) (U : set X)
    (f g : X -> R) (a c d : R) :
  0 <= a -> 0 < c -> 0 < d ->
  (forall x, U x -> c*(f x)^+2 = d*(g x)^+2) ->
  is_measure_subset_integral mu U (real_total_integrand (fun x => (f x)^+2)) (a^+2)%:E ->
  exists b : R, 0 <= b /\
    is_measure_subset_integral mu U (real_total_integrand (fun x => (g x)^+2)) (b^+2)%:E /\
    Num.sqrt c*a = Num.sqrt d*b.
Proof.
move=> ha hc hd hValues hF.
pose w x := c*(f x)^+2.
have hI := @real_subset_integral_multiply_finite_scale R X mu hm U w
  (fun x => (f x)^+2) (a^+2) c (lt0r_neq0 hc) (fun _ _ => erefl _) hF.
have hJ := @real_subset_integral_cancel_finite_scale R X mu hm U w
  (fun x => (g x)^+2) (c*a^+2) d (lt0r_neq0 hd) hValues hI.
pose u := d^-1*(c*a^+2).
pose b := Num.sqrt u.
have hci : 0 <= d^-1 by rewrite invr_ge0; exact: ltW hd.
have hu : 0 <= u := mulr_ge0 hci (mulr_ge0 (ltW hc) (sqr_ge0 a)).
have hb : 0 <= b := sqrtr_ge0 _.
have hG : is_measure_subset_integral mu U (real_total_integrand (fun x => (g x)^+2)) (b^+2)%:E.
  by rewrite /b (sqr_sqrtr hu).
exists b; split=> //; split=> //.
exact: (@harmonic_factorial_local_norm_identity R X mu hm U f g a b c d ha hb hc hd hValues hF hG).
Qed.
