(** Federer (1969), 5.2.6, pp. 540–541. Integrating the
    coordinate sum in the weak equation and the gradient
    bound uses finite additivity of the signed integral. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals
  constructive_ereal topology.
From Federer Require Import MeasureUP MeasureIntegralUP MeasureSubsetIntegral
  SummableRealFunctionUP SummableRealArithmetic RealSubsetIntegralGraph
  LatticeL1ApproximationLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_finite_test_integrals_sum]: the
    exchanges of a finite signed sum with integration in
    Federer 5.2.6, p. 541, use 2.4.4(4), pp. 82–83. *)
Lemma elliptic_finite_test_integrals_sum (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (hm : is_measure mu) (I : finType)
    (f : I -> X -> R) (a : I -> R) :
  (forall i, is_measure_integral mu (real_total_integrand (f i)) (a i)%:E) ->
  is_measure_integral mu (real_total_integrand (fun x => \sum_i f i x)) (\sum_i a i)%:E.
Proof.
move=> h.
set s := index_enum I.
change (is_measure_integral mu (real_total_integrand (fun x => \sum_(i <- s) f i x))
  (\sum_(i <- s) a i)%:E).
elim: s=> [|i s ih].
- have -> : (fun x : X => \sum_(i <- [::]) f i x) = (fun _ => (0:R)).
    by apply: funext=> x; rewrite big_nil.
  rewrite big_nil; exact: real_total_zero_integral hm.
- have -> : (fun x : X => \sum_(j <- i::s) f j x) = (fun x => f i x + \sum_(j <- s) f j x).
    by apply: funext=> x; rewrite big_cons.
  rewrite [\sum_(j <- i::s) a j]big_cons.
  exact (@real_total_integral_add R X mu hm (f i) (fun x => \sum_(j <- s) f j x)
    (a i) (\sum_(j <- s) a j) (h i) ih).
Qed.

(** Source for [elliptic_finite_test_subset_integrals_sum]:
    the same finite sum law for the original integral over
    the ball, Federer 5.2.6, p. 541. The zero-extension
    characterization of 2.4.10 fixes the integration set. *)
Lemma elliptic_finite_test_subset_integrals_sum (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (hm : is_measure mu) (A : set X) (I : finType)
    (f : I -> X -> R) (a : I -> R) :
  (forall i, is_measure_subset_integral mu A (real_total_integrand (f i)) (a i)%:E) ->
  is_measure_subset_integral mu A (real_total_integrand (fun x => \sum_i f i x)) (\sum_i a i)%:E.
Proof.
move=> h.
pose g i x := if pselect (A x) then f i x else 0.
have hOn i x : A x -> g i x = f i x by rewrite /g; case: pselect.
have hOff i x : ~ A x -> g i x = 0 by rewrite /g; case: pselect.
have hTotal i := (@real_subset_integral_total R X mu A (f i) (g i) (a i)%:E
  (hOn i) (hOff i)).1 (h i).
have hSum := @elliptic_finite_test_integrals_sum R X mu hm I g a hTotal.
apply: (@real_subset_integral_total R X mu A _ _ (\sum_i a i)%:E _ _).2 hSum.
- move=> x hx; by apply: eq_bigr=> i _; exact: hOn.
- move=> x hx; by apply: big1=> i _; exact: hOff.
Qed.

(** Source for [elliptic_test_subset_integral_scale]:
    finite real coefficients can be put outside the
    original subset integral by Federer 2.4.4(3), p. 82.
    This includes zero entries of the coefficient matrix
    in the coordinate equation of 5.2.6, p. 541. *)
Lemma elliptic_test_subset_integral_scale (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (hm : is_measure mu) (A : set X)
    (f : X -> R) (a c : R) :
  is_measure_subset_integral mu A (real_total_integrand f) a%:E ->
  is_measure_subset_integral mu A (real_total_integrand (fun x => c*f x)) (c*a)%:E.
Proof.
move=> h.
pose g x := if pselect (A x) then f x else 0.
have hOn x : A x -> g x = f x by rewrite /g; case: pselect.
have hOff x : ~ A x -> g x = 0 by rewrite /g; case: pselect.
have hFull := (@real_subset_integral_total R X mu A f g a%:E hOn hOff).1 h.
have hScaled := @real_total_integral_scale R X mu hm g a c hFull.
have hAgree x : A x -> c*g x = c*f x by move=> hx; rewrite hOn.
have hZero x : ~ A x -> c*g x = 0 by move=> hx; rewrite hOff // mulr0.
exact: (@real_subset_integral_total R X mu A (fun x => c*f x) (fun x => c*g x)
  (c*a)%:E hAgree hZero).2 hScaled.
Qed.
