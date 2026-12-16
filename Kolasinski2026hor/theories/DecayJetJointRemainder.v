(** Kolasiński, Lemma 10.5, equation (jc:Bbounds).
    The Taylor remainders for a jointly smooth integrand
    are uniform along the compact parameter interval. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import RealNormUP NormMetric NormRegularity NormDifferentialUP
  NormFirstTaylorCompactRemainder Hom MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureVectorIntegralUP PartialFunctionBasic.
From MK2 Require Import DecayJetIntegralDifferential.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetJointRemainder.
Variables (R : realType) (X Y Z : lmodType R) (T : choiceType).
Variables (NX : X -> R) (NY : Y -> R) (NZ : Z -> R).
Hypotheses (hNY : is_real_norm NY) (hNZ : is_real_norm NZ).
Variables (mu : set T -> \bar R) (U : set X) (A : set Z) (x : X).
Variable S : set (real_norm_metric_space hNZ).
Variables (p : Z -> Y) (centre : T -> Z) (J : Hom X Z) (DP : T -> Hom X Y) (L : T -> Hom Z Y).
Variables (B : X -> Y) (DB : Hom X Y) (C : R).
Local Notation P y t := (p (centre t+J (y-x))).
Local Notation integral f y := (is_measure_vector_integral mu
  (partial_function_total (fun t : T => (f t : real_norm_metric_space hNY))) y).

Theorem mk2_10_5_average_of_jointly_smooth_differential :
  is_measure mu -> mu setT=(1:R)%:E -> U x -> norm_domain_interior NX U x -> 0 <= C ->
  norm_class hNZ hNY A p 1%N -> compact S -> (S : set Z) `<=` A ->
  (forall h, NZ (J h)=NX h) ->
  measure_almost_everywhere mu [set t | S (centre t) /\ has_norm_differential NZ NY A p (centre t) (L t) /\
    forall h, DP t h = L t (J h)] ->
  (forall y, U y -> integral (fun t => P y t) (B y)) ->
  (forall h, integral (fun t => DP t h) (DB h)) ->
  (forall h, measure_almost_everywhere mu [set t | NY (DP t h) <= C*NX h]) ->
  has_norm_differential NX NY U B x DB.
Proof.
move=> measure_mu mass Ux interior C0 smooth compact_S inside J_norm point averaged differentiated bound.
apply: (@mk2_10_5_average_differential R X Y T NX NY hNY mu U x (fun y t => P y t) DP B DB C
  measure_mu mass Ux interior C0 averaged differentiated bound).
move=> e e0.
have [d [d0 remainder]] := @norm_first_taylor_compact_remainder R Z Y NZ NY hNZ hNY A (S : set Z) p
  smooth compact_S inside e e0.
exists d; split=> // h _ small.
apply: (@measure_almost_everywhere_mono R T mu measure_mu _ _ _ point)=> t [in_S [diff value]].
have h0 : J 0 = 0 := linear0 (hom_as_linear J).
have equal : x+h-x=h by rewrite [x+h]addrC addrK.
change (is_true (NY (P (x+h) t-P x t-DP t h) <= e*NX h)).
rewrite equal subrr h0 addr0 value.
by rewrite -(J_norm h); exact: (remainder (centre t) (J h) in_S ltac:(by rewrite J_norm) (L t) diff).
Qed.

End DecayJetJointRemainder.
