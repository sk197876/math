(** Menne (2013), Theorem 3.2, p. 722. Extend a negative-norm
    functional from the range of the test gradient by Hahn–Banach. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal.
From Federer Require Import Hom ExtendedSeminormUP ExtendedSeminormLaws
  PartialLinearMap ExtendedHahnBanach.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GradientFunctional.
Variables (R : realType) (D V : lmodType R).
Variables (gradient : Hom D V) (S : Hom D R^o).
Variable N : V -> \bar R.
Hypothesis hN : is_extended_seminorm N.
Variable b : R.

(** The graph on the range is single valued because the negative
    norm bounds each test evaluation by the seminorm of its gradient. *)
Theorem menne_3_2_extend_gradient_functional :
  0 <= b ->
  (forall theta, ((`|S theta|)%:E <= b%:E * N (gradient theta))%E) ->
  exists L : {linear V -> R^o},
    (forall theta, L (gradient theta) = S theta) /\
    (forall v, ((`|L v|)%:E <= b%:E * N v)%E).
Proof.
move=> hb hS.
pose P x := (b%:E * N x)%E.
have hB : (0 <= b%:E)%E by rewrite lee_fin.
have hP : is_extended_seminorm P.
  constructor.
  - move=> v; exact: mule_ge0 hB (extended_seminorm_nonnegative hN v).
  - move=> c v; rewrite /P (extended_seminorm_scale hN).
    by rewrite (muleCA b%:E).
  - move=> u v; rewrite /P -ge0_muleDr // ?extended_seminorm_nonnegative //.
    exact: (lee_wpmul2l hB (extended_seminorm_triangle hN u v)).
pose graph v a := exists theta : D, gradient theta = v /\ S theta = a.
have hGraph : linear_graph graph.
  split.
    by exists 0; rewrite !linear0.
  split.
  - move=> u v a c [f [<- <-]] [g [<- <-]].
    by exists (f+g); rewrite !linearD.
  split.
  - move=> t u a [f [<- <-]].
    by exists (t*:f); rewrite !linearZ.
  move=> v a c [f [hf <-]] [g [hg <-]].
  have hZero : gradient (f-g) = 0.
    have h := hom_linear gradient (-1) g f.
    by rewrite !scaleN1r [(-g+f)]addrC hf hg addNr in h.
  have h := hS (f-g).
  rewrite hZero (extended_seminorm_zero hN) mule0 lee_fin [S (f-g)]linearB normr_le0 in h.
  by apply/eqP; rewrite -subr_eq0.
have hDom v a : graph v a -> (a%:E <= P v)%E.
  move=> [f [<- <-]].
  apply: le_trans _ (hS f).
  by rewrite lee_fin ler_norm.
have [L [hL hBound]] := @extended_seminorm_hahn_banach R V P hP graph hGraph hDom.
exists L; split.
- by move=> theta; apply: hL; exists theta.
- exact: (@extended_dominated_functional_absolute_bound R V P hP L hBound).
Qed.
End GradientFunctional.
