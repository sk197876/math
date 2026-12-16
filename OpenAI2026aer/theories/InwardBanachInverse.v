(** OpenAI (2026), Proposition 7.4. A local inverse with differential the identity. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormMetric CompleteMetricUP
  NormDifferentialUP NormClassOneUP NormRegularity NormRegularityOperations
  NormClassOneRestriction NormOpenDomainLaws NormDifferentialLocal NormDifferentialDirectional
  NormDiffeomorphismUP NormLocalDiffeomorphism NormDifferentialInverseIdentities
  NearIdentityNormBall.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardBanachInverse.
Variables (R : realType) (X : lmodType R) (N : X -> R) (gx : is_real_norm N).
Hypothesis full : is_complete_metric_space (real_norm_metric_space gx).
Local Notation Id := (hom_of_linear (linear_id X)).
Local Notation ball r := [set x | N x < r].
Local Notation half := (1/2:R).


(** Source for [aer_inward_linear_inverse]: blueprint ce:weights.
    Apply the contraction argument of Federer (1969), 3.1.1,
    p. 210, on a ball chosen separately for each right hand side. *)
Lemma aer_inward_linear_inverse (L : Hom X X) :
  (forall v, N (L v-v) <= half*N v) ->
  exists J : Hom X X, [ /\ norm_bounded_linear N N J, cancel L J & cancel J L ].
Proof.
move=> near.
have range : 0 < half < 1 by apply/andP; split; lra.
have step x z : N ((L x-x)-(L z-z)) <= half*N (x-z).
  have same : L (x-z)-(x-z) = (L x-x)-(L z-z).
    rewrite (linB (hom_linear _)) !opprB.
    by rewrite [z-x]addrC addrACA [z-L z]addrC.
  by rewrite -same.
have inj : injective L.
  move=> x z; exact (@near_identity_norm_injective R X N gx L setT half
    (andP range).2 (fun a b _ _ => step a b) x z I I).
have onto y : exists x, L x = y.
  pose r := 2*(N y+1).
  have nn := real_seminorm_nonnegative gx.1 y.
  have rp : 0 < r by rewrite /r; lra.
  have small : N y <= (1-half)*r by rewrite /r; lra.
  have [x [_ same]] := @near_identity_norm_ball_surjective R X N gx full L half r
    (lin0 (hom_linear L)) range rp (fun a b _ _ => step a b) y small.
  by exists x.
have [J same] := choice onto.
have lin : linear J.
  by move=> a x y; apply: inj; rewrite (hom_linear L) !same.
exists (@HomMap R X X J (introT (asboolP _) lin)).
split; last exact same.
- exists 2; split; first exact (ler0n R 2).
  move=> y; change (is_true (N (J y) <= 2*N y)).
  have le := @near_identity_norm_lower_bound R X N gx L setT half
    (fun a b _ _ => step a b) (J y) 0 I I.
  rewrite same (lin0 (hom_linear L)) !subr0 in le.
  by lra.
move=> x; exact (inj _ _ (same (L x))).
Qed.

Variables (A : set X) (f : X -> X) (j : nat).
Hypotheses (jp : (0 < j)%N) (cf : norm_class gx gx A f j) (zero : A 0)
  (at0 : f 0 = 0) (df : has_norm_differential N N A f 0 Id).

(** Source for [aer_inward_banach_inverse]: blueprint ce:weights.
    Continuity of the differential gives a ball on which all
    the differentials are invertible. Apply the local inverse
    theorem on that ball. *)
Theorem aer_inward_banach_inverse :
  exists (r : R) g, [ /\ 0 < r, ball r `<=` A, g 0 = 0,
    is_norm_diffeomorphism gx gx (ball r) (f @` ball r) f g j &
    has_norm_differential N N (f @` ball r) g 0 Id ].
Proof.
have [D field] := (@norm_class_firstP R X X N N gx gx A f).1 (norm_class_lower jp cf).
have init := norm_differential_unique gx gx (norm_class_one_differential field zero) df.
have [d [dp near]] := norm_class_one_continuity field zero (divr_gt0 ltr01 (ltr0n R 2)).
have [e [ep inside]] := norm_differential_interior df.
pose b := Num.min d e.
have bp : 0 < b by rewrite /b lt_min dp ep.
have sub : ball b `<=` A.
  move=> x hx.
  have be : b <= e by rewrite /b ge_min lexx orbT.
  have low := lt_le_trans hx be.
  by have := inside _ low; rewrite add0r.
have inv x (hx : ball b x) : exists J : Hom X X,
    [ /\ norm_bounded_linear N N J, cancel (D x) J & cancel J (D x) ].
  have bd : b <= d by rewrite /b ge_min lexx.
  have low := lt_le_trans hx bd.
  have ax : A (0+x) by rewrite add0r; exact (sub _ hx).
  apply: aer_inward_linear_inverse=> v.
  by have := near _ ax low v; rewrite add0r init (linB (hom_eval_linear _)) hom_of_linearE.
have choose x : exists F : Hom X X, ball b x ->
    [ /\ norm_bounded_linear N N F, cancel (D x) F & cancel F (D x) ].
  case: (pselect (ball b x))=> hx; last by exists 0=> /hx.
  have [J ok] := inv x hx; by exists J.
have [E laws] := choice choose.
have op x (hx : ball b x) : norm_domain_interior N (ball b) x.
  have h := @norm_open_ball_domain_interior R X N gx 0 b x (ltac:(by rewrite subr0)).
  have eqn : (fun y => is_true (N (y-0) < b)) = ball b by apply: funext=> y; rewrite subr0.
  by rewrite eqn in h.
have ob : ball b 0 by rewrite /= (real_seminorm_zero gx.1).
have smooth := norm_class_open_restriction sub op cf.
have deriv := norm_class_one_field_open_restriction sub op field.
have bounded x (hx : ball b x) : norm_bounded_linear N N (E x) by have [ok _ _] := laws x hx.
have left x (hx : ball b x) : cancel (D x) (E x) by have [_ ok _] := laws x hx.
have right x (hx : ball b x) : cancel (E x) (D x) by have [_ _ ok] := laws x hx.
have [r [rp [subset [g dif]]]] := @norm_local_diffeomorphism_from_inverse_field
  R X N gx full (ball b) f D E 0 j smooth deriv ob bounded left right.
have sets : (fun x => is_true (N (x-0) < r)) = ball r by apply: funext=> x; rewrite subr0.
rewrite sets in dif.
have incl : ball r `<=` A.
  by move=> x hx; apply: sub; apply: subset; rewrite subr0.
have hit : ball r 0 by rewrite /= (real_seminorm_zero gx.1).
have val := norm_diffeomorphism_left_inverse dif hit; rewrite at0 in val.
exists r,g; split=> //.
have image := norm_diffeomorphism_maps dif hit.
have [G dg] := (@norm_class_firstP R X X N N gx gx _ g).1
  (norm_class_lower jp (norm_diffeomorphism_inverse_class dif)).
have d0 := norm_class_one_differential dg image.
have dom := (norm_class_continuous (norm_diffeomorphism_forward_class dif) hit).1.
have eqn := @norm_differentials_left_inverse R X X N N gx gx (ball r) (f @` ball r)
  f g 0 Id (G (f 0)) (fun _ hx => norm_diffeomorphism_maps dif hx)
  (fun _ hx => norm_diffeomorphism_left_inverse dif hx)
  (norm_differential_restrict incl dom df) d0.
have same : G (f 0) = Id.
  apply: hom_ext=> v.
  exact (congr1 (fun L : Hom X X => L v) eqn).
by rewrite same at0 in d0.
Qed.
End InwardBanachInverse.
