(** Federer (1959), 4.18, p. 449. Reciprocal reach is the
    supremum of the normalised tangent-cone distances. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology lra ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric HilbertFormCompactness RealNormUP
  InnerNearestUP TangentConeUP TangentConeBasic WhitneyNearestCenters.
From Federer1959 Require Import ReachDefinition NearestPointDisplacements DistanceLipschitz.
From Federer1959 Require Import ReachSecantCriterion.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachSecantSupremum.
Variables (R : realType) (n : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation E := (inner_metric_space hP).
Local Notation D := (@federer1959_distance R n).
Local Notation reach := (@federer1959_reach R n).
Local Notation Tan A a := (norm_tangent_cone N A a).

Definition federer1959_positive_reciprocal (x : \bar R) : \bar R :=
  match x with
  | x%:E => if x == 0 then (+oo)%E else (x^-1)%:E
  | EPInf => 0%E
  | ENInf => 0%E
  end.

Local Lemma reciprocal_threshold (x : \bar R) (q : R) :
  (0<=x)%E -> 0<q ->
  ((federer1959_positive_reciprocal x<=q%:E)%E <-> ((q^-1)%:E<=x)%E).
Proof.
case: x=> [s| |] /=.
- rewrite lee_fin=> hs hq.
  case: (eqVneq s 0)=> [->|hs0].
  + by rewrite ?eqxx ?leye_eq /= ?lee_fin leNgt invr_gt0 hq.
  + have hsP : 0<s by rewrite lt_neqAle hs andbT eq_sym.
    by rewrite ?(negPf hs0) !lee_fin invf_ple ?posrE.
- move=> _ hq; by rewrite leey lee_fin ltW.
- by rewrite leeNy_eq.
Qed.

Local Lemma positive_bounds_separate (x y : \bar R) :
  (0<=x)%E -> (0<=y)%E ->
  (forall q : R, 0<q -> ((x<=q%:E)%E <-> (y<=q%:E)%E)) -> x=y.
Proof.
move=> hx hy h.
have hOne a b (ha : (0<=a)%E) (hb : (0<=b)%E) :
    (forall q : R, 0<q -> (a<=q%:E)%E -> (b<=q%:E)%E) -> (b<=a)%E.
  move=> ht.
  case: a ha ht=> [s| |].
  - rewrite lee_fin=> hs ht.
    case: (eqVneq s 0) hs ht=> [->|hs0] hs ht.
    + case: b hb ht=> [u| |]; last by rewrite leeNy_eq.
      * rewrite lee_fin=> hu huB.
        apply: contraT; rewrite -ltNge=> hU.
        have hP : 0<u/2 by rewrite divr_gt0 ?ltr0n.
        have hTop := huB _ hP (ltW (lte_tofin hP)).
        have hSmall : u/2<u by rewrite ltr_pdivrMr ?ltr0n //; lra.
        by move: hTop; rewrite lee_fin leNgt hSmall.
      * move=> _ huB; have hTop := huB 1 ltr01 (ltW (lte_tofin (@ltr01 R))).
        by move: hTop; rewrite leye_eq.
    + have hP : 0<s by rewrite lt_neqAle hs andbT eq_sym.
      exact: ht s hP (lexx _).
  - by move=> _ _; exact: leey.
  - by rewrite leeNy_eq.
apply/eqP; rewrite eq_le; apply/andP; split.
- exact (@hOne y x hy hx (fun q hq=> (h q hq).2)).
- exact (@hOne x y hx hy (fun q hq=> (h q hq).1)).
Qed.

Theorem federer1959_4_18_reach_reciprocal (A : set E) :
  closed A ->
  federer1959_positive_reciprocal (reach A) =
    ereal_sup (setU [set 0%E] [set p | exists a b, A a /\ A b /\ a<>b /\
      p = (2*fine (D (Tan A a) (b-a))/N (b-a)^+2)%:E]).
Proof.
move=> hc.
have hD0 (C : set E) x : (0<=D C x)%E.
  apply: le_ereal_inf_tmp=> _ [w _ <-].
  by rewrite lee_fin inner_norm_nonnegative.
have hR : (0<=reach A)%E.
  apply: federer1959_reach_lower=> x hx.
  by move: hx; rewrite ltNge hD0.
have hI : (0<=federer1959_positive_reciprocal (reach A))%E.
  case: (reach A) hR=> [s| |] /=; last by rewrite leeNy_eq.
  - rewrite lee_fin=> hs; case: ifP=> _; [exact: leey|by rewrite lee_fin invr_ge0].
  - by [].
pose Q := [set p | exists a b, A a /\ A b /\ a<>b /\
      p = (2*fine (D (Tan A a) (b-a))/N (b-a)^+2)%:E].
have hQ : (0<=ereal_sup (setU [set 0%E] Q))%E.
  apply: ereal_sup_ubound; by left.
have hT0 a (ha : A a) : Tan A a 0.
  move=> e he; exists a,1; rewrite subrr scale1r inner_norm0 subrr inner_norm0.
  exact (conj ha (conj ltr01 (conj he he))).
have hTan a (ha : A a) : closed (Tan A a : set E) /\ Tan A a !=set0.
  split; first exact: (@norm_tangent_cone_closed R _ N NX A a).
  exists (0:E); exact: hT0.
apply: (@positive_bounds_separate _ _ hI hQ)=> q hq.
rewrite (reciprocal_threshold hR hq).
have hQi : 0<q^-1 by rewrite invr_gt0.
have hLocal := @federer1959_4_18_reach_secant_criterion R n A (q^-1) hc hQi.
have hCompare a b (ha : A a) (hab : a<>b) :
    ((2*fine (D (Tan A a) (b-a))/N (b-a)^+2)%:E<=q%:E)%E <->
    (D (Tan A a) (b-a)<=(N (b-a)^+2/(2*q^-1))%:E)%E.
  have hb : b-a!=0 by rewrite subr_eq0; apply/eqP=> he; apply: hab.
  have hs : 0<N (b-a)^+2 by rewrite exprn_gt0 // lt_neqAle inner_norm_nonnegative andbT eq_sym inner_norm_eq0.
  have [hTC hTN] := hTan a ha.
  have hFin := federer1959_4_8_1_distance_finite hTC hTN (b-a).
  set d := fine _.
  rewrite -(fineK hFin) !lee_fin ler_pdivrMr // ler_pdivlMr ?mulr_gt0 ?ltr0n //.
  have he : d*(2*q^-1)=(2*d)*q^-1 by ring.
  by rewrite he ler_pdivrMr // [N (b-a)^+2*q]mulrC.
split.
- move=> h; have hAll := hLocal.1 h.
  apply: ge_ereal_sup=> _ [->|[a [b [ha [hb [hab ->]]]]]].
  + by rewrite lee_fin ltW.
  + exact: (hCompare a b ha hab).2 (hAll a b ha hb).
- move=> h; apply: hLocal.2=> a b ha hb.
  case: (pselect (a=b))=> [<-|hab].
  + rewrite subrr inner_norm0 expr0n // mul0r.
    have hB := @federer1959_distance_upper R n (Tan A a) 0 0 (hT0 a ha).
    by move: hB; rewrite subrr inner_norm0.
  + apply: (hCompare a b ha hab).1.
    apply: le_trans _ h; apply: ereal_sup_ubound; right.
    by exists a,b.
Qed.
End ReachSecantSupremum.
