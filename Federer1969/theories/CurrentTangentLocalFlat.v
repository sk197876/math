(** Federer (1969), 4.3.16, pp. 455–457. Local flat convergence
    is tested by the actual rectifiable residual and filling near
    each relatively compact open neighbourhood. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness CurrentSpaces CurrentBoundary CurrentMassSealed
  CurrentMassFiniteAlgebra CurrentSupportLinearUnion
  CurrentSupportExtensionality CurrentVariationSubadditive
  IntegralCurrentClassesUP IntegralCurrentUnionGroups TopologicalGroupUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentLocalFlat.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation M p := (@CurrentMass.value R h2 n p Full hFull).
Local Notation spt p := (@current_support R h2 n Full hFull p).
Local Notation Rect p := (@is_rectifiable_current R h2 n Full hFull p).
Local Notation bd := (@current_boundary R h2 n m Full hFull).

(** Source for [current_local_flat_near]: the original neighbourhood
    of zero indexed by W and delta in 4.3.16, pp. 455–456. *)
Definition current_local_flat_near (W : set XT) (delta : R) (T : C m) : Prop :=
  exists (A : C m) (B : C m.+1),
    Rect m A /\ Rect m.+1 B /\ (M m A + M m.+1 B < delta%:E)%E /\
    spt m (T - A - bd B) `<=` ~` W.

(** Source for [is_current_local_flat_limit_at_infinity]: convergence
    in the neighbourhoods of 4.3.16 as positive r tends to infinity,
    as used in 4.3.17. The positive-scale proof is retained. *)
Definition is_current_local_flat_limit_at_infinity
    (f : forall r : R, 0 < r -> C m) (T : C m) : Prop :=
  forall W : set XT, open W -> compact (closure W) ->
  forall delta : R, 0 < delta -> exists L : R, 0 < L /\
    forall r (hr : 0 < r), L <= r ->
      current_local_flat_near W delta (f r hr - T).

(** Source for [current_local_flat_near_rectifiable]: a small
    rectifiable representative in W is itself the residual
    in the original neighbourhood of 4.3.16, p. 455. *)
Lemma current_local_flat_near_rectifiable (W : set XT) (delta : R)
    (T A : C m) :
  Rect m A -> (M m A < delta%:E)%E -> spt m (T - A) `<=` ~` W ->
  current_local_flat_near W delta T.
Proof.
move=> hA hM hSupp.
exists A, (0 : C m.+1); split; first exact hA.
split.
- exact: (subgroup_unit (@rectifiable_current_union_subgroup R h2 n
    m.+1 Full hFull)).
split.
- by rewrite (@current_mass_zero R h2 n m.+1 Full hFull) adde0.
by rewrite linear0 subr0.
Qed.

(** Source for [current_local_flat_near_add]: two residuals and
    two fillings in the 4.3.16 neighbourhood add, using the
    mass triangle inequality of 4.1.7, p. 358. *)
Lemma current_local_flat_near_add (W : set XT) (delta eta : R) (T S : C m) :
  current_local_flat_near W delta T -> current_local_flat_near W eta S ->
  current_local_flat_near W (delta + eta) (T + S).
Proof.
move=> [A [B [hA [hB [hM hSupp]]]]] [D [E [hD [hE [hN hSupp']]]]].
exists (A + D), (B + E); split.
- exact: (subgroup_mul (@rectifiable_current_union_subgroup R h2 n
    m Full hFull)) hA hD.
split.
- exact: (subgroup_mul (@rectifiable_current_union_subgroup R h2 n
    m.+1 Full hFull)) hB hE.
split.
- have hR := @current_mass_subadditive R h2 n m Full hFull A D.
  have hF := @current_mass_subadditive R h2 n m.+1 Full hFull B E.
  apply: le_lt_trans (leeD hR hF) _.
  rewrite addeACA EFinD.
  exact: lteD hM hN.
have e : T + S - (A + D) - bd (B + E) =
    (T - A - bd B) + (S - D - bd E).
  have eBoundary : bd (B + E) = bd B + bd E :=
    linearD (hom_as_linear bd) B E.
  rewrite eBoundary !(opprD _ _).
  rewrite [T + S + (- A + - D)]addrACA.
  exact: (addrACA (T - A) (S - D) (- bd B) (- bd E)).
rewrite e.
have hUnion := @current_support_linear_union R h2 n m Full hFull 1
  (T - A - bd B) (S - D - bd E).
rewrite scale1r in hUnion.
by move=> x hx; case: (hUnion x hx); [exact: hSupp x|exact: hSupp' x].
Qed.

(** Source for [current_local_flat_near_replace]: the germ
    support condition in 4.3.16 is unchanged by a difference
    supported outside the original open W. *)
Lemma current_local_flat_near_replace (W : set XT) (delta : R) (T S : C m) :
  spt m (T - S) `<=` ~` W -> current_local_flat_near W delta S ->
  current_local_flat_near W delta T.
Proof.
move=> hOff [A [B [hA [hB [hM hSupp]]]]].
exists A, B; do 3! split=> //.
have e : T - A - bd B = (T - S) + (S - A - bd B).
  by rewrite !addrA subrK.
rewrite e.
have hUnion := @current_support_linear_union R h2 n m Full hFull 1
  (T - S) (S - A - bd B).
rewrite scale1r in hUnion.
by move=> x hx; case: (hUnion x hx); [exact: hOff x|exact: hSupp x].
Qed.
(** Source for [current_local_flat_limit_add]: addition is
    continuous for the original local flat neighbourhoods in
    Federer 4.3.16, pp. 455–456. *)
Lemma current_local_flat_limit_add
    (f g : forall r : R, 0 < r -> C m) (T S : C m) :
  is_current_local_flat_limit_at_infinity f T ->
  is_current_local_flat_limit_at_infinity g S ->
  is_current_local_flat_limit_at_infinity
    (fun r hr => f r hr + g r hr) (T + S).
Proof.
move=> hF hG W hW hC delta hd.
have hd2 : 0 < delta / 2 by rewrite divr_gt0 ?ltr0n.
have [L [hL hLF]] := hF W hW hC (delta / 2) hd2.
have [K [hK hKG]] := hG W hW hC (delta / 2) hd2.
exists (Num.max L K); split; first by rewrite lt_max hL.
move=> r hr; rewrite ge_max => /andP [hrL hrK].
have hSum := current_local_flat_near_add (hLF r hr hrL) (hKG r hr hrK).
by rewrite -splitr -addrACA -opprD in hSum.
Qed.

(** Source for [current_local_flat_limit_eventual_germ]: the
    local flat limit of 4.3.16, pp. 455–456, depends only on the
    eventual original current germs on each fixed test region. *)
Lemma current_local_flat_limit_eventual_germ
    (f g : forall r : R, 0 < r -> C m) (T : C m) :
  (forall W : set XT, open W -> compact (closure W) ->
    exists L : R, 0 < L /\ forall r (hr : 0 < r), L <= r ->
      spt m (f r hr - g r hr) `<=` ~` W) ->
  is_current_local_flat_limit_at_infinity g T ->
  is_current_local_flat_limit_at_infinity f T.
Proof.
move=> hGerm hG W hW hC delta hd.
have [L [hL hLF]] := hGerm W hW hC.
have [K [hK hKG]] := hG W hW hC delta hd.
exists (Num.max L K); split; first by rewrite lt_max hL.
move=> r hr; rewrite ge_max => /andP [hrL hrK].
apply: current_local_flat_near_replace (hKG r hr hrK).
by rewrite opprB [f r hr - T + (T - g r hr)]addrA subrK;
  exact: hLF r hr hrL.
Qed.
End CurrentTangentLocalFlat.
