(** Federer (1969), 4.2.29, p. 435. Removing the closures
    of the other blocks gives an open set on which the
    current has precisely one block coefficient. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals topology.
From Federer Require Import Hom Bilinear GrassmannAbbreviations
  EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm HilbertFormCompactness NormDifferentialUP
  CurrentSpaces CurrentOpenRestriction CurrentOpenRestrictionLocality
  CurrentSupportGeometry CurrentSupportAgreement NormBoundedLinearTopology.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BlockSeparation.
Variables (X : topologicalType) (I : finType).
Variable B : I -> set X.

(** Source for [block_separation_open]: the original patch excluding other
  block closures, supporting
    Federer 4.2.29, pp. 434–435. *)
Definition block_separation_open (V : set X) (i : I) :=
  V `\` (\bigcup_(j in [set j | j != i]) @closure X (B j)).

(** Source for [block_separation_open_is_open]: the open
    patch excluding all other block closures in the local
    coefficient assertion of Federer 4.2.29, p. 435. *)
Lemma block_separation_open_is_open V i :
  open V -> open (block_separation_open V i).
Proof.
move=> hV; rewrite /block_separation_open.
apply: openI hV _; apply: closed_openC.
apply: (@closed_bigcup X I [set j : I | j != i]
  (fun j => @closure X (B j)) (@finite_finset I [set j : I | j != i])).
by move=> j _; exact: closed_closure.
Qed.

(** Source for [block_separation_open_excludes]: the other
    blocks have no point of their closure in the chosen
    open patch of Federer 4.2.29, p. 435. *)
Lemma block_separation_open_excludes V i j : i <> j ->
  block_separation_open V i `&` @closure X (B j) `<=` set0.
Proof.
move=> hne x [hxV hj]; apply: hxV.2.
exists j; last exact hj.
by apply/eqP=> e; exact: hne (esym e).
Qed.

(** Source for [block_separation_open_carries]: the chosen
    carrier lies in its patch outside the given exceptional
    frontier set in Federer 4.2.29, p. 435. *)
Lemma block_separation_open_carries (V E : set X) i :
  B i `<=` V -> (forall j, i <> j -> B i `&` @closure X (B j) `<=` E) ->
  B i `\` E `<=` block_separation_open V i.
Proof.
move=> hV hE x [hxB hxE]; split; first exact: hV x hxB.
move=> [j /eqP hji hj].
have hij : i <> j by move=> e; exact: hji (esym e).
exact: hxE (hE j hij x (conj hxB hj)).
Qed.
End BlockSeparation.

Section CurrentBlockLocalRestriction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n p : nat.
Local Notation X := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hB).
Local Notation hNX := (inner_norm_real_norm hB).
Local Notation XT := (real_norm_metric_space hNX).
Variables W V : set X.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Hypothesis hV : @open XT V.
Hypothesis hVW : V `<=` W.

(** Source for [current_block_open_interior]: view the open
    patches in Federer 4.2.29, p. 435 as normed open current
    domains using their actual Euclidean topology. *)
Definition current_block_open_interior x (hx : V x) :
    norm_domain_interior NX V x :=
  (@norm_domain_interior_neighbourhood R X NX hNX V x).2
  (open_nbhs_nbhs (conj hV hx)).

Local Notation C := (@current_space R h2 n W hW p).
Local Notation spt := (@current_support R h2 n W hW p).
Local Notation restrict := (@current_open_restriction R h2 n p V W
  current_block_open_interior hW hVW).

(** Source for [current_open_restriction_support_annihilation]:
    restriction of the original current to a patch missing its
    support is zero, as used in Federer 4.2.29, p. 435. *)
Lemma current_open_restriction_support_annihilation (T : C) :
  spt T `&` V `<=` set0 -> restrict T = 0.
Proof.
move=> hS.
apply: (@current_open_restriction_annihilation R h2 n p V W
  current_block_open_interior hW hVW T V (@subset_refl X V)).
split; first exact hV.
move=> phi hPhi.
apply: (@current_test_disjoint_support_zero R h2 n p W hW T phi).
by move=> x hx hX; exact: hS x (conj hx (@hPhi x hX)).
Qed.

(** Source for [current_single_block_local_restriction]:
    the coefficient of an individual block in the local sum
    of Federer 4.2.29, p. 435 on a patch missing the others. *)
Theorem current_single_block_local_restriction (I : finType)
    (T : C) (P : I -> C) (c : I -> R) (i : I) :
  spt (T - \sum_j c j *: P j) `&` V `<=` set0 ->
  (forall j, i <> j -> spt (P j) `&` V `<=` set0) ->
  restrict T = c i *: restrict (P i).
Proof.
move=> hSum hOther.
have h := current_open_restriction_support_annihilation hSum.
have e : restrict T = restrict (\sum_j c j *: P j).
  rewrite (linearB restrict) in h.
  by move/eqP: h; rewrite subr_eq0=> /eqP.
rewrite e linear_sum (bigD1 i) //= (linZ (hom_linear restrict)).
have hZero : (\sum_(j | j != i) restrict (c j *: P j)) = 0.
  apply: big1=> j /eqP hji.
  have hij : i <> j by move=> e'; exact: hji (esym e').
  by rewrite (linZ (hom_linear restrict))
    (current_open_restriction_support_annihilation (hOther j hij)) scaler0.
by rewrite hZero addr0.
Qed.
End CurrentBlockLocalRestriction.
