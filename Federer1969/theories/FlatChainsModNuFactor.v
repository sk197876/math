(** Federer (1969), 4.2.26, p. 424: the factor group of an additive
    group by the null space of a pseudodistance.  Federer forms
    "the factorgroup F^nu_(m,K)(U) = F_(m,K)(U)/[F_(m,K)(U) cap
    {T: F^nu_K(T) = 0}]" and notes that "the above pseudometric induces
    a metric, also denoted F^nu_K, on the factorgroup".  This file
    supplies the construction for an arbitrary additive group G and an
    arbitrary even, subadditive, nonnegative size s on G with s 0 = 0:
    the null set of s is a subgroup, the factor group is a quotient
    type with an additive projection, s descends to an additive size on
    the factor group, and the induced metric space is complete whenever
    every s-Cauchy sequence in G has an s-limit in G. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology generic_quotient.
From Federer Require Import TopologicalGroupUP AdditiveSizeMetric
  CompleteMetricUP MetricSequentialCompleteness.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope quotient_scope.

(** Source for [is_pseudo_size]: Federer 4.2.26, pp. 423-424, the
    properties of F^nu_K used to form the factor group: "F^nu_K(T_1 +
    T_2) <= F^nu_K(T_1) + F^nu_K(T_2)" and "we define the F^nu_K
    pseudodistance between T_1 and T_2 as F^nu_K(T_1 - T_2)".
    Definition of the abstract laws: zero, nonnegativity, evenness and
    subadditivity, without definiteness. *)
Record is_pseudo_size (R:realType) (G:zmodType) (s:G->R):Prop:={
  (** Source: F^nu_K(0) = 0, Federer 4.2.26, p. 423. *)
  pseudo_size_zero:s 0=0;
  (** Source: an infimum of masses is nonnegative, p. 423. *)
  pseudo_size_nonnegative:forall x,0<=s x;
  (** Source: the pseudodistance is symmetric, p. 423. *)
  pseudo_size_opposite:forall x,s (-x)=s x;
  (** Source: the displayed subadditivity, Federer 4.2.26, p. 423. *)
  pseudo_size_triangle:forall x y,s (x+y)<=s x+s y
}.

Section PseudoSizeFactor.
Variable R:realType.
Variable G:zmodType.
Variable s:G->R.
Hypothesis hs:is_pseudo_size s.

(** Source for [pseudo_size_null]: Federer 4.2.26, p. 424, the
    subgroup "F_(m,K)(U) cap {T: F^nu_K(T) = 0}" in the abstract
    setting.  Definition. *)
Definition pseudo_size_null:set G:=[set x | s x=0].

(** Source for [pseudo_size_null_subgroup]: Federer 4.2.26, p. 424,
    "is an additive subgroup of F_(m,K)(U)".  Supporting lemma in the
    abstract setting. *)
Lemma pseudo_size_null_subgroup:
  is_subgroup (fun x y:G=>x+y) (fun x=>-x) 0 pseudo_size_null.
Proof.
constructor; rewrite /pseudo_size_null /=.
- exact: pseudo_size_zero hs.
- move=> x y hx hy; apply/eqP; rewrite eq_le pseudo_size_nonnegative //.
  by rewrite andbT; have := pseudo_size_triangle hs x y; rewrite hx hy addr0.
- by move=> x hx; rewrite (pseudo_size_opposite hs).
Qed.

(** Source for [pseudo_size_null_shift]: Federer 4.2.26, p. 424: the
    pseudodistance "induces a metric ... on the factorgroup"; the size
    is constant on cosets.  Supporting lemma. *)
Lemma pseudo_size_null_shift x y:s (x-y)=0->s x=s y.
Proof.
move=> h; apply/eqP; rewrite eq_le; apply/andP; split.
  by have := pseudo_size_triangle hs (x-y) y; rewrite subrK h add0r.
have := pseudo_size_triangle hs (-(x-y)) x.
by rewrite (pseudo_size_opposite hs) h add0r opprB subrK.
Qed.

(** Source for [pseudo_size_rel]: Federer 4.2.26, p. 424, the cosets
    of the factor group; T_1 and T_2 represent the same coset if and
    only if F^nu_K(T_1 - T_2) = 0.  Definition. *)
Definition pseudo_size_rel (x y:G):bool:=`[< s (x-y)=0 >].

(** Source for [pseudo_size_rel_refl]: Federer 4.2.26, p. 424,
    supporting lemma for the cosets. *)
Lemma pseudo_size_rel_refl:reflexive pseudo_size_rel.
Proof. by move=> x; apply/asboolP; rewrite subrr pseudo_size_zero. Qed.

(** Source for [pseudo_size_rel_sym]: Federer 4.2.26, p. 424,
    supporting lemma for the cosets. *)
Lemma pseudo_size_rel_sym:symmetric pseudo_size_rel.
Proof.
move=> x y; apply/idP/idP=> /asboolP h; apply/asboolP;
  by rewrite -opprB (pseudo_size_opposite hs).
Qed.

(** Source for [pseudo_size_rel_trans]: Federer 4.2.26, p. 424,
    supporting lemma for the cosets. *)
Lemma pseudo_size_rel_trans:transitive pseudo_size_rel.
Proof.
move=> y x z /asboolP hxy /asboolP hyz; apply/asboolP.
have := (subgroup_mul pseudo_size_null_subgroup) _ _ hxy hyz.
by rewrite /pseudo_size_null /= addrA subrK.
Qed.

(** Source for [pseudo_size_equiv]: Federer 4.2.26, p. 424, the coset
    relation as an equivalence.  Supporting declaration. *)
Canonical pseudo_size_equiv:=EquivRel pseudo_size_rel
  pseudo_size_rel_refl pseudo_size_rel_sym pseudo_size_rel_trans.

(** Source for [pseudo_size_factor_group]: Federer 4.2.26, p. 424,
    "the factorgroup F_(m,K)(U)/[F_(m,K)(U) cap {T: F^nu_K(T) = 0}]",
    in the abstract setting.  Definition as a quotient type. *)
Definition pseudo_size_factor_group:={eq_quot pseudo_size_rel}.
HB.instance Definition _:=Choice.copy pseudo_size_factor_group
  {eq_quot pseudo_size_rel}.

Local Notation Q:=pseudo_size_factor_group.

(** Source for [pseudo_size_class]: Federer 4.2.26, p. 426, "(T)^nu_K
    ... be the cosets of T", in the abstract setting.  Definition. *)
Definition pseudo_size_class (x:G):Q:=\pi_Q x.

(** Source for [pseudo_size_class_eq]: Federer 4.2.26, p. 424: two
    members have the same coset if and only if their pseudodistance
    vanishes.  Supporting lemma. *)
Lemma pseudo_size_class_eq x y:
  pseudo_size_class x=pseudo_size_class y<->s (x-y)=0.
Proof.
split=> h; first by apply/asboolP; apply/(eqmodP pseudo_size_equiv).
by apply/(eqmodP pseudo_size_equiv)/asboolP.
Qed.

(** Source for [pseudo_size_class_repr]: Federer 4.2.26, p. 424, every
    coset has a representative.  Supporting lemma. *)
Lemma pseudo_size_class_repr (q:Q):pseudo_size_class (repr q)=q.
Proof. exact: reprK. Qed.

(** Source for [pseudo_size_class_add]: Federer 4.2.26, p. 424, the
    group law of the factor group is well defined.  Supporting lemma. *)
Lemma pseudo_size_class_add x y x' y':
  pseudo_size_class x=pseudo_size_class x'->
  pseudo_size_class y=pseudo_size_class y'->
  pseudo_size_class (x+y)=pseudo_size_class (x'+y').
Proof.
move/pseudo_size_class_eq=> hx /pseudo_size_class_eq hy.
apply/pseudo_size_class_eq; rewrite opprD addrACA.
exact: (subgroup_mul pseudo_size_null_subgroup) _ _ hx hy.
Qed.

(** Source for [pseudo_size_class_opp]: Federer 4.2.26, p. 424, the
    inverse of the factor group is well defined.  Supporting lemma. *)
Lemma pseudo_size_class_opp x y:
  pseudo_size_class x=pseudo_size_class y->
  pseudo_size_class (-x)=pseudo_size_class (-y).
Proof.
move/pseudo_size_class_eq=> h; apply/pseudo_size_class_eq.
by rewrite -opprD (pseudo_size_opposite hs).
Qed.

(** Source for [pseudo_size_factor_add]: Federer 4.2.26, p. 424, the
    addition of cosets.  Definition. *)
Definition pseudo_size_factor_add (p q:Q):Q:=
  pseudo_size_class (repr p+repr q).

(** Source for [pseudo_size_factor_opp]: Federer 4.2.26, p. 424, the
    inverse of a coset.  Definition. *)
Definition pseudo_size_factor_opp (q:Q):Q:=pseudo_size_class (-repr q).

(** Source for [pseudo_size_factor_addE]: Federer 4.2.26, p. 424,
    cosets add by their representatives.  Supporting lemma. *)
Lemma pseudo_size_factor_addE x y:
  pseudo_size_factor_add (pseudo_size_class x) (pseudo_size_class y)=
  pseudo_size_class (x+y).
Proof. by apply: pseudo_size_class_add; exact: pseudo_size_class_repr. Qed.

(** Source for [pseudo_size_factor_oppE]: Federer 4.2.26, p. 424,
    inverses of cosets by representatives.  Supporting lemma. *)
Lemma pseudo_size_factor_oppE x:
  pseudo_size_factor_opp (pseudo_size_class x)=pseudo_size_class (-x).
Proof. by apply: pseudo_size_class_opp; exact: pseudo_size_class_repr. Qed.

(** Source for [pseudo_size_factor_addA]: Federer 4.2.26, p. 424, the
    factor group law is associative.  Supporting lemma. *)
Lemma pseudo_size_factor_addA:associative pseudo_size_factor_add.
Proof.
move=> x y z; rewrite -[x]pseudo_size_class_repr
  -[y]pseudo_size_class_repr -[z]pseudo_size_class_repr.
by rewrite !pseudo_size_factor_addE addrA.
Qed.

(** Source for [pseudo_size_factor_addC]: Federer 4.2.26, p. 424, the
    factor group law is commutative.  Supporting lemma. *)
Lemma pseudo_size_factor_addC:commutative pseudo_size_factor_add.
Proof. by move=> x y; rewrite /pseudo_size_factor_add addrC. Qed.

(** Source for [pseudo_size_factor_add0]: Federer 4.2.26, p. 424, the
    coset of 0 is neutral.  Supporting lemma. *)
Lemma pseudo_size_factor_add0:
  left_id (pseudo_size_class 0) pseudo_size_factor_add.
Proof.
move=> x; rewrite -[x]pseudo_size_class_repr.
by rewrite pseudo_size_factor_addE add0r.
Qed.

(** Source for [pseudo_size_factor_addN]: Federer 4.2.26, p. 424,
    cosets have inverses.  Supporting lemma. *)
Lemma pseudo_size_factor_addN:
  left_inverse (pseudo_size_class 0) pseudo_size_factor_opp
    pseudo_size_factor_add.
Proof.
move=> x; rewrite -[x]pseudo_size_class_repr.
by rewrite pseudo_size_factor_oppE pseudo_size_factor_addE addNr.
Qed.

HB.instance Definition _:=GRing.isZmodule.Build Q
  pseudo_size_factor_addA pseudo_size_factor_addC pseudo_size_factor_add0
  pseudo_size_factor_addN.

(** Source for [pseudo_size_class_is_additive]: Federer 4.2.26, p. 424,
    the passage to cosets is an additive homomorphism.  Supporting
    lemma. *)
Lemma pseudo_size_class_is_additive x y:
  pseudo_size_class (x-y)=pseudo_size_class x-pseudo_size_class y.
Proof.
change (pseudo_size_class (x-y)=pseudo_size_factor_add (pseudo_size_class x)
  (pseudo_size_factor_opp (pseudo_size_class y))).
by rewrite pseudo_size_factor_oppE pseudo_size_factor_addE.
Qed.

HB.instance Definition _:=GRing.isZmodMorphism.Build G Q pseudo_size_class
  pseudo_size_class_is_additive.

(** Source for [pseudo_size_factor_size]: Federer 4.2.26, p. 424, "the
    above pseudometric induces a metric, also denoted F^nu_K, on the
    factorgroup"; the size of a coset.  Definition. *)
Definition pseudo_size_factor_size (q:Q):R:=s (repr q).

(** Source for [pseudo_size_factor_sizeE]: Federer 4.2.26, p. 424, the
    size of a coset is the size of any representative.  Supporting
    lemma. *)
Lemma pseudo_size_factor_sizeE x:
  pseudo_size_factor_size (pseudo_size_class x)=s x.
Proof.
apply: pseudo_size_null_shift; apply/pseudo_size_class_eq.
by rewrite pseudo_size_class_repr.
Qed.

(** Source for [pseudo_size_factor_size_is_additive_size]: Federer
    4.2.26, p. 424, the induced F^nu_K is a metric on the factor group:
    it is a definite additive size.  Supporting lemma. *)
Lemma pseudo_size_factor_size_is_additive_size:
  is_additive_size pseudo_size_factor_size.
Proof.
have hE:=pseudo_size_factor_sizeE.
constructor.
- by rewrite -(raddf0 pseudo_size_class) hE pseudo_size_zero.
- by move=> q; exact: (pseudo_size_nonnegative hs).
- move=> q; rewrite -[q]pseudo_size_class_repr -raddfN !hE.
  exact: (pseudo_size_opposite hs).
- move=> p q; rewrite -[p]pseudo_size_class_repr -[q]pseudo_size_class_repr.
  rewrite -raddfD !hE; exact: pseudo_size_triangle.
- move=> q h; rewrite -[q]pseudo_size_class_repr -(raddf0 pseudo_size_class).
  by apply/pseudo_size_class_eq; rewrite subr0.
Qed.

(** Source for [pseudo_size_factor_metric]: Federer 4.2.26, p. 424, the
    factor group with the induced metric F^nu_K.  Definition. *)
Definition pseudo_size_factor_metric:metricType R:=
  additive_size_metric_space pseudo_size_factor_size_is_additive_size.

(** Source for [pseudo_size_factor_distanceE]: Federer 4.2.26, p. 424,
    the distance of two cosets is the pseudodistance of
    representatives.  Supporting lemma. *)
Lemma pseudo_size_factor_distanceE x y:
  @mdist R pseudo_size_factor_metric (pseudo_size_class x)
    (pseudo_size_class y)=s (x-y).
Proof.
rewrite additive_size_metric_distanceE -raddfB.
exact: pseudo_size_factor_sizeE.
Qed.

(** Source for [pseudo_size_factor_complete]: Federer 4.2.26, p. 424,
    "F^nu_(m,K)(U) is F^nu_K complete": the factor metric is complete
    as soon as every s-Cauchy sequence in G has an s-limit in G.
    Supporting lemma; the hypothesis is proved for F^nu_K by "reasoning
    as in 4.1.24". *)
Lemma pseudo_size_factor_complete:
  (forall u:nat->G,
    (forall e:R,0<e->exists N,forall i j,
      (N<=i)%N->(N<=j)%N->s (u i-u j)<e)->
    exists x:G,forall e:R,0<e->exists N,forall i,
      (N<=i)%N->s (x-u i)<e)->
  is_complete_metric_space pseudo_size_factor_metric.
Proof.
move=> hSeq; apply: metric_sequentially_complete_is_complete=> u hCauchy.
pose v:=fun i=>repr (u i).
have hv i:pseudo_size_class (v i)=u i by exact: pseudo_size_class_repr.
case: (hSeq v)=> [e he|x hx].
  have[N hN]:=hCauchy e he; exists N=> i j hi hj.
  by have:=hN i j hi hj; rewrite -(hv i) -(hv j) pseudo_size_factor_distanceE.
exists (pseudo_size_class x)=> e he; have[N hN]:=hx e he; exists N=> i hi.
by rewrite -(hv i) pseudo_size_factor_distanceE; exact: hN.
Qed.

End PseudoSizeFactor.

Section PseudoSizeFactorMap.
Variable R:realType.
Variables G1 G2:zmodType.
Variables (s1:G1->R) (s2:G2->R).
Hypotheses (hs1:is_pseudo_size s1) (hs2:is_pseudo_size s2).
Variable g:{additive G1->G2}.
Variable c:R.
Hypothesis hc:0<=c.
Hypothesis hg:forall x,s2 (g x)<=c*s1 x.

(** Source for [pseudo_size_factor_map]: Federer 4.2.26, p. 424,
    "therefore f_# and boundary induce continuous homomorphisms" of the
    factor groups; the abstract induced map.  Definition. *)
Definition pseudo_size_factor_map (q:pseudo_size_factor_group hs1):
  pseudo_size_factor_group hs2:=pseudo_size_class hs2 (g (repr q)).

(** Source for [pseudo_size_factor_mapE]: Federer 4.2.26, p. 424, the
    induced map sends the coset of x to the coset of g x.  Supporting
    lemma. *)
Lemma pseudo_size_factor_mapE x:
  pseudo_size_factor_map (pseudo_size_class hs1 x)=
  pseudo_size_class hs2 (g x).
Proof.
apply/(pseudo_size_class_eq hs2); rewrite -raddfB.
have h0:s1 (repr (pseudo_size_class hs1 x)-x)=0.
  by apply/(pseudo_size_class_eq hs1); rewrite pseudo_size_class_repr.
apply/eqP; rewrite eq_le pseudo_size_nonnegative // andbT.
by apply: le_trans (hg _) _; rewrite h0 mulr0.
Qed.

(** Source for [pseudo_size_factor_map_additive]: Federer 4.2.26,
    p. 424, the induced map is a homomorphism.  Supporting lemma. *)
Lemma pseudo_size_factor_map_additive p q:
  pseudo_size_factor_map (p-q)=
  pseudo_size_factor_map p-pseudo_size_factor_map q.
Proof.
rewrite -[p]pseudo_size_class_repr -[q]pseudo_size_class_repr.
by rewrite -raddfB !pseudo_size_factor_mapE !raddfB.
Qed.

(** Source for [pseudo_size_factor_map_lipschitz]: Federer 4.2.26,
    p. 424, the induced homomorphism is continuous, with the same
    constant c as the estimate s2(g x) <= c s1(x).  Supporting lemma. *)
Lemma pseudo_size_factor_map_lipschitz p q:
  @mdist R (pseudo_size_factor_metric hs2) (pseudo_size_factor_map p)
    (pseudo_size_factor_map q)<=
  c*@mdist R (pseudo_size_factor_metric hs1) p q.
Proof.
rewrite -[p]pseudo_size_class_repr -[q]pseudo_size_class_repr.
rewrite !pseudo_size_factor_mapE !pseudo_size_factor_distanceE -raddfB.
exact: hg.
Qed.

End PseudoSizeFactorMap.
