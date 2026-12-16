(** Menne (2010), proof of Lemma 3.11, p. 384. Apply the same
    similarity to the centre, its offset, and the varifold.
    The strict cone condition is homogeneous of degree one,
    and the weight changes by the dimensional power of the scale. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MetricClosedBalls MeasureScaleIntegral MeasurePushforward.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifoldSimilarity
  AllardVarifoldBlowup.
From Menne2010 Require Import MultilayerStatements.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerOffsetSimilarity.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k).
Variables (T : projection_grassmann R n k) (s c : R) (a : X).
Local Notation P := (set_val T : Hom E E).
Local Notation C := (@menne_cone_part R k l T s).
Local Notation f := (@allard_similarity R n c a).
Local Notation g := (@allard_similarity_inverse R n c a).
Hypothesis c0 : 0 < c.

Lemma menne_3_11_cone_similarity_preimage (x z : X) (t : R) :
  f @^-1` C (f x) (f z) (c*t) = C x z t.
Proof.
have cone y : (s*N (f y-f x) < N (P (f y-f x))) = (s*N (y-x) < N (P (y-x))).
  rewrite (@allard_similarityB R n c a y x) -(hom_as_linearE P (c*:(y-x))) linearZ
    (hom_as_linearE P (y-x)) !inner_normZ gtr0_norm //.
  by rewrite mulrCA ltr_pM2l.
apply/seteqP; split=> y;
  by rewrite /preimage /menne_cone_part /mkset /= (@allard_similarity_distance R n c a c0 z y) ltr_pM2l // cone.
Qed.

Lemma menne_3_11_offset_similarity (x z : X) (d : R) :
  N (z-x) <= d -> P (z-x) = z-x ->
  N (f z-f x) <= c*d /\ P (f z-f x) = f z-f x.
Proof.
move=> bounded tangent; rewrite (@allard_similarityB R n c a z x).
split.
- by rewrite inner_normZ gtr0_norm // ler_pM2l.
- by rewrite -(hom_as_linearE P (c*:(z-x))) linearZ hom_as_linearE tangent.
Qed.

Theorem menne_3_11_similarity_cone_union_weight (V : set GB -> \bar R)
    (F : {fset X}) (offset : X -> X) (t : R) :
  is_varifold V ->
  let F' : {fset X} := [fset f x | x in F]%fset in
  let W := @varifold_blowup R n k V a c in
  varifold_weight W (\bigcup_(x in [set` F']) C x (f (offset (g x))) (c*t)) =
  ((c^+k)%:E * varifold_weight V (\bigcup_(x in [set` F]) C x (offset x) t))%E.
Proof.
move=> is_V F' W.
have equal : f @^-1` (\bigcup_(x in [set` F']) C x (f (offset (g x))) (c*t)) =
    \bigcup_(x in [set` F]) C x (offset x) t.
  apply/seteqP; split=> y.
  - move=> [x /imfsetP[z Fz ->] close]; exists z=> //.
    have in_preimage : (f @^-1` C (f z) (f (offset z)) (c*t)) y.
      by move: close; rewrite (@allard_similarityK R n c a c0).
    by move: in_preimage; rewrite menne_3_11_cone_similarity_preimage.
  - move=> [x Fx close]; exists (f x); first by apply/imfsetP; exists x.
    rewrite (@allard_similarityK R n c a c0).
    have in_preimage : (f @^-1` C (f x) (f (offset x)) (c*t)) y.
      by rewrite menne_3_11_cone_similarity_preimage.
    exact: in_preimage.
have weight B : varifold_weight W B = ((c^+k)%:E * varifold_weight V (f @^-1` B))%E.
  by rewrite /W !varifold_weightE (@allard_blowup_similarity R n k c a c0 V is_V).
by rewrite weight equal.
Qed.

End MultilayerOffsetSimilarity.
