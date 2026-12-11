(** Federer (1969), 3.1.1, p. 211, and 3.1.11, pp. 219–221: the
    coordinate criterion for the classes of a map on an open subset of
    R^m, the class of its partial derivatives, and the local nature of
    the classes. These supporting facts are used in 5.2.9, p. 545,
    where K is shown to be of class infinity near each point of
    R^m - {0}. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormClassOneUP
  NormOpenDomainLaws NormPartialDerivative GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct InnerNorm HilbertFormCompactness
  EuclideanCoordinateMetric FamilyUpdate ContinuousMultilinearUP
  ContinuousMultilinearNorm ContinuousMultilinearOne ContinuousMultilinearSealed
  ContinuousMultilinearScalarLift NormHigherDifferentialUP
  NormHigherDifferentialFirst NormClassHigherFromDerivative NormRegularity
  NormRegularityOperations NormRegularityLinearMaps NormRegularityFiniteSum
  NormRegularityDerivativeField ContinuousPartialDifferentiability
  CoordinateClassSuccessor CriticalKernelDerivativeSmooth.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section OpenClass.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable Y : lmodType R.
Variable NY : Y -> R.
Hypothesis hNY : is_real_norm NY.
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X Y N NY hN hNY).
Local Notation ez :=
  (fun j => @ContinuousMultilinear.evaluation R j X Y N NY hN hNY).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X Y N NY hN hNY).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j X Y N NY hN hNY).
Local Notation hN1 := (continuous_multilinear_norm_is_norm hNY (hZ 1%N)).

(** Source for [open_class_successor_coordinate_fields]: Federer
    3.1.1, p. 211, and 3.1.11, p. 221, on an open set A of R^n.
    Continuity of f on A and class k of its coordinate partials on A
    imply class k+1 of f on A. *)
Theorem open_class_successor_coordinate_fields (A : X -> Prop) (f : X -> Y)
    (p : 'I_n -> X -> Y) k :
  (forall a, A a -> norm_domain_interior N A a) ->
  norm_class_zero N NY A f ->
  (forall a i, A a -> has_norm_partial_derivative NY f a i (p i a)) ->
  (forall i, norm_class hN hNY A (p i) k) ->
  norm_class hN hNY A f k.+1.
Proof.
move=> hA hF hp hClass.
have [L hL] := @coordinate_first_form_lifts_exist R n Y NY hNY.
pose G := fun a : X => \sum_i L i (p i a).
pose op := @continuous_multilinear_one_operator R X Y (Z 1%N) N NY
  (@ez 1%N) (@ZN 1%N) (hZ 1%N).
have hBasis a j : op (G a) (@coordinate_basis R n j) = p j a.
  change (@ez 1%N [ffun _ : 'I_1 => @coordinate_basis R n j] (G a) = p j a).
  rewrite /G linear_sum (bigD1 j) //=.
  rewrite (hL j).1 !ffunE eqxx scale1r.
  rewrite big1 ?addr0 //.
  move=> i hi; rewrite (hL i).1 !ffunE (negbTE hi) scale0r.
  reflexivity.
have hDifferential a : A a -> has_norm_differential N NY A f a (op (G a)).
  move=> ha.
  have [r [hr hBall]] := hA a ha.
  apply: (@continuous_partials_differential R n Y NY hNY A f a p (op (G a))
    (hBasis a)).
  - exists r; split=> // x hx.
    have hxa : A (a + (x - a)) by exact: hBall.
    rewrite addrC subrK in hxa.
    split=> // i; exact: hp.
  - move=> i e he.
    have [_ hc] := @norm_class_continuous R X Y N NY hN hNY A (p i) k
      (hClass i) a ha.
    have [d [hd hBound]] := hc e he.
    exists d; split=> // x hx hxa.
    have hShift : a + (x - a) = x by rewrite addrC subrK.
    have hPoint := hBound (x - a); rewrite hShift in hPoint.
    exact: hPoint hx hxa.
have hG : norm_class hN hN1 A G k.
  apply: (@norm_class_finite_sum R X (Z 1%N) N (@ZN 1%N) hN hN1
    A (Finite.clone 'I_n _) (fun i a => L i (p i a)) k hA).
  move=> i; exact: (@norm_class_postcompose_linear R X Y (Z 1%N) N NY (@ZN 1%N)
    hN hNY hN1 A (p i) (L i) k (hL i).2 (hClass i)).
pose W j := @ContinuousMultilinear.space R j X (Z 1%N) N (@ZN 1%N) hN hN1.
pose ew j := @ContinuousMultilinear.evaluation R j X (Z 1%N) N (@ZN 1%N) hN hN1.
pose WN j := @ContinuousMultilinear.norm R j X (Z 1%N) N (@ZN 1%N) hN hN1.
pose hW j := @ContinuousMultilinear.laws R j X (Z 1%N) N (@ZN 1%N) hN hN1.
have hHigher a (ha : A a) :
    has_norm_higher_differential N ez ZN A f 1%N a (G a).
  exact: (@norm_higher_differential_first R X Y N NY hN hNY Z ez ZN hZ
    A f a (G a)).2 (hDifferential a ha).
exact: (@norm_class_higher_first_field_iff R k X Y N NY hN hNY
  Z ez ZN hZ W ew WN hW A f G hF hHigher).2 hG.
Qed.

(** Source for [open_class_partial_field]: Federer 3.1.1, p. 211,
    and 3.1.11, p. 221. If f is of class k+1 on A, then its partial
    derivative D_i f exists at every point of A and is represented on A
    by a map of class k. *)
Lemma open_class_partial_field (A : X -> Prop) (f : X -> Y) (i : 'I_n) k :
  norm_class hN hNY A f k.+1 ->
  exists p : X -> Y, norm_class hN hNY A p k /\
    forall a, A a -> has_norm_partial_derivative NY f a i (p a).
Proof.
move=> hf.
have [G [hG hD]] := norm_class_derivative_field hf.
pose L := @ez 1%N [ffun _ => @coordinate_basis R n i].
exists (fun a => L (G a)); split.
- exact: (@norm_class_postcompose_linear R X (Z 1%N) Y N (@ZN 1%N) NY hN
    hN1 hNY A G L k (critical_kernel_partial_evaluation_bounded hNY i) hG).
- move=> a ha; have hP := norm_differential_partial hN hNY (hD a ha) i.
  exact: hP.
Qed.

(** Source for [coordinate_partial_value]: the value D_i f(a) of
    Federer 3.1.1, p. 211, where it exists; 0 elsewhere. *)
Definition coordinate_partial_value (f : X -> Y) (i : 'I_n) (a : X) : Y :=
  if pselect (exists v, has_norm_partial_derivative NY f a i v) is left h
  then projT1 (cid h) else 0.

(** Source for [coordinate_partial_valueE]: uniqueness of the
    partial derivative, Federer 3.1.1, p. 211. *)
Lemma coordinate_partial_valueE (f : X -> Y) (i : 'I_n) (a : X) (v : Y) :
  has_norm_partial_derivative NY f a i v -> coordinate_partial_value f i a = v.
Proof.
move=> hv; rewrite /coordinate_partial_value.
case: pselect=> [h|h]; last by case: h; exists v.
exact: (norm_partial_derivative_unique hNY (projT2 (cid h)) hv).
Qed.

(** Source for [open_class_partial_value]: Federer 3.1.1, p. 211,
    and 3.1.11, p. 221. On A the actual partial derivative of a map of
    class k+1 is of class k. *)
Lemma open_class_partial_value (A : X -> Prop) (f : X -> Y) (i : 'I_n) k :
  norm_class hN hNY A f k.+1 ->
  norm_class hN hNY A (coordinate_partial_value f i) k /\
  forall a, A a ->
    has_norm_partial_derivative NY f a i (coordinate_partial_value f i a).
Proof.
move=> hf.
have [p [hp hpd]] := open_class_partial_field i hf.
split.
- apply: (norm_class_domain_agreement _ hp)=> a ha.
  exact: esym (coordinate_partial_valueE (hpd a ha)).
- move=> a ha; rewrite (coordinate_partial_valueE (hpd a ha)); exact: hpd.
Qed.

(** Source for [open_class_partial_smooth]: Federer 3.1.11, p. 221.
    The partial derivatives of a map of class infinity on A exist on A
    and are of class infinity there. *)
Corollary open_class_partial_smooth (A : X -> Prop) (f : X -> Y) (i : 'I_n) :
  norm_class_all_orders hN hNY A f ->
  norm_class_all_orders hN hNY A (coordinate_partial_value f i) /\
  forall a, A a ->
    has_norm_partial_derivative NY f a i (coordinate_partial_value f i a).
Proof.
move=> hf; split.
- move=> k; exact: (open_class_partial_value i (hf k.+1)).1.
- exact: (open_class_partial_value i (hf 1%N)).2.
Qed.

(** Source for [open_class_zero_local]: continuity is a local
    property, Federer 3.1.1, p. 210. *)
Lemma open_class_zero_local (A : X -> Prop) (f : X -> Y) :
  (forall a, A a -> norm_domain_interior N A a) ->
  (forall b, A b -> exists B : X -> Prop, B b /\
    norm_class_zero N NY B f) ->
  norm_class_zero N NY A f.
Proof.
move=> hA hLocal a ha; split; first exact: hA.
move=> e he.
have [B [hb hB]] := hLocal a ha.
have [[r [hr hBall]] hc] := hB a hb.
have [d [hd hClose]] := hc e he.
exists (Num.min d r); split; first by rewrite lt_min hd hr.
move=> h _; rewrite lt_min=> /andP [hhd hhr].
exact: hClose h (hBall h hhr) hhd.
Qed.

(** Source for [open_class_local]: Federer 3.1.11, p. 221. The
    class k on an open set A is a local property: it holds on A if
    every point of A has an open neighbourhood in A on which it holds. *)
Theorem open_class_local k : forall (A : X -> Prop) (f : X -> Y),
  (forall a, A a -> norm_domain_interior N A a) ->
  (forall b, A b -> exists B : X -> Prop, B b /\ (forall x, B x -> A x) /\
    norm_class hN hNY B f k) ->
  norm_class hN hNY A f k.
Proof.
elim: k=> [|k ih] A f hA hLocal.
- apply/norm_class_zeroP; apply: (open_class_zero_local hA)=> b hb.
  have [B [hBb [_ hB]]] := hLocal b hb.
  exists B; split=> //; exact: (norm_class_continuous hB).
have hZero : norm_class_zero N NY A f.
  apply: (open_class_zero_local hA)=> b hb.
  have [B [hBb [_ hB]]] := hLocal b hb.
  exists B; split=> //; exact: (norm_class_continuous hB).
apply: (@open_class_successor_coordinate_fields A f
  (fun i => coordinate_partial_value f i) k hA hZero).
- move=> a i ha.
  have [B [hBa [_ hB]]] := hLocal a ha.
  exact: (open_class_partial_value i hB).2 a hBa.
- move=> i; apply: ih=> // b hb.
  have [B [hBb [hBA hB]]] := hLocal b hb.
  exists B; split=> //; split=> //.
  exact: (open_class_partial_value i hB).1.
Qed.
End OpenClass.
