(** OpenAI (2026), Proposition 7.3. Scale dependent bounds for derivatives *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import TensorUP RealNormUP Hom Bilinear NormRegularity NormDifferentialUP
  NormClassOneUP NormDifferentialLocal NormDifferentialChain NormDifferentialLinear
  NormDifferentialDirectional NormDifferentialFiniteCalculus ProductInnerDifferential NormHigherDifferentialUP
  NormHigherDifferentialFields NormHigherDifferentialUnique NormCompactFunctionBound
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearZero
  ContinuousMultilinearNorm ContinuousMultilinearEvaluationBound
  ConcatenatedFamilies MultilinearArguments MultilinearSuccessorArguments
  NormMetric.
From Federer Require Import NormClassHigherFields NormRegularityOperations NormRegularityLocal
  NormHigherDifferentialLocal NormHigherDifferentialArithmetic NormHigherDifferentialConstant
  NormHigherDifferentialFiniteSums.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedJet.
Variables (R : realType) (X Y : lmodType R).
Variables (NX : X -> R) (NY : Y -> R).
Hypotheses (gx : is_real_norm NX) (gy : is_real_norm NY).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X Y NX NY gx gy).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j X Y NX NY gx gy).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X Y NX NY gx gy).
Local Notation law := (fun j => @ContinuousMultilinear.laws R j X Y NX NY gx gy).
Local Notation HD := (@has_norm_higher_differential R X Y NX Z ev ZN).
Local Notation gb i := (continuous_multilinear_norm_is_norm gy (law i)).


(** Source for [aer_glued_jet]: blueprint ce:fit and ce:center,
    eq:ce:overlap and eq:ce:geometry. The factor at order i is
    the reciprocal of the ith power of the scale. *)
Definition aer_glued_jet (A : set X) (f : X -> Y) (k : nat) (r C : R) :=
  norm_class gx gy A f k /\
  forall i, (i <= k)%N -> forall x, A x ->
    forall z, HD A f i x z -> ZN i z <= C/r^+i.

Variables (A : set X) (f g : X -> Y) (k : nat) (r C : R).

(** Source for [aer_glued_jet_value]: blueprint ce:center,
    eq:ce:geometry. The order zero estimate is the value bound. *)
Lemma aer_glued_jet_value x :
  aer_glued_jet A f k r C -> A x -> NY (f x) <= C.
Proof.
move=> [cf bd] ax.
have [D [df _]] := @norm_class_higher_fields R X Y NX NY gx gy Z ev ZN law A f k cf.
have eqn := df 0%N (leq0n _) x ax.
by have := bd 0%N (leq0n _) x ax _ eqn;
  rewrite (continuous_multilinear_zero_norm gy (law 0%N)) eqn.2 expr0 divr1.
Qed.

(** Source for [aer_glued_jet_local]: blueprint ce:center.
    Different finite sums may represent the same function in
    different neighbourhoods. *)
Lemma aer_glued_jet_local :
  (forall x, A x -> exists (B : set X) (u : X -> Y),
    [ /\ B x, B `<=` A, aer_glued_jet B u k r C & forall y, B y -> u y = f y ]) ->
  aer_glued_jet A f k r C.
Proof.
move=> near; split.
- apply: norm_class_local_representatives=> x ax.
  have [B [u [bx sub [cu _] same]]] := near x ax.
  by exists B,u.
move=> i ik x ax z dz.
have [B [u [bx sub [cu bd] same]]] := near x ax.
apply: (bd _ ik _ bx).
apply: (@norm_higher_differential_local_agreement R X Y NX NY gx gy Z ev ZN law i
  A B B f u _ _ _ x bx z).1 dz.
- by move=> y by0; exact (norm_class_continuous cu by0).1.
- by move=> y by0; split=> // _; exact (sub _ by0).
by move=> y by0 _; rewrite same.
Qed.

(** Source for [aer_glued_jet_eq]: blueprint ce:center.
    Values outside the working domain play no role. *)
Lemma aer_glued_jet_eq :
  aer_glued_jet A f k r C -> (forall x, A x -> f x=g x) -> aer_glued_jet A g k r C.
Proof.
move=> [cf bd] same.
split; first exact (norm_class_domain_agreement same cf).
move=> i ik x ax z dz.
apply: (bd _ ik _ ax).
exact ((@norm_higher_differential_local_agreement R X Y NX NY gx gy Z ev ZN law i
  A A A f g (fun y ay => (norm_class_continuous cf ay).1)
  (fun _ _ => iff_refl _) (fun y ay _ => same y ay) x ax z).2 dz).
Qed.

(** Source for [aer_glued_jet_restrict]: blueprint ce:center.
    A restriction to an open subdomain preserves the bound. *)
Lemma aer_glued_jet_restrict (B : set X) :
  aer_glued_jet A f k r C -> B `<=` A ->
  (forall x, B x -> norm_domain_interior NX B x) ->
  aer_glued_jet B f k r C.
Proof.
move=> [cf bd] sub inside; split; first exact (norm_class_open_restriction sub inside cf).
move=> i ik x bx z dz.
apply: (bd _ ik _ (sub _ bx)).
exact ((@norm_higher_differential_local_agreement R X Y NX NY gx gy Z ev ZN law i
  A B B f f inside (fun y by0 => conj (fun _ => by0) (fun _ => sub y by0))
  (fun _ _ _ => erefl _) x bx z).2 dz).
Qed.

(** Source for [aer_glued_jet_add]: blueprint ce:center.
    Add the bounds for actual order i differential fields. *)
Lemma aer_glued_jet_add D :
  aer_glued_jet A f k r C -> aer_glued_jet A g k r D ->
  aer_glued_jet A (fun x => f x+g x) k r (C+D).
Proof.
move=> [cf bf] [cg bg]; split; first exact (norm_class_add cf cg).
move=> i ik x ax z dz.
have [F [df _]] := @norm_class_higher_fields R X Y NX NY gx gy Z ev ZN law A f k cf.
have [G [dg _]] := @norm_class_higher_fields R X Y NX NY gx gy Z ev ZN law A g k cg.
have add := norm_higher_differential_field_add gx gy law (df i ik) (dg i ik) ax.
rewrite (norm_higher_differential_unique gx gy law dz add) mulrDl.
exact (le_trans (real_seminorm_triangle (gb i).1 _ _)
  (lerD (bf _ ik _ ax _ (df i ik x ax)) (bg _ ik _ ax _ (dg i ik x ax)))).
Qed.

(** Source for [aer_glued_jet_negative]: blueprint ce:center.
    Negation interchanges the two orders of an overlap difference. *)
Lemma aer_glued_jet_negative :
  aer_glued_jet A f k r C -> aer_glued_jet A (fun x => - f x) k r C.
Proof.
move=> [cf bd].
have same : (fun x => (-1:R) *: f x) = (fun x => -f x).
  by apply: funext=> x; rewrite scaleN1r.
rewrite -same; split; first exact (norm_class_scale (-1) cf).
move=> i ik x ax z dz.
have [F [df _]] := @norm_class_higher_fields R X Y NX NY gx gy Z ev ZN law A f k cf.
have neg := @norm_higher_differential_field_scale R X Y NX NY gx gy Z ev ZN law
  A i f (F i) (-1) (df i ik) x ax.
rewrite (norm_higher_differential_unique gx gy law dz neg) (real_seminorm_scale (gb i).1)
  normrN1 mul1r.
exact (bd _ ik _ ax _ (df i ik x ax)).
Qed.

(** Source for [aer_glued_jet_monotone]: blueprint ce:center.
    Reduce the radius or increase the constant. *)
Lemma aer_glued_jet_monotone s D :
  aer_glued_jet A f k r C -> 0 < s <= r -> 0 <= C -> C <= D ->
  aer_glued_jet A f k s D.
Proof.
move=> [cf bd] /andP[sp sr] cp cd; split=> // i ik x ax z dz.
apply: le_trans (bd _ ik _ ax _ dz) _.
have rp := lt_le_trans sp sr.
have le : (r^+i)^-1 <= (s^+i)^-1.
  by rewrite (lef_pV2 (exprn_gt0 i rp) (exprn_gt0 i sp));
    exact (lerXn2r i (ltW sp) (ltW rp) sr).
apply: (le_trans (ler_wpM2l cp le)).
by apply: ler_wpM2r cd; rewrite invr_ge0 exprn_ge0 ?ltW.
Qed.
End GluedJet.
