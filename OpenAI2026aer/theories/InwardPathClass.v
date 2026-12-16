(** OpenAI (2026), Proposition 7.4. Differentiating a composition on paths. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import ModuleQuotient SubspaceCarrier RealNormUP NormMetric
  NormMetricContinuity NormMetricScaleContinuity TopologicalProductMaps
  RealMetricBackground MetricSubsetBackground CompactMetricSubset
  CompactSupportFunctionUP UniformFunctionNormUP UniformFunctionNorm UniformFunctionNormLaws
  Hom Bilinear NormDifferentialUP NormBoundedLinearTopology.
From Federer Require Import CompleteMetricUP MetricCauchyImages.
From OpenAI2026aer Require Import InwardPath.
From Federer Require Import NormBoundedBilinearUP BoundedBilinearContinuity
  ContinuousOperatorUP NormOperatorNormUP.
From Federer Require Import NormClassOneUP NormRegularity NormClassZeroTopology
  CompactNormDomainRadius CompactNearbyUniformContinuity NormFirstTaylorCompactRemainder.
From Federer Require Import ContinuousMultilinearUP ContinuousMultilinearNorm
  ContinuousMultilinearOne ContinuousMultilinearSealed NormHigherDifferentialUP
  NormHigherDifferentialFirst NormClassHigherFromDerivative NormRegularityDerivativeField
  NormRegularityLinearMaps.
From OpenAI2026aer Require Import InwardPathOperator InwardPathRange.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardClassSuccessor.
Variables (R : realType) (X : lmodType R) (NX : X -> R) (gx : is_real_norm NX).
Local Notation T := (metric_subset (@aer_inward_unit_interval R)).
Local Notation P := (aer_inward_path gx).
Local Notation N := (@aer_inward_path_norm R X NX gx).
Local Notation G := (aer_inward_path_normed gx).
Local Notation ev := (@aer_inward_path_at R X NX gx).
Variable A : set X.
Local Notation TX := (real_norm_metric_space gx).
Local Notation U := (@aer_inward_path_domain R X NX gx A).
Local Notation Z := (fun (Y : lmodType R) (NY : Y -> R) (gy : is_real_norm NY) j =>
  @ContinuousMultilinear.space R j X Y NX NY gx gy).
Local Notation ez := (fun (Y : lmodType R) (NY : Y -> R) (gy : is_real_norm NY) j =>
  @ContinuousMultilinear.evaluation R j X Y NX NY gx gy).
Local Notation NZ := (fun (Y : lmodType R) (NY : Y -> R) (gy : is_real_norm NY) j =>
  @ContinuousMultilinear.norm R j X Y NX NY gx gy).
Local Notation laws := (fun (Y : lmodType R) (NY : Y -> R) (gy : is_real_norm NY) j =>
  @ContinuousMultilinear.laws R j X Y NX NY gx gy).


(** Source for [aer_inward_class_successor]: blueprint ce:weights.
    Recover the higher regularity of a function from the
    regularity of its first differential. *)
Lemma aer_inward_class_successor (Y : lmodType R) (NY : Y -> R)
    (gy : is_real_norm NY) (f : X -> Y) (k : nat) (D : X -> Z Y NY gy 1%N) :
  norm_class_zero NX NY A f ->
  norm_class gx (continuous_multilinear_norm_is_norm gy (laws Y NY gy 1%N)) A D k ->
  (forall x, A x -> has_norm_differential NX NY A f x
    (continuous_multilinear_one_operator (laws Y NY gy 1%N) (D x))) ->
  norm_class gx gy A f k.+1.
Proof.
move=> cf cd df.
pose W := Z Y NY gy 1%N.
pose NW := NZ Y NY gy 1%N.
pose gw := continuous_multilinear_norm_is_norm gy (laws Y NY gy 1%N).
have high x (ax : A x) :
    has_norm_higher_differential NX (ez Y NY gy) (NZ Y NY gy) A f 1%N x (D x).
  exact ((@norm_higher_differential_first R X Y NX NY gx gy (Z Y NY gy)
    (ez Y NY gy) (NZ Y NY gy) (laws Y NY gy) A f x (D x)).2 (df x ax)).
exact ((@norm_class_higher_first_field_iff R k X Y NX NY gx gy (Z Y NY gy)
  (ez Y NY gy) (NZ Y NY gy) (laws Y NY gy) (Z W NW gw) (ez W NW gw)
  (NZ W NW gw) (laws W NW gw) A f D cf high).2 cd).
Qed.

End InwardClassSuccessor.

Section InwardPathClass.
Variables (R : realType) (X : lmodType R) (NX : X -> R) (gx : is_real_norm NX).
Local Notation T := (metric_subset (@aer_inward_unit_interval R)).
Local Notation P := (aer_inward_path gx).
Local Notation N := (@aer_inward_path_norm R X NX gx).
Local Notation G := (aer_inward_path_normed gx).
Local Notation ev := (@aer_inward_path_at R X NX gx).
Variable A : set X.
Local Notation TX := (real_norm_metric_space gx).
Local Notation U := (@aer_inward_path_domain R X NX gx A).
Local Notation Z := (fun (Y : lmodType R) (NY : Y -> R) (gy : is_real_norm NY) j =>
  @ContinuousMultilinear.space R j X Y NX NY gx gy).
Local Notation ez := (fun (Y : lmodType R) (NY : Y -> R) (gy : is_real_norm NY) j =>
  @ContinuousMultilinear.evaluation R j X Y NX NY gx gy).
Local Notation NZ := (fun (Y : lmodType R) (NY : Y -> R) (gy : is_real_norm NY) j =>
  @ContinuousMultilinear.norm R j X Y NX NY gx gy).
Local Notation laws := (fun (Y : lmodType R) (NY : Y -> R) (gy : is_real_norm NY) j =>
  @ContinuousMultilinear.laws R j X Y NX NY gx gy).

(** Source for [aer_inward_path_class]: blueprint ce:weights.
    The differential acts pointwise. Its regularity follows
    by induction, with the space of bounded linear maps as the
    next target space. *)
Theorem aer_inward_path_class (k : nat) :
  forall (Y : lmodType R) (NY : Y -> R) (gy : is_real_norm NY) (f : X -> Y)
    (F : P -> aer_inward_path gy),
    (forall u, U u -> forall t, aer_inward_path_at (F u) t = f (ev u t)) ->
    norm_class gx gy A f k -> norm_class G (aer_inward_path_normed gy) U F k.
Proof.
elim: k=> [|k ih] Y NY gy f F same cf.
- apply: (@norm_class_zeroP R _ _ _ _ _ _ _ _).2.
  exact (@aer_inward_path_substitution_continuous R X NX gx A Y NY gy f F same
    (norm_class_continuous cf)).
pose Q := aer_inward_path gy.
pose M := @aer_inward_path_norm R Y NY gy.
pose gm := aer_inward_path_normed gy.
pose V := Z Y NY gy 1%N.
pose NV := NZ Y NY gy 1%N.
pose hv := laws Y NY gy 1%N.
pose gv := continuous_multilinear_norm_is_norm gy hv.
pose W := @ContinuousMultilinear.space R 1%N P Q N M G gm.
pose NW := @ContinuousMultilinear.norm R 1%N P Q N M G gm.
pose hw := @ContinuousMultilinear.laws R 1%N P Q N M G gm.
pose gw := continuous_multilinear_norm_is_norm gm hw.
pose L := continuous_multilinear_one_evaluation hv.
pose J := continuous_multilinear_one_evaluation hw.
have [D [cd df]] := @norm_class_derivative_field R X Y NX NY gx gy A f k cf.
have [E vals] := @aer_inward_path_substitution R X NX gx A V NV gv D
  (norm_class_continuous cd).
have ce := ih V NV gv D E vals cd.
have [B [bounded pair]] := @aer_inward_path_operator R X NX gx Y V NY NV gy gv L W NW J
  (continuous_multilinear_one_operator_space hv) (continuous_multilinear_one_operator_space hw).
have smooth := @norm_class_postcompose_linear R P (aer_inward_path gv) W
  N (@aer_inward_path_norm R V NV gv) NW G (aer_inward_path_normed gv) gw U E B k bounded ce.
apply: (@aer_inward_class_successor R P N G U Q M gm F k (fun u => B (E u)) _ smooth).
- exact (@aer_inward_path_substitution_continuous R X NX gx A Y NY gy f F same
    (norm_class_continuous cf)).
move=> u uu.
have one : (1 <= k.+1)%N := leq0n k.
have c1 : norm_class gx gy A f 1%N := norm_class_lower one cf.
have bound := continuous_operator_bounded (continuous_multilinear_one_operator_space hw) (B (E u)).
change (has_norm_differential N M U F u (J (B (E u)))).
refine (@aer_inward_path_substitution_derivative R X NX gx A Y NY gy f F same u
  (J (B (E u))) (fun x => L (D x)) c1 uu bound df _).
by move=> h t; rewrite (pair _ _ _) (vals _ uu).
Qed.

(** Source for [aer_inward_path_lift]: blueprint ce:weights.
    Composition with a map of class k preserves that order
    on the open set of paths with values in its domain. *)
Theorem aer_inward_path_lift (Y : lmodType R) (NY : Y -> R)
    (gy : is_real_norm NY) (f : X -> Y) k :
  norm_class gx gy A f k ->
  exists F : P -> aer_inward_path gy,
    norm_class G (aer_inward_path_normed gy) U F k /\
    forall u, U u -> forall t, aer_inward_path_at (F u) t = f (ev u t).
Proof.
move=> cf.
have [F same] := @aer_inward_path_substitution R X NX gx A Y NY gy f
  (norm_class_continuous cf).
exists F; split=> //.
exact (@aer_inward_path_class k Y NY gy f F same cf).
Qed.
End InwardPathClass.
