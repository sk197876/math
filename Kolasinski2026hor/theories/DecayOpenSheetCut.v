(** Kolasiński, Lemmas 9.15 and 9.17. Restrict a sheet over
    the open test ball. Locality of the approximate tangent
    identifies the exact restricted set varifold. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness NormMetric InnerOwnNormBoundary HausdorffMeasure MeasureUP MeasureBasic MeasureRestriction
  PartialFunctionUP AdmissibleDeformationRectifiableLocal NonnegativeSum NonnegativeSumSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold AllardRectifiableVarifolds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory.
Local Open Scope classical_set_scope.

Section DecayOpenSheetCut.
Variables (R : realType) (n m : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation H := (@hausdorff_measure R X m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation GA := (projection_grassmann R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variables (F O : set X).
Local Notation tangent A := (@approximate_tangent_plane R n m (measure_restrict H A)).

Theorem mk2_9_17_open_sheet_cut_tangent (z : X) (S : GA) :
  open O -> O z ->
  (partial_function_graph (tangent (F `&` O)) z S <-> partial_function_graph (tangent F) z S).
Proof.
move=> open_O Oz.
have same_measure : measure_restrict H (F `&` O)=measure_restrict (measure_restrict H F) O.
  by apply: funext=> B; rewrite /measure_restrict setIA.
have norm_open := (inner_own_norm_open_iff IP O).1 open_O.
rewrite !approximate_tangent_planeE same_measure.
by rewrite (@approximate_tangent_cone_open_restrict R (R_n R n) (inner_norm IP) (inner_norm_real_norm IP)
  (measure_restrict H F) m O z norm_open Oz).
Qed.

Theorem mk2_9_17_open_sheet_cut_varifold :
  open O -> @set_varifold R n m (F `&` O)=measure_restrict (@set_varifold R n m F) (pi @^-1` O).
Proof.
move=> open_O; apply: funext=> B.
rewrite /set_varifold /measure_restrict.
congr (H _).
apply/seteqP; split=> z.
- move=> [[Fz Oz] [S [at_z inside]]]; split; first exact Fz.
  exists S; split; first exact: (mk2_9_17_open_sheet_cut_tangent S open_O Oz).1 at_z.
  by split.
move=> [Fz [S [at_z [Oz inside]]]]; split; first by split.
exists S; split=> //.
exact: (mk2_9_17_open_sheet_cut_tangent S open_O Oz).2 at_z.
Qed.

End DecayOpenSheetCut.

Section DecayOpenSheetCutDomination.
Variables (R : realType) (n m : nat) (J : countType).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation HK := (@hausdorff_measure R X m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variables (F : J -> set X) (O C : set X) (V : set GB -> \bar R).
Local Notation W := (fun B : set GB => nonnegative_sum setT (fun j => @set_varifold R n m (F j) B)).
Local Notation W_O := (fun B : set GB => nonnegative_sum setT (fun j => @set_varifold R n m (F j `&` O) B)).

Theorem mk2_9_17_open_sheet_cut_domination :
  open O -> is_measure V -> (forall j, F j `&` O `<=` C) -> (forall B, (W B <= V B)%E) ->
  forall B, (W_O B <= measure_restrict V (pi @^-1` C) B)%E.
Proof.
move=> open_O measure_V contained ordered B.
have cut_eq A : W_O A=W ((pi @^-1` O) `&` A).
  apply: nonnegative_sum_ext=> j _.
  by rewrite (@mk2_9_17_open_sheet_cut_varifold R n m (F j) O open_O).
have supported : W_O B=W_O ((pi @^-1` C) `&` B).
  apply: nonnegative_sum_ext=> j _.
  rewrite /set_varifold /set_varifold_preimage; congr (HK _).
  apply/seteqP; split=> z.
  - move=> [Fz [S [at_z in_B]]]; split; first exact Fz.
    exists S; split; first exact at_z.
    by split; first exact: contained j z Fz.
  by move=> [Fz [S [at_z [_ in_B]]]]; split; last exists S.
rewrite supported cut_eq /measure_restrict.
apply: le_trans (ordered _) _.
apply: (@measure_mono R GB V measure_V)=> z [_ [Cz Bz]]; by split.
Qed.

End DecayOpenSheetCutDomination.
