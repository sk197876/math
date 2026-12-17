(** Translation to the origin in Federer (1969), 4.3.18,
    p. 458, uses the original oriented-submanifold image of
    4.1.31(2), p. 390. The derivative of translation is the
    identity, so each unit orientation value is preserved. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom TensorUP RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  NormRegularity NormDiffeomorphismUP NormTranslationDiffeomorphism NormDifferentialLocal
  EuclideanAdditiveGroup ExteriorNorm ExteriorMaps FiniteExteriorPowers ExteriorMapScaling
  CurrentSpaces CurrentCoefficientNorms CurrentTranslations CurrentMapDifferential
  CurrentPushforwardSealed CurrentPushforwardDataIndependence CurrentLipschitzPushforwardSmooth
  SubmanifoldOrientationDiffeomorphism SubmanifoldDiffeomorphismOrientationUP
  SubmanifoldDiffeomorphismCurrentProper SubmanifoldDiffeomorphismOrientationSealed
  SubmanifoldOrientationCurrentUP SubmanifoldOrientationUP EuclideanSubmanifoldUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubmanifoldOrientationTranslation.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hN).
Local Notation VT := (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun x : X => fun _ : True => @norm_full_domain_interior R X N x).
Local Notation C := (@current_space R h2 n Full hFull m).
Variable z : X.
Local Notation f := (@euclidean_translation R n (-z)).
Local Notation g := (@euclidean_translation R n z).
Local Notation I := (hom_of_linear (@linear_id R X)).

(** The translation that brings the chosen centre to zero in
    Federer (1969), 4.3.18, p. 458, is a whole-space diffeomorphism. *)
Lemma orientation_translation_diffeomorphism :
  is_norm_diffeomorphism hN hN Full Full f g 1%N.
Proof.
have ef : f = (fun x : X => x-z) by apply: funext=> x; rewrite /euclidean_translation addrC.
have eg : g = (fun x : X => x+z) by apply: funext=> x; rewrite /euclidean_translation addrC.
by rewrite ef eg; exact: (@norm_translation_diffeomorphism R X N hN z 1%N).
Qed.

(** Source for [submanifold_orientation_translate_to_origin]:
    the recentering in Federer 4.3.18, p. 458, preserves
    the original orientation with the tangent multivectors
    identified by translation. *)
Theorem submanifold_orientation_translate_to_origin (B : set X)
    (eta : set_type (B : set XT) -> VT) (T : C) :
  (0 < m)%N -> @is_euclidean_submanifold R n m 1%N B ->
  @is_submanifold_orienting_field R h2 n m B eta ->
  @is_submanifold_orientation_current R h2 n m Full hFull B eta T ->
  exists chi : set_type ((f @` B) : set XT) -> VT,
    @is_submanifold_orientation_current R h2 n m Full hFull (f @` B) chi
      (@current_translation_pushforward R h2 n m (-z) T) /\
    (forall b c, f (set_val b)=set_val c -> chi c=eta b).
Proof.
move=> hm hB hEta hT.
pose hD := orientation_translation_diffeomorphism.
pose chi := @SubmanifoldDiffeomorphismOrientation.value R h2 n m Full Full B f g
  hD (subsetT B) hm eta hEta.
have [hFlat [hChi hAct]] := @submanifold_orientation_diffeomorphism_of_action
  R h2 n m Full Full B hFull hFull f g hD (subsetT B) hB hm eta hEta T hT.
pose hf := @current_translation_smooth R n (-z).
rewrite (@current_lipschitz_pushforward_smooth R h2 n n m Full Full hFull hFull f _ _ hf) in hAct.
have eImg : @CurrentPushforward.value R h2 n n m Full Full hFull hFull T f
    (@norm_diffeomorphism_maps R X X N N hN hN Full Full f g 1%N hD) hf
    (@submanifold_diffeomorphism_current_proper R h2 n m Full Full hFull f g hD T) =
    @current_translation_pushforward R h2 n m (-z) T.
  exact: current_pushforward_data_independent.
exists chi; split; first by rewrite -eImg.
move=> b c ec.
have eValue := submanifold_diffeomorphism_orientation_value hChi (b:=b) (c:=c) ec.
fold chi in eValue.
have eDf : @current_map_differential R n n Full f (set_val b)=I.
  exact: (@current_map_differential_unique R n n Full f (set_val b) I
    (@current_translation_differential R n (-z) (set_val b))).
have eExt : exterior_power_map (hom_as_linear I) m (eta b)=eta b.
  transitivity (exterior_power_map (@linear_id R X) m (eta b)).
  - apply: exterior_power_map_ext=> x.
    by rewrite hom_as_linearE hom_of_linearE.
  - exact: exterior_power_map_identity.
rewrite eValue eDf eExt.
by rewrite (submanifold_orienting_unit hEta b) invr1 scale1r.
Qed.
End SubmanifoldOrientationTranslation.
