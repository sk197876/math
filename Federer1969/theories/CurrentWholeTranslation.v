(** Whole-space translation for Federer's intersection law
    (1969), 4.3.20, p. 461. The translation is proper,
    isometric, and has derivative of determinant one. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom TensorUP RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  NormRegularity NormClassZeroTopology NormDifferentialDirectional ProperMapUP LipschitzUP EuclideanLinearMaps
  EuclideanAdditiveGroup ExteriorDeterminant CurrentTranslations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentWholeTranslation.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hN).
Local Notation Full := (@setT X).
Local Notation tau := (@euclidean_translation R n).

Lemma current_whole_translationK z : cancel (tau z) (tau (-z)).
Proof. by move=> x; rewrite /euclidean_translation addrA addNr add0r. Qed.

Lemma current_whole_translation_dist z (x y : XT) :
  mdist (tau z x : XT) (tau z y : XT) = mdist x y.
Proof.
rewrite !real_norm_metric_distanceE /euclidean_translation opprD addrACA ?addNr ?addrN ?add0r.
reflexivity.
Qed.

(** The support-independent Lipschitz constant of the
    translation in Federer 4.3.20, p. 461. *)
Lemma current_whole_translation_lipschitz z :
  @is_metric_lipschitz R XT XT Full (tau z).
Proof.
exists 1; split; first exact ltr01.
split; first exact: ler01.
by move=> x y _ _; rewrite current_whole_translation_dist mul1r.
Qed.

(** Source for [current_whole_translation_proper]: the global
    translation used for both factors in Federer 4.3.20, p. 461. *)
Lemma current_whole_translation_proper z : @is_proper_map XT XT (tau z).
Proof.
move=> K hK.
have eK : tau z @^-1` K = tau (-z) @` K.
  apply/seteqP; split=> x.
  - move=> hx; exists (tau z x); first exact hx.
    exact: current_whole_translationK.
  - move=> [y hy <-]; change (K (tau z (tau (-z) y))).
    have h := @current_whole_translationK (-z) y.
    by rewrite opprK in h; rewrite h.
have hC : continuous (tau (-z) : XT -> XT).
  have h := @current_translation_smooth R n (-z).
  move=> x.
  exact: (@norm_class_zero_continuous_at R X X N N hN hN Full (tau (-z)) x
    (norm_class_continuous (h 0%N)) Logic.I).
rewrite eK; exact: continuous_compact (continuous_subspaceT hC) hK.
Qed.

(** Source for [current_whole_translation_sign]: translation
    preserves the scalar target orientation in Federer
    4.3.20, p. 461, by the differential in 4.1.18, p. 374. *)
Lemma current_whole_translation_sign z x (D : Hom X X) :
  has_norm_differential N N Full (tau z) x D ->
  Num.sg (@euclidean_det R n (hom_as_linear D)) = 1.
Proof.
move=> hD.
have eD := @norm_differential_unique R X X N N hN hN Full (tau z) x D _
  hD (@current_translation_differential R n z x).
have eI : @euclidean_det R n (hom_as_linear (hom_of_linear (@linear_id R X))) =
    @euclidean_det R n (@linear_id R X).
  rewrite /euclidean_det; apply: det_ext=> y; by rewrite hom_as_linearE hom_of_linearE.
by rewrite eD eI euclidean_det_id sgr1.
Qed.
End CurrentWholeTranslation.
