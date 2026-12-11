(** Federer (1969), 4.2.26, p. 431. View the actual variation
    modulo nu on the full Euclidean space used in the cubical
    translation lemma of 4.2.7. Its total is the original M^nu. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentDomain CurrentSpaces
  IntegralCurrentClassesUP FlatChainsModNuMass FlatChainsModNuSplit
  EuclideanFullDomainMeasure EuclideanDistributionMeasureContext
  EuclideanAdditiveGroup
  IsotropyGroupTopology ProperMapUP MeasureUP MeasurePushforward
  RadonMeasureUP RadonProperPushforward DeformationTheoremTranslation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuDeformationTranslationVariation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C m := (@current_space R h2 n Full hFull m).
Local Notation Mnu m := (@nu_mass R h2 n Full hFull nu m).
Local Notation mu m := (@nu_variation R h2 n Full hFull nu m).
Local Notation point := (@euclidean_full_domain_point R n).

(** Source for [nu_deformation_variation]: the actual variation
    measure of Federer 4.2.26, p. 427, carried by the full-domain
    inclusion to the Euclidean metric of 4.2.7, p. 404, to apply
    the deformation in 4.2.26, p. 431. *)
Definition nu_deformation_variation m (T : C m) : set E -> \bar R :=
  measure_pushforward (set_val : UT -> E) (mu m T).

(** Source for [nu_deformation_variation_laws]: the ambient
    measure is Radon and has total M^nu(T), Federer 4.2.26,
    p. 427. Its transport uses the proper inclusion as in the
    ordinary 4.2.9 translation proof, p. 406. *)
Lemma nu_deformation_variation_laws m (T : C m) :
  @is_integral_flat_current R h2 n Full hFull m T ->
  (Mnu m T < +oo)%E ->
  is_measure (nu_deformation_variation T) /\
  is_radon_measure (nu_deformation_variation T) /\
  nu_deformation_variation T setT = Mnu m T.
Proof.
move=> hT hMT.
have [hm [hr ht]] := @nu_variation_total R h2 n Full hFull nu m T hT hMT.
have hPoint : continuous (fun x : E => (point x : UT)).
  apply: (@set_type_continuous_into XT Full E point).
  exact: (@euclidean_distribution_inner_to_norm R n).
have hProper : @is_proper_map UT E set_val.
  move=> K hK.
  have hCompact : compact (point @` K).
    by apply: continuous_compact hK; exact: continuous_subspaceT hPoint.
  have -> : (set_val @^-1` K : set UT) = point @` K.
    apply/seteqP; split=> x.
      move=> hx; exists (set_val x); first exact: hx.
      by apply: val_inj.
    by move=> [y hy <-].
  exact: hCompact.
split; first exact: measure_pushforward_is_measure hm.
split; last by rewrite /nu_deformation_variation /measure_pushforward
  preimage_setT.
exact: (@proper_continuous_radon_pushforward R UT E (mu m T) hm hr set_val
  (@metric_hausdorff R E) (@euclidean_locally_compact R n)
  (@deformation_domain_val_continuous R n) hProper).
Qed.
End NuDeformationTranslationVariation.
