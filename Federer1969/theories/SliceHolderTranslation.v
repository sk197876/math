(** Federer (1969), 4.3.10, p. 447: translating the target
    translates the slice parameters. Apply the signed fibre
    law of 4.3.2(6) to the singleton translation fibre. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormDifferentialDirectional
  NormBoundedLinearTopology InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct EuclideanLinearMaps ExteriorDeterminant
  EuclideanAdditiveGroup EuclideanLebesgueDimensions CurrentTranslations
  CurrentSpaces FlatCurrentsUP LipschitzUP LipschitzBasic MetricLocalLipschitzComposition
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MapSliceDefinition MapSliceImage
  SlicePropertiesDegreeCurrents.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [slice_holder_translation_distance]: translations
    preserve distance in Federer 2.7.16(1), pp. 134–135,
    as used for the translated endpoints in 4.3.10, p. 447. *)
Lemma slice_holder_translation_distance (R : realType) n (d : R_n R n) :
  let T := real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)) in
  forall x y : T, mdist (euclidean_translation d x : T) (euclidean_translation d y) = mdist x y.
Proof.
move=> T x y; rewrite !real_norm_metric_distanceE /euclidean_translation.
by rewrite opprD addrACA subrr add0r.
Qed.

(** Source for [slice_holder_translation_local]: translate the locally
    Lipschitzian map in Federer 4.3.10, p. 447, using 2.2.7, p. 64. *)
Lemma slice_holder_translation_local (R : realType) n (d : R_n R n) :
  let T := real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)) in
  @is_locally_metric_lipschitz R T T setT (euclidean_translation d).
Proof.
move=> T; apply: metric_lipschitz_is_local.
apply: (@metric_lipschitz_of_bound R T T setT (euclidean_translation d) 1).
split; first exact: ler01.
by move=> x y _ _; rewrite slice_holder_translation_distance mul1r.
Qed.

Section SliceHolderTranslation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N n k : nat.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable f : X -> Y.
Hypothesis hf : @is_locally_metric_lipschitz R XT YT U f.
Variable d : Y.
Local Notation tau := (@euclidean_translation R n d).
Local Notation hTau := (@slice_holder_translation_local R n d).
Local Notation g := (fun x : X => tau (f x)).
Local Notation hg := (@metric_local_lipschitz_composition R XT YT YT U setT
  f tau (fun _ _ => Logic.I) hf hTau).
Local Notation C m := (@current_space R h2 N U hU m).
Local Notation Flat m := (@is_flat_current R h2 N m U hU).
Local Notation Slice f hf T hT := (@map_slice R h2 N n k U hU f hf T hT).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).

(** Source for [slice_holder_translation_least]: the two maps in
    Federer 4.3.10, p. 447, have the same least Lipschitz constant
    on the compact index, by the isometry of target translations. *)
Lemma slice_holder_translation_least (K : set XT) (L : R) :
  @is_least_metric_lipschitz_constant R XT YT K f L ->
  @is_least_metric_lipschitz_constant R XT YT K g L.
Proof.
move=> hL; constructor.
- split; first exact: (least_metric_lipschitz_bound hL).1.
  move=> x y hx hy; rewrite slice_holder_translation_distance.
  exact: (least_metric_lipschitz_bound hL).2 x y hx hy.
- move=> M [hM hB]; apply: (least_metric_lipschitz_minimal hL); split=> // x y hx hy.
  by have h := hB x y hx hy; rewrite slice_holder_translation_distance in h.
Qed.

(** Source for [slice_holder_translated_slice]: the translated slice
    in the proof of Federer 4.3.10, p. 447, follows from 4.3.2(6),
    pp. 438–439. The differential is the identity by 4.1.18,
    pp. 374–375, with determinant one by 1.3.4, p. 16. *)
Lemma slice_holder_translated_slice (T : C (k+n)) (hT : Flat (k+n) T) :
  measure_almost_everywhere Leb
    [set z | Slice g hg T hT z = Slice f hf T hT (z-d)].
Proof.
have h := @federer_4_3_2_6 R h2 N n k U hU f hf tau hTau T hT.
apply: (measure_almost_everywhere_mono hLeb _ h)=> z [F [D [hF hD hOff hSum]]].
have hTauz : tau (z-d) = z by rewrite /euclidean_translation addrC subrK.
have hSingle x : x \in F -> x = z-d.
  move=> hx; have he := hF x hx.
  have he' := congr1 (fun y : Y => y-d) he.
  by rewrite /tau /euclidean_translation (addrC d x) addrK in he'.
change (Slice g hg T hT z = Slice f hf T hT (z-d)).
case: (boolP ((z-d) \in F))=> hz.
- have hFE : F = [fset (z-d)]%fset.
    apply/fsetP=> x; rewrite in_fset1; apply/idP/idP.
    + by move=> hx; apply/eqP; exact: hSingle x hx.
    + by move/eqP=> ->.
  have hDer := hD (z-d) hTauz.
  have hId := @current_translation_differential R n d (z-d).
  have he := norm_differential_unique hNY hNY hDer hId.
  have hDet : @euclidean_det R n (hom_as_linear (D (z-d))) = 1.
    rewrite he -(@euclidean_det_id R n) /euclidean_det.
    by apply: det_ext=> x.
  by rewrite hSum hFE big_seq_fset1 hDet sgr1 scale1r.
- have hFE : F = fset0.
    apply/fsetP=> x.
    have hx : x \notin F.
      apply/negP=> hx.
      by move: hz; rewrite -(hSingle x hx) hx.
    by rewrite (negbTE hx) in_fset0.
  by rewrite hSum hFE big_seq_fset0 (hOff (z-d) hTauz hz).
Qed.
End SliceHolderTranslation.
