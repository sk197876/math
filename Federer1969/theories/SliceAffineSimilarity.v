(** Federer (1969), 4.3.14, p. 453, and 4.3.15, p. 455.
    The positive similarities used in the two scalar slice laws. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom TensorUP RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormClassOneUP NormOpenDomainLaws NormAffineDilationDifferentials
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanAdditiveGroup FiniteCoordinates LipschitzUP LipschitzBasic
  CurrentSpaces CurrentDilation CurrentTranslations CurrentProperSupport
  CurrentInvertibleMapProperSupport CurrentPushforwardSealed
  SmoothFormPullbackComposition EuclideanLebesgueDimensions
  EuclideanDilationPushforward EuclideanLebesgueTranslation
  MeasureScaleIntegral MeasurePushforward ExteriorMaps ExteriorMapScaling
  ExteriorDeterminant EuclideanLinearMaps.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceAffineSimilarity.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hN).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) => norm_full_domain_interior N x).
Local Notation wholeImage := (fun (_ : X) (_ : True) => Logic.I).
Variables a : R.
Variable b : X.

(** Source for [slice_affine_similarity]: the scaling of the radial
    target in Federer 4.3.14, p. 453, and the axial translation in
    4.3.15, p. 455. The common affine map uses both parameters. *)
Definition slice_affine_similarity (x : X) := a *: x + b.

Local Notation G := slice_affine_similarity.
Local Notation Gi := (fun x : X => a^-1 *: (x - b)).

Lemma slice_affine_similarity_cancel (ha : 0 < a) : cancel G Gi.
Proof.
by move=> x; rewrite /slice_affine_similarity addrK scalerA mulVf ?scale1r // gt_eqF.
Qed.

Lemma slice_affine_similarity_cancel_inv (ha : 0 < a) : cancel Gi G.
Proof.
by move=> x; rewrite /slice_affine_similarity scalerA mulfV ?scale1r ?subrK // gt_eqF.
Qed.

(** Source for [slice_affine_similarity_bound]: the Euclidean
    distance rescales in the definition of a Lipschitz map in
    Federer 2.2.7, pp. 63–64, for the maps in 4.3.14, p. 453. *)
Lemma slice_affine_similarity_bound (ha : 0 < a) :
  @is_metric_lipschitz_bound R XT XT Full G a.
Proof.
split; first exact: ltW ha.
move=> x y _ _.
change (N (G x - G y) <= a * N (x - y)).
by rewrite /slice_affine_similarity opprD addrACA subrr addr0
  -scalerBr (real_seminorm_scale hN.1) (gtr0_norm ha).
Qed.

Lemma slice_affine_similarity_lipschitz (ha : 0 < a) :
  @is_metric_lipschitz R XT XT Full G.
Proof. by exists a; split=> //; exact: slice_affine_similarity_bound ha. Qed.

Lemma slice_affine_similarity_local (ha : 0 < a) :
  @is_locally_metric_lipschitz R XT XT Full G.
Proof. exact: metric_lipschitz_is_local (slice_affine_similarity_lipschitz ha). Defined.

Lemma slice_affine_similarity_smooth : norm_class_all_orders hN hN Full G.
Proof.
have h := @current_smooth_composite_class R n n n Full Full
  (current_dilation_map a) (@euclidean_translation R n b)
  wholeImage (@current_dilation_smooth R n a) (@current_translation_smooth R n b).
have he : G = (fun x => euclidean_translation b (current_dilation_map a x)).
  by apply: funext=> x; rewrite /slice_affine_similarity /euclidean_translation
    current_dilation_mapE addrC.
by rewrite he.
Qed.

Lemma slice_affine_similarity_inverse_class_zero : norm_class_zero N N Full Gi.
Proof.
have h := @current_smooth_composite_class R n n n Full Full
  (@euclidean_translation R n (-b)) (current_dilation_map a^-1)
  wholeImage (@current_translation_smooth R n (-b)) (@current_dilation_smooth R n a^-1).
have he : Gi = (fun x => current_dilation_map a^-1 (euclidean_translation (-b) x)).
  by apply: funext=> x; rewrite current_dilation_mapE /euclidean_translation addrC.
rewrite he.
exact: norm_class_continuous (h 0%N).
Qed.

(** Source for [slice_affine_similarity_lebesgue]: positive dilation
    and translation of Lebesgue measure in Federer 2.7.16, pp. 134–135,
    used on the one-dimensional balls of 4.3.14, p. 453. *)
Lemma slice_affine_similarity_lebesgue (ha : 0 < a) :
  measure_pushforward G (@euclidean_lebesgue_measure R n) =
    measure_scale (a^-1 ^+ n) (@euclidean_lebesgue_measure R n).
Proof.
have hInv : 0<a^-1 by rewrite invr_gt0.
have hDil := @euclidean_inverse_dilation_pushforward R n a^-1 hInv.
rewrite invrK in hDil.
have hTrans := @euclidean_lebesgue_translation_pushforward R n b.
apply: funext=> A.
have hEq : G @^-1` A = (fun x => a *: x) @^-1` (@euclidean_translation R n b @^-1` A).
  apply: funext=> x; apply: propext.
  change (A (a *: x + b) <-> A (b + a *: x)).
  by rewrite [b + a *: x]addrC.
rewrite /measure_pushforward hEq.
change ((measure_pushforward (fun x : X => a *: x) (@euclidean_lebesgue_measure R n))
    (@euclidean_translation R n b @^-1` A) =
  measure_scale (a^-1 ^+ n) (@euclidean_lebesgue_measure R n) A).
rewrite hDil /measure_scale.
have h := congr1 (fun mu : set X -> \bar R => mu A) hTrans.
rewrite /measure_pushforward in h.
by rewrite h.
Qed.

Variable h2 : (1 + 1 : R) != 0.

(** Source for [slice_affine_similarity_proper]: the affine maps of
    Federer 4.3.14, p. 453, and 4.3.15, p. 455, act on the original
    currents by the support-proper image in 4.1.7, p. 359. *)
Lemma slice_affine_similarity_proper (ha : 0 < a) m
    (T : @current_space R h2 n Full hFull m) :
  @is_current_proper_on_support R h2 n n m Full hFull Full T G wholeImage.
Proof.
apply: (@current_invertible_map_proper_on_support R h2 n n m Full Full hFull T G Gi).
- by [].
- by move=> x _; apply: slice_affine_similarity_cancel.
- by move=> x _; apply: slice_affine_similarity_cancel_inv.
- exact: slice_affine_similarity_inverse_class_zero.
Qed.

Definition slice_affine_similarity_push (ha : 0 < a) m
    (T : @current_space R h2 n Full hFull m) :=
  @CurrentPushforward.value R h2 n n m Full Full hFull hFull T G wholeImage
    slice_affine_similarity_smooth (@slice_affine_similarity_proper ha m T).
End SliceAffineSimilarity.

(** Source for [slice_affine_similarity_line_det]: the positive
    determinant of Dg in Federer 4.3.14, p. 453, from the top
    exterior-power definition of 1.3.4, pp. 15–16. *)
Lemma slice_affine_similarity_line_det (R : realType) (a : R) :
  @euclidean_det R 1 (hom_as_linear (@current_dilation_hom R 1 a)) = a.
Proof.
pose Y := R_n R 1.
pose L := hom_as_linear (@current_dilation_hom R 1 a).
pose e := @coordinate_basis R 1.
pose he := @coordinate_basisP R 1.
pose top := @top_vector R 1 Y e.
have hScale : forall x : Y, L x = a *: linear_id Y x.
  by move=> x; change (@current_dilation_map R 1 a x = a *: x); rewrite current_dilation_mapE.
have hTop := @exterior_power_map_scale R Y Y (linear_id Y) L a hScale 1 top.
rewrite exterior_power_map_identity expr1 in hTop.
rewrite /euclidean_det /det -/L -/top hTop linearZ_LR top_coordinateE.
change (a * 1 = a).
exact: mulr1.
Qed.
