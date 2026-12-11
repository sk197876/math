(** Federer (1969), 4.5.9(12)–(13), p. 489. The height embedding
    induces the actual support-proper smooth pushforward. Projection
    is proper on the resulting support and recovers the base current. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormRegularity
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanBlockCoordinates EuclideanBlockLinearMaps CurrentCartesianAffineSlice
  CurrentEuclideanLinearSmooth CurrentMapDifferential CurrentSpaces
  CurrentProperSupport CurrentProperSupportMapAgreement
  CurrentInvertibleMapProperSupport CurrentOpenIdentitySmooth
  SmoothFormPullbackComposition CurrentCompositeProperness
  CurrentPushforwardSealed CurrentPushforwardMapAgreement
  CurrentPushforwardCompositionParameters CurrentLipschitzPushforwardSmooth
  CurrentPushforwardVariation CurrentIntegrationCriterion NormalTopSlab
  NormalTopSlabForm NormalTopCoefficient SubgraphGraphMap
  SubgraphHeightSliceGeometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphHeightEmbedMaps.
Variable R : realType.
Variable n : nat.
Local Notation N := (n + 1)%N.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R N).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation p := (@normal_top_projection R n).
Local Notation iota := (@euclidean_first_injection_map R n 1).
Variable s : R.
Local Notation q := (@subgraph_height_embed R n s).

(** Source for [subgraph_height_embed_smooth]: the fixed-height
    affine embedding in Federer 4.5.9(12), p. 489, is smooth by the
    Cartesian slice laws of 4.1.8, p. 360. *)
Lemma subgraph_height_embed_smooth : norm_class_all_orders hNZ hNX setT q.
Proof.
exact: (@current_cartesian_affine_slice_smooth R n 1 setT hV [ffun => s]).
Qed.

(** Source for [subgraph_height_embed_differential]: the exact
    differential of the original Delta_s of Federer 4.5.9(12),
    p. 489, is the first-block injection of 4.1.8, p. 360. *)
Lemma subgraph_height_embed_differential x :
  @current_map_differential R n N setT q x = iota.
Proof.
apply: current_map_differential_unique.
exact: (@current_cartesian_affine_slice_differential R n 1 setT hV
  [ffun => s] x Logic.I).
Qed.

(** Source for [subgraph_height_embed_image]: Delta_s maps the whole
    base to the whole ambient space in Federer 4.5.9(12), p. 489. *)
Definition subgraph_height_embed_image : forall x : Z, setT x -> setT (q x) :=
  fun _ _ => Logic.I.

(** Source for [subgraph_height_projection_smooth]: the original p in
    Federer 4.5.9(12)–(13), p. 489, is the linear first projection. *)
Lemma subgraph_height_projection_smooth : norm_class_all_orders hNX hNZ setT p.
Proof. exact: (@current_euclidean_linear_smooth R N n p setT hU). Qed.

(** Source for [subgraph_height_projection_differential]: the
    differential of p in Federer 4.5.9(13), p. 489, is precisely p. *)
Lemma subgraph_height_projection_differential y :
  @current_map_differential R N n setT p y = p.
Proof.
apply: current_map_differential_unique.
exact: (@current_euclidean_linear_differential R N n p setT hU y Logic.I).
Qed.

(** Source for [subgraph_height_projection_image]: the base and
    ambient domains of p in Federer 4.5.9(13), p. 489, are whole. *)
Definition subgraph_height_projection_image :
  forall y : X, setT y -> setT (p y) := fun _ _ => Logic.I.
End SubgraphHeightEmbedMaps.

Section SubgraphHeightEmbedPushforward.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Variable s : R.
Local Notation N := (n + 1)%N.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R N).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation p := (@normal_top_projection R n).
Local Notation q := (@subgraph_height_embed R n s).
Local Notation qImage := (@subgraph_height_embed_image R n s).
Local Notation pImage := (@subgraph_height_projection_image R n).
Local Notation qSmooth := (@subgraph_height_embed_smooth R n s).
Local Notation pSmooth := (@subgraph_height_projection_smooth R n).
Local Notation pqImage := (@current_smooth_composite_image R n N n
  setT setT setT q p qImage pImage).
Local Notation pqSmooth := (@current_smooth_composite_class R n N n
  setT setT q p qImage qSmooth pSmooth).
Local Notation idImage := (fun (x : Z) (hx : setT x) => hx).
Local Notation idSmooth := (@current_open_identity_smooth R n setT hV).
Variable Q : @current_space R h2 n setT hV m.

(** Source for [subgraph_height_identity_proper]: the whole-base
    identity supplies properness for p composed with Delta_s in the
    projection argument of Federer 4.5.9(13), p. 489. *)
Local Lemma subgraph_height_identity_proper :
  @is_current_proper_on_support R h2 n n m setT hV setT Q id idImage.
Proof.
apply: (@current_invertible_map_proper_on_support R h2 n n m setT setT
  hV Q id id idImage idImage) => //.
exact: norm_class_continuous (idSmooth 0%N).
Qed.

(** Source for [subgraph_height_composite_proper]: p composed with
    Delta_s is proper on the support of every base current, since it
    is the identity by Federer 4.5.9(12), p. 489. *)
Local Lemma subgraph_height_composite_proper :
  @is_current_proper_on_support R h2 n n m setT hV setT Q
    (fun x => p (q x)) pqImage.
Proof.
apply: (@current_proper_support_map_agreement R h2 n n m setT setT hV
  Q id (fun x => p (q x)) idImage pqImage _ subgraph_height_identity_proper).
by move=> x _; rewrite subgraph_height_embed_projection.
Qed.

(** Source for [subgraph_height_embed_proper]: Delta_s is proper
    on the actual support by composition properness in 4.1.7,
    p. 359, applied to the coordinate maps of 4.5.9(12), p. 489. *)
Definition subgraph_height_embed_proper :
    @is_current_proper_on_support R h2 n N m setT hV setT Q q qImage :=
  (@current_composite_support_properness R h2 n N n m
    setT setT setT hV q p qImage pImage qSmooth pSmooth Q
    subgraph_height_composite_proper).1.

(** Source for [subgraph_height_embed_pushforward]: the actual
    smooth support-proper image Delta_s#Q supplied by 4.1.7,
    p. 359, for the embedding of Federer 4.5.9(12), p. 489. *)
Definition subgraph_height_embed_pushforward :
    @current_space R h2 N setT hU m :=
  @CurrentPushforward.value R h2 n N m setT setT hV hU Q
    q qImage qSmooth subgraph_height_embed_proper.
Local Notation S := subgraph_height_embed_pushforward.

(** Source for [subgraph_height_embed_representable]: the image
    Delta_s#Q in Federer 4.5.9(13), p. 489, is locally represented
    by integration when Q is, by 4.1.7, p. 359. *)
Lemma subgraph_height_embed_representable :
  @is_integration_representable_current R h2 n m setT hV Q ->
  @is_integration_representable_current R h2 N m setT hU S.
Proof.
move=> hQ.
exact: (@current_pushforward_representable R h2 n N m setT setT hV hU
  Q hQ q qImage qSmooth subgraph_height_embed_proper).
Qed.

(** Source for [subgraph_height_projection_proper]: p is proper on
    the support of Delta_s#Q by 4.1.7, p. 359, since p composed with
    Delta_s is the identity in Federer 4.5.9(12), p. 489. *)
Lemma subgraph_height_projection_proper :
  @is_current_proper_on_support R h2 N n m setT hU setT S p pImage.
Proof.
exact: (@current_composite_pushed_support_proper R h2 n N n m
  setT setT setT hV hU q p qImage pImage qSmooth pSmooth Q
  subgraph_height_composite_proper).
Qed.

(** Source for [subgraph_height_embed_projected_current]: the actual
    p#(Delta_s#Q) equals Q, by the composition law of 4.1.7, p. 359,
    for the original maps of Federer 4.5.9(12)–(13), p. 489. *)
Lemma subgraph_height_embed_projected_current :
  @CurrentPushforward.value R h2 N n m setT setT hU hV S
    p pImage pSmooth subgraph_height_projection_proper = Q.
Proof.
rewrite -(@current_pushforward_composition_parameters R h2 n N n m
  setT setT setT hV hU hV q p qImage pImage qSmooth pSmooth Q
  subgraph_height_composite_proper subgraph_height_embed_proper
  subgraph_height_projection_proper).
rewrite (@current_pushforward_map_agreement R h2 n n m setT setT hV hV
  (fun x => p (q x)) id pqImage idImage pqSmooth idSmooth Q
  subgraph_height_composite_proper subgraph_height_identity_proper).
  exact: current_support_proper_identity_pushforward.
by move=> x _; rewrite subgraph_height_embed_projection.
Qed.
End SubgraphHeightEmbedPushforward.
