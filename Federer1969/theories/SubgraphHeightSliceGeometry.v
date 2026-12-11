(** Federer (1969), 4.5.9(12), pp. 483 and 489. The height embedding
    q_s(x) = (x,s) is isometric and has inverse p on its image. On one
    Lebesgue-conull set of base points, every height fibre of G has
    the indicator of the corresponding closed superlevel of f. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology num_normedtype.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanBlockCoordinates EuclideanBlockLinearMaps EuclideanBlockNorms
  EuclideanOneCoordinate
  FiniteCoordinates EuclideanCoordinateForms EuclideanScalarCoordinateMaps
  FiniteExteriorPowers
  AlgebraUP ExteriorAlgebra ExteriorGrading GradedComponents ExteriorMaps
  ExteriorHomogeneousProducts
  ExteriorAnticommutativity AlternatingForms AlternatingSum
  AlternatingProduct AlternatingUnit AlternatingZero Bilinear
  OneFormIdentification OneFormLinear
  OneFormProducts OneFormProductHead AnnihilatingBlockPairing LeftInterior
  CurrentCartesianVectorProduct CurrentCartesianCoordinateOrientation
  EuclideanMetricProduct EuclideanLebesgueDimensions EuclideanHausdorffLebesgue
  HausdorffMeasure HausdorffIsometricEmbedding InnerOwnNormTopology
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureAlmostUP MeasureAlmostBasic
  MeasureNullModification MeasurePushforward MeasureRestriction
  PartialFunctionPreimages RealMetricBackground
  CharacteristicFunctionUP CharacteristicFunctionSealed MeasurableFunctionUP
  SummableRealFunctionUP LipschitzUP NormalTopSlab NormalTopForms
  SubgraphCurrentHead SubgraphGraphMap SubgraphApproximateHeight
  SubgraphHeightSliceMap.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphHeightSliceGeometry.
Variable R : realType.
Variable n : nat.
Local Notation N := (n + 1)%N.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R N).
Local Notation IZ := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation IX := (inner_metric_space (@euclidean_inner_productP R N)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation EZ := (real_norm_metric_space hNZ).
Local Notation EX := (real_norm_metric_space hNX).
Local Notation p := (@normal_top_projection R n).
Local Notation Y := (@normal_top_height R n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation join := (@euclidean_block_join R n 1).
Local Notation iota := (@euclidean_first_injection_map R n 1).

(** Source for [subgraph_height_map_level]: target points of the
    R^1-valued height map correspond exactly to the real heights
    used in Federer 4.5.9(12), p. 489. *)
Lemma subgraph_height_map_level y s :
  @subgraph_height_map R n y = @euclidean_one_embed R s <-> Y y = s.
Proof.
split.
- move=> e.
  have h := congr1 (fun t : R_n R 1 => t ord0) e.
  by move: h; rewrite subgraph_height_map_value /euclidean_one_embed ffunE.
- move=> e; apply/ffunP=> i; rewrite (ord1 i).
  by rewrite subgraph_height_map_value e /euclidean_one_embed ffunE.
Qed.

(** Source for [subgraph_height_embed]: the affine embedding of
    Federer 4.5.9(12), p. 489, denoted Delta_s in the printed proof. *)
Definition subgraph_height_embed (s : R) : Z -> X :=
  subgraph_graph_map (fun _ : Z => s).

(** Source for [subgraph_height_embed_projection]: p o Delta_s is the
    identity, Federer 4.5.9(12), p. 489. *)
Lemma subgraph_height_embed_projection s :
  cancel (subgraph_height_embed s) p.
Proof. exact: subgraph_graph_projection. Qed.

(** Source for [subgraph_height_embed_height]: Delta_s maps all base
    points to height s by its formula in Federer 4.5.9(12), p. 489. *)
Lemma subgraph_height_embed_height s x : Y (subgraph_height_embed s x) = s.
Proof. exact: subgraph_graph_height. Qed.

(** Source for [subgraph_height_embed_inverse]: on the literal fibre
    of Y_{n+1}, Delta_s o p is the identity by the coordinate splitting
    of 2.6.5, p. 120, used in Federer 4.5.9(12), p. 489. *)
Lemma subgraph_height_embed_inverse s y :
  Y y = s -> subgraph_height_embed s (p y) = y.
Proof.
move=> <-.
exact: subgraph_join_split.
Qed.

(** Source for [subgraph_height_embed_difference]: the affine
    displacement of Delta_s in Federer 4.5.9(12), p. 489, is the
    canonical first-block injection of the displacement in the base. *)
Lemma subgraph_height_embed_difference s x y :
  subgraph_height_embed s x - subgraph_height_embed s y = iota (x - y).
Proof.
rewrite /subgraph_height_embed /subgraph_graph_map
  -euclidean_block_join_difference.
change (join (x - y, [ffun => s] - [ffun => s]) =
  join (x - y, (0 : R_n R 1))).
by rewrite subrr.
Qed.

(** Source for [subgraph_height_embed_isometry]: Delta_s preserves
    the original Euclidean distance, Federer 4.5.9(13), p. 489. *)
Lemma subgraph_height_embed_isometry s (x y : IZ) :
  @mdist R IX (subgraph_height_embed s x) (subgraph_height_embed s y) =
    mdist x y.
Proof.
rewrite !inner_metric_distanceE subgraph_height_embed_difference.
exact: euclidean_first_injection_norm.
Qed.

(** Source for [subgraph_height_embed_metric_lipschitz]: Delta_s is
    an isometry, Federer 4.5.9(13), p. 489, hence Lipschitz with
    constant one in the original norm presentation of the currents. *)
Lemma subgraph_height_embed_metric_lipschitz s :
  @is_metric_lipschitz R EZ EX setT (subgraph_height_embed s).
Proof.
exists 1; split; first exact: ltr01.
split; first exact: ler01.
move=> x y _ _.
rewrite !real_norm_metric_distanceE subgraph_height_embed_difference mul1r.
by rewrite euclidean_first_injection_norm.
Qed.

Variable f : Z -> R.
Local Notation G := (@subgraph_current_region R n f).
Local Notation upper := (@subgraph_current_upper R n f).

(** Source for [subgraph_height_fibre]: the intersection of G with
    the literal height fibre used in Federer 4.5.9(12), p. 489. *)
Definition subgraph_height_fibre (s : R) : set X :=
  G `&` [set y | Y y = s].

(** Source for [subgraph_height_superlevel]: the closed superlevel
    written {x : f(x) >= s} in Federer 4.5.9(12), p. 489. *)
Definition subgraph_height_superlevel (s : R) : set Z :=
  [set x | s <= f x].

(** Source for [subgraph_height_superlevel_measurable]: the
    superlevels in the characteristic currents of Federer 4.5.9(12),
    p. 489, are Lebesgue measurable by 2.3.2(2), p. 73. *)
Lemma subgraph_height_superlevel_measurable s :
  is_measure_measurable_function Leb (real_total_integrand f) ->
  measure_measurable Leb (subgraph_height_superlevel s).
Proof.
move/subgraph_measurable_real_function => hf.
have hOpen := @open_lt R s.
have hm := measurable_function_open_preimage hf hOpen.
rewrite partial_function_total_preimage in hm.
have e : subgraph_height_superlevel s =
    ~` [set x : IZ | f x < s].
  apply/seteqP; split=> x.
  - change (s <= f x -> ~ (f x < s)).
    by move=> hx; rewrite ltNge hx.
  - change (~ (f x < s) -> s <= f x).
    by move=> hx; rewrite leNgt; apply/negP.
by rewrite e; exact: measure_measurable_complement hm.
Qed.

(** Source for [subgraph_height_fibre_preimage]: over a point where
    the approximate upper limit is f(x), the fibre condition of
    Federer 4.5.9(12), p. 489, is exactly s <= f(x). *)
Lemma subgraph_height_fibre_preimage s x :
  upper x = (f x)%:E ->
  subgraph_height_fibre s (subgraph_height_embed s x) <->
  subgraph_height_superlevel s x.
Proof.
move=> hUpper.
change (((Y (subgraph_height_embed s x))%:E <=
  upper (p (subgraph_height_embed s x)))%E /\
  Y (subgraph_height_embed s x) = s <-> s <= f x).
by rewrite !subgraph_height_embed_height subgraph_height_embed_projection
  hUpper lee_fin; split=> [ [] | ].
Qed.

(** Source for [subgraph_height_fibre_base_almost]: the single
    Lebesgue-conull domain from 2.9.13, p. 159, identifies the base
    fibre with {f >= s} for every height in Federer 4.5.9(12), p. 489. *)
Lemma subgraph_height_fibre_base_almost :
  is_measure_measurable_function Leb (real_total_integrand f) ->
  measure_almost_everywhere Leb [set x | forall s : R,
    subgraph_height_fibre s (subgraph_height_embed s x) <->
    subgraph_height_superlevel s x].
Proof.
move=> hf.
apply: (measure_almost_everywhere_mono (euclidean_lebesgue_is_measure R n)
  _ (subgraph_approximate_upper_almost_equal hf)) => x hx s.
exact: subgraph_height_fibre_preimage s x hx.
Qed.

(** Source for [subgraph_height_fibre_base_indicator_almost]:
    the two characteristic functions in the fibre identification of
    Federer 4.5.9(12), p. 489, agree for Lebesgue-almost all base
    points, simultaneously for every literal s. *)
Lemma subgraph_height_fibre_base_indicator_almost :
  is_measure_measurable_function Leb (real_total_integrand f) ->
  measure_almost_everywhere Leb [set x | forall s : R,
    @CharacteristicFunction.value R Z
      (subgraph_height_embed s @^-1` subgraph_height_fibre s) x =
    @CharacteristicFunction.value R Z (subgraph_height_superlevel s) x].
Proof.
move=> hf.
apply: (measure_almost_everywhere_mono (euclidean_lebesgue_is_measure R n)
  _ (subgraph_height_fibre_base_almost hf)) => x hx s.
pose A := subgraph_height_embed s @^-1` subgraph_height_fibre s.
pose B := subgraph_height_superlevel s.
case: (pselect (A x)) => hA.
  by rewrite (characteristic_on_set (@CharacteristicFunction.laws R Z A) hA)
    (characteristic_on_set (@CharacteristicFunction.laws R Z B) ((hx s).1 hA)).
have hB : ~ B x by move=> h; exact: hA ((hx s).2 h).
by rewrite (characteristic_off_set (@CharacteristicFunction.laws R Z A) hA)
  (characteristic_off_set (@CharacteristicFunction.laws R Z B) hB).
Qed.

(** Source for [subgraph_height_fibre_isometric_measure]: the
    measure in the height slice of Federer 4.5.9(12), p. 489, is the
    isometric image of L^n restricted to {f >= s}. The equality
    retains every ambient test set and every height s. *)
Lemma subgraph_height_fibre_isometric_measure s (A : set X) :
  is_measure_measurable_function Leb (real_total_integrand f) ->
  @hausdorff_measure R EX n (A `&` subgraph_height_fibre s) =
    Leb ((subgraph_height_embed s @^-1` A) `&` subgraph_height_superlevel s).
Proof.
move=> hf.
pose q := subgraph_height_embed s.
pose B := q @^-1` (A `&` subgraph_height_fibre s).
have eImage : q @` B = A `&` subgraph_height_fibre s.
  apply/seteqP; split.
  - by move=> y [x hx <-].
  - move=> y hy; have e : q (p y) = y := subgraph_height_embed_inverse hy.2.2.
    by exists (p y); [rewrite /B /= e | exact: e].
have hH := @hausdorff_isometric_embedding_invariance R IZ IX q p
  (subgraph_height_embed_projection s) (subgraph_height_embed_isometry s) n B.
rewrite eImage in hH.
rewrite inner_own_norm_hausdorff hH
  (@euclidean_hausdorff_spherical_lebesgue R n B).1.
pose E := ~` [set x | forall t : R,
  subgraph_height_fibre t (subgraph_height_embed t x) <->
  subgraph_height_superlevel t x].
have hE : Leb E = 0%E := subgraph_height_fibre_base_almost hf.
apply: (@measure_null_modification_value R Z Leb
  (euclidean_lebesgue_is_measure R n) _ _ E hE) => x hx.
have hConull : forall t : R, subgraph_height_fibre t (subgraph_height_embed t x)
    <-> subgraph_height_superlevel t x.
  apply: contrapT => hn; exact: hx hn.
change (A (q x) /\ subgraph_height_fibre s (q x) <->
  A (q x) /\ subgraph_height_superlevel s x).
by rewrite (hConull s).
Qed.
(** Source for [subgraph_height_fibre_measure_pushforward]: the
    restricted Hausdorff measure in Federer 4.5.9(12), p. 489, is
    the literal image of the corresponding Lebesgue restriction. *)
Lemma subgraph_height_fibre_measure_pushforward s :
  is_measure_measurable_function Leb (real_total_integrand f) ->
  measure_restrict (@hausdorff_measure R EX n) (subgraph_height_fibre s) =
  measure_pushforward (subgraph_height_embed s)
    (measure_restrict Leb (subgraph_height_superlevel s)).
Proof.
move=> hf; apply: funext=> A.
rewrite /measure_restrict /measure_pushforward
  (setIC (subgraph_height_fibre s) A)
  (setIC (subgraph_height_superlevel s) (subgraph_height_embed s @^-1` A)).
exact: subgraph_height_fibre_isometric_measure A hf.
Qed.
End SubgraphHeightSliceGeometry.
