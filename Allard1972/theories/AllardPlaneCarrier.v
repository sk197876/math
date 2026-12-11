(** Allard (1972), proof of 6.3, pp. 457–458. The
    planes and disks in the projection argument are
    rectifiable with the Hausdorff measure of 2.8(5).
    The plane varifold has a constant tangent coordinate. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  InnerNormedTopology InnerNormInequalities HilbertFormCompactness NormMetric Hom FiniteCoordinates
  NormMetricScaleContinuity HausdorffMeasure HausdorffClosedCoverAgreement MeasureUP MeasureBasic MeasureRestriction
  MeasureAlmostUP MeasureAlmostBasic
  TopologicalBorel BorelRegularMeasureUP RectifiableSetUP RectifiableElementary
  MeasureRectifiableSubset MeasureApproximateTangentUP MeasureApproximateTangentBasic
  MetricDensities MetricDensityZero MetricDensityZeroPowerMass MetricClosedBalls CoveringFamilyUP CoveringFamilyLaws
  CompactMetricBounded CompactSetDistanceProfile PartialFunctionUP PartialFunctionBasic PartialFunctionSourceRestriction
  PartialMetricLipschitz MeasurePushforward TangentConeUP GrassmannDimensionInclusion
  ModuleQuotient GrassmannSubspaces.
From Allard Require Import AllardGrassmann AllardRectifiableVarifolds AllardSetVarifold
  AllardOrthogonalProjectors AllardProjectionGapDecomposition AllardGrassmannSubspaces
  AllardPlaneDiskVolume.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Local Lemma allard_isometric_disk_rectifiable (R : realType) (n k : nat) (r : R)
    (s : inner_metric_space (@euclidean_inner_productP R k) ->
         inner_metric_space (@euclidean_inner_productP R n)) :
  (0 < k)%N -> 0 <= r -> (forall x y, mdist (s x) (s y) = mdist x y) ->
  is_m_rectifiable k (s @` metric_closed_ball (0 : inner_metric_space (@euclidean_inner_productP R k)) r).
Proof.
case: k s=> [|k] // s _ r0 isometry.
pose A := metric_closed_ball (0 : inner_metric_space (@euclidean_inner_productP R k.+1)) r.
pose f := partial_function_source_restrict A (partial_function_total s).
exists f; split.
- rewrite /f partial_function_source_restrict_domain partial_function_total_domain setIT.
  exact: covering_closed_ball_bounded r0.
- split.
  + exists 1; split; first exact: ler01.
    by move=> x y z w [_ <-] [_ <-]; rewrite isometry mul1r.
  + apply/seteqP; split=> x.
    * by move=> [y [hy <-]]; exists y.
    * by move=> [y hy <-]; exists y.
Qed.

Section PlaneCarrier.
Variables (R : realType) (n k : nat).
Local Notation IP t := (@euclidean_inner_productP R t).
Local Notation E t := (R_n R t).
Local Notation X t := (inner_metric_space (IP t)).
Local Notation N := (inner_norm (IP n)).
Local Notation hN := (inner_norm_real_norm (IP n)).
Local Notation XN := (real_norm_metric_space hN).
Variable T : projection_grassmann R n k.
Local Notation P := (set_val T : Hom (E n) (E n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation F := [set x : X n | P x = x].
Local Notation disk r := (F `&` metric_closed_ball (0 : X n) r).
Local Notation H := (@hausdorff_measure R (X n) k).
Local Notation tau := (@approximate_tangent_plane R n k).

Let projector := projection_grassmannP T.
Let idempotent := orthogonal_projector_idempotent projector.
Let symmetric := orthogonal_projector_symmetric projector.

Lemma allard_plane_carrier_closed : closed F.
Proof.
apply: (@closed_equalizer (X n) (X n) (fun x => (P x : X n)) id
  (@metric_hausdorff R (X n))); last by move=> x; exact: cvg_id.
apply: (@metric_fixed_lipschitz_continuous R (X n) (X n) _ 1 ler01)=> x y.
rewrite !inner_metric_distanceE mul1r -linearB.
exact: (allard_projector_nonexpansion idempotent symmetric _).1.
Qed.

Lemma allard_plane_disk_rectifiable r :
  (0 < k)%N -> 0 < r -> is_measure_m_rectifiable H k (disk r).
Proof.
move=> k0 r0.
have [s [a [_ isometry _ _ coords]]] := allard_plane_isometric_coordinates T.
have rectifiable_disk : is_m_rectifiable k (disk r).
  rewrite -(@coords (fun t => t <= r)).
  exact: (@allard_isometric_disk_rectifiable R n k r s k0 (ltW r0) isometry).
have [open_mass closed_mass] := allard_plane_disk_volume T r0.
split; last by rewrite closed_mass ltey.
split; first exact: hausdorff_measure_is_measure.
exists (disk r); split; first exact: rectifiable_countably_rectifiable rectifiable_disk.
by rewrite /measure_almost_included setDv (measure_empty (@hausdorff_measure_is_measure R (X n) k)).
Qed.

Theorem allard_plane_carrier_rectifiable : (0 < k)%N -> @is_locally_rectifiable_set R n k F.
Proof.
move=> k0; split.
- exact: (borel_regular_borel_measurable (@hausdorff_measure_is_measure R (X n) k)
    (@hausdorff_measure_borel_regular R (X n) k) (closed_borel_set allard_plane_carrier_closed)).
- move=> B compact_B.
  case: (pselect (B !=set0))=> [nonempty|empty].
  + pose C : compact_metric_set (X n) := exist _ B (mem_set (conj compact_B nonempty)).
    have [r [r0 contains]] := compact_metric_set_ball_bound C (0 : X n).
    apply: (measure_rectifiable_subset _ (allard_plane_disk_rectifiable k0 r0)).
    by move=> x [Fx Bx]; split=> //; exact: contains.
  + apply: (measure_rectifiable_subset _ (allard_plane_disk_rectifiable k0 ltr01)).
    by move=> x [_ Bx]; exfalso; apply: empty; exists x.
Qed.

Local Lemma allard_plane_tangent_subset (a : X n) : F a -> norm_tangent_cone N F a `<=` F.
Proof.
move=> Fa v tangent_v; apply: contrapT=> not_fixed.
have positive : 0 < N (P v-v).
  by rewrite lt_neqAle inner_norm_nonnegative andbT eq_sym inner_norm_eq0 subr_eq0; apply/eqP.
have e0 : 0 < N (P v-v)/2 by rewrite divr_gt0 // ltr0n.
have [x [t [Fx [_ [_ nearby]]]]] := tangent_v _ e0.
pose w := t *: (x-a).
have fixed_w : P w = w.
  have Px : P x = x := Fx.
  have Pa : P a = a := Fa.
  rewrite /w linearZ linearB.
  by change (t *: (P x-P a) = t *: (x-a)); rewrite Px Pa.
have decomposition : P v-v = P (v-w)+(w-v).
  rewrite [P (v-w)]linearB.
  change (P v-v = (P v-P w)+(w-v)).
  by rewrite fixed_w -addrA [(-w+(w-v))]addrA addNr add0r.
have lower := @inner_norm_triangle R (E n) (@euclidean_inner_product R n) (IP n) (P (v-w)) (w-v).
rewrite -decomposition in lower.
have contraction := (allard_projector_nonexpansion idempotent symmetric (v-w)).1.
rewrite -[N (v-w)]inner_normN opprB in contraction.
change (is_true (N (w-v) < N (P v-v)/2)) in nearby.
lra.
Qed.

Theorem allard_plane_varifold_graph (B : set (X n)) :
  @is_locally_rectifiable_set R n k B -> B `<=` F ->
  @set_varifold R n k B =
    measure_pushforward (fun x : X n => ((x,T) : GB)) (measure_restrict H B).
Proof.
move=> rectifiable_B B_F.
have hH := @hausdorff_measure_is_measure R (X n) k.
have plane_B := @set_approximate_tangent_plane_ae R n k B rectifiable_B.
have h_restrict : is_measure (measure_restrict H B) := measure_restrict_is_measure hH B.
have null_off : measure_restrict H B (~` F) = 0%E.
  rewrite /measure_restrict (_ : B `&` ~` F = set0); first exact: measure_empty hH.
  by apply/seteqP; split=> x // [Bx not_F]; exfalso; exact: not_F (B_F x Bx).
apply: set_varifold_pushforward.
apply: (measure_null_subset hH _ plane_B)=> x [Bx disagree]; split=> //.
move=> [S plane_S]; apply: disagree; exists T; split; last by [].
have null_density := @null_set_metric_density_zero R XN k (measure_restrict H B) (~` F) x h_restrict null_off.
have cone_subset := @measure_approximate_tangent_ordinary R (E n) N hN (measure_restrict H B) k x F null_density.
pose img_S := orthogonal_projector_image (projection_grassmannP S).
pose img_T := orthogonal_projector_image projector.
have image_inclusion v : grassmann_val img_S v -> grassmann_val img_T v.
  move=> v_S; have cone := (approximate_tangent_planeE _ _ _).1 plane_S.
  have in_cone : measure_approximate_tangent_cone hN (measure_restrict H B) k x v.
    rewrite cone; change (exists w : E n, (set_val S : Hom (E n) (E n)) w = v).
    exact ((orthogonal_projector_imageE (projection_grassmannP S) v).1 v_S).
  have in_F := allard_plane_tangent_subset (B_F x Bx) (cone_subset v in_cone).
  by apply/(orthogonal_projector_imageE projector v); exists v.
apply/approximate_tangent_planeE; rewrite ((approximate_tangent_planeE _ _ _).1 plane_S).
apply/seteqP; split=> v hv.
- apply: (orthogonal_projector_imageE projector v).1.
  exact: image_inclusion v ((orthogonal_projector_imageE (projection_grassmannP S) v).2 hv).
- apply: (orthogonal_projector_imageE (projection_grassmannP S) v).1.
  exact: (grassmann_equal_dimension_inclusion image_inclusion v).2 ((orthogonal_projector_imageE projector v).2 hv).
Qed.

End PlaneCarrier.
