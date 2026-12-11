(** Federer (1969), 4.2.3, p. 400, postscript of the third
    proposition, the restriction step: under the hypotheses on
    L_1,...,L_mu and spt T of the third proposition, the restriction
    T restricted L_j(W) is rectifiable whenever T is rectifiable.
    On spt T the set L_j(W) agrees with the open set
    O_j=R^n minus [L_j(Bdry W) u U{L_i(Clos W): i<>j}], so
    T restricted L_j(W)=T restricted O_j (4.1.7, p. 356, and
    ||T||(R^n minus spt T)=0), and the restriction of a rectifiable
    current to an open set is rectifiable (package A,
    [rectifiable_current_open_restriction], from 4.1.28(5),
    p. 385). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  cardinality classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP RealMetricBackground NormMetric
  NormOpenTopology NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness InnerMetric GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct AffineMaps LipschitzUP LipschitzBasic
  MetricLocalLipschitzContinuity IsotropyGroupTopology CurrentDomain
  CurrentSpaces CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentMeasurableRestriction CurrentRestrictionAlmostSets CurrentRadonSupport
  CurrentSlicesUP DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP MeasureUP MeasureAlmostUP
  MeasureAlmostBasic TopologicalBorel EuclideanOpenCoordinateBoxUP
  ClosedCoordinateBoxConvex ClosedCoordinateBoxGeometry IntegralCurrentClassesUP
  AdmissibleDeformationRectifiableIndex FlatBoxRigidityBox.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FlatBoxOpenPiece.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables k n q : nat.
Local Notation m := k.+1.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation FullX := (fun _ : X => True).
Local Notation hFullX := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R n FullX).
Local Notation C := (@current_space R h2 n FullX hFullX m).
Local Notation spt := (@current_support R h2 n FullX hFullX m).
Variables a b : Y.
Variable W : set Y.
Hypothesis hW : @is_euclidean_open_coordinate_box R m a b W.
Variable L : 'I_q -> Y -> X.
Hypothesis hL : forall j, is_affine_map (L j).
Hypothesis hInj : forall j, injective (L j).
Local Notation ClW := (@closure YT W).
Hypothesis hDisj : forall j i, j != i -> L j @` W `&` L i @` ClW = set0.
Variable T : C.
Hypothesis hT : @is_integration_representable_current R h2 n m FullX hFullX T.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m FullX hFullX T hT).
Local Notation restr A hA :=
  (@current_measurable_restriction R h2 n m FullX hFullX T hT A hA).
Hypothesis hSupp : spt T `<=` \bigcup_j L j @` ClW.
Variable j : 'I_q.

Let hClCompact : @compact YT ClW.
Proof.
rewrite (proper_coordinate_box_closure hW).
exact: closed_coordinate_box_norm_compact.
Qed.

Let hBdCompact : @compact YT (ClW `\` W).
Proof.
apply: (subclosed_compact _ hClCompact); last by move=> y [].
rewrite setDE; apply: closedI; first exact: closed_closure.
exact: open_closedC (flat_box_open hW).
Qed.

Let hImageClosed i (A : set Y) : @compact YT A -> @closed XT (L i @` A).
Proof.
move=> hA; apply: (compact_closed (@metric_hausdorff R XT)).
have hC : continuous (L i : YT -> XT) := metric_local_lipschitz_continuous_whole
  (@flat_box_affine_local R m n (L i) (@hL i)).
exact: (@continuous_compact YT XT (L i) A (continuous_subspaceT hC) hA).
Qed.

Let D (i : 'I_q) : set X :=
  if i == j then L j @` (ClW `\` W) else L i @` ClW.

Let O : set X := ~` \bigcup_i D i.

Let hDClosed : @closed XT (\bigcup_i D i).
Proof.
apply: closed_bigcup; first exact: finite_finset.
move=> i _; rewrite /D; case: (i == j); apply: hImageClosed.
  exact: hBdCompact.
exact: hClCompact.
Qed.

Let hO : @open XT O := closed_openC hDClosed.

Let hOm : measure_measurable mu [set z : UT | O (set_val z)].
Proof.
apply: current_slice_borel_set_measurable.
apply: (@borel_set_complement _ [set z : UT | (\bigcup_i D i) (set_val z)]).
apply: closed_borel_set.
exact: (@continuous_closedP UT XT set_val).1
  (@set_type_val_continuous XT FullX) _ hDClosed.
Qed.

(** Source for [flat_box_open_piece_agreement]: on spt T the set
    L_j(W) agrees with O_j=R^n minus
    [L_j(Bdry W) u U{L_i(Clos W): i<>j}], Federer 4.2.3, p. 400. *)
Lemma flat_box_open_piece_agreement (x : X) :
  spt T x -> (L j @` W) x <-> O x.
Proof.
move=> hx; split.
  move=> [y hy hyx] [i _]; rewrite /D; case: eqP=> [_|/eqP hij].
    move=> [y' [_ hy'] hy'x]; apply: hy'.
    by have -> : y' = y by apply: (@hInj j); rewrite hy'x hyx.
  move=> hxi; have hji : j != i by rewrite eq_sym.
  have : (L j @` W `&` L i @` ClW) x by split=> //; exists y.
  by rewrite (hDisj hji).
move=> hOx; have [i _ [y hy hyx]] := hSupp hx.
case: (eqVneq i j)=> [hij|hij]; last first.
  by exfalso; apply: hOx; exists i=> //; rewrite /D (negbTE hij); exists y.
subst i; exists y=> //; apply: contrapT=> hyW.
by apply: hOx; exists j=> //; rewrite /D eqxx; exists y.
Qed.

(** Source for [flat_box_open_piece_restriction]: T restricted
    L_j(W)=T restricted O_j, Federer 4.1.7, p. 356, because
    ||T||(R^n minus spt T)=0. *)
Lemma flat_box_open_piece_restriction (A : set UT)
    (hA : measure_measurable mu A) :
  (forall z, A z <-> (L j @` W) (set_val z)) ->
  restr A hA = restr [set z : UT | O (set_val z)] hOm.
Proof.
move=> hAj; apply: current_measurable_restriction_almost_sets.
have hm := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m FullX hFullX T hT)).
apply: (measure_almost_everywhere_mono hm _
  (@current_radon_outside_support_null R h2 n m FullX hFullX T hT))=> z hz.
rewrite /= -(flat_box_open_piece_agreement hz); exact: hAj.
Qed.

(** Source for [flat_box_open_piece_rectifiable]: if T is
    rectifiable, then so is T restricted L_j(W), Federer 4.2.3,
    p. 400, postscript of the third proposition (by 4.1.28(5),
    p. 385). *)
Theorem flat_box_open_piece_rectifiable (A : set UT)
    (hA : measure_measurable mu A) :
  (forall z, A z <-> (L j @` W) (set_val z)) ->
  @is_rectifiable_current R h2 n FullX hFullX m T ->
  @is_rectifiable_current R h2 n FullX hFullX m (restr A hA).
Proof.
move=> hAj hRect; rewrite (flat_box_open_piece_restriction hA hAj).
exact: rectifiable_current_open_restriction hO hOm hRect.
Qed.
End FlatBoxOpenPiece.
