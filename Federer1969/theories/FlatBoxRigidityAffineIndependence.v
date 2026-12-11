(** Federer (1969), 4.2.3, p. 400, third proposition, supporting its
    postscript: the currents L_j#([a_1,b_1] x ... x [a_m,b_m]),
    j=1,...,mu, are linearly independent, so the real numbers
    r_1,...,r_mu of the third proposition are unique.  Each
    L_j#([a_1,b_1] x ... x [a_m,b_m]) is a nonzero flat current of
    finite mass supported in L_j(Clos W) (4.1.14, p. 371; g_j# of it
    is E^m restricted W for an affine left inverse g_j); by the first
    proposition its support meets the open set
    O_j=R^n minus [L_j(Bdry W) u U{L_i(Clos W): i<>j}], and a test form
    supported in O_j separates the j-th summand from the others. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  cardinality classical_sets reals constructive_ereal ereal topology
  num_normedtype lra.
From Federer Require Import Hom ModuleQuotient RealNormUP RealMetricBackground
  NormMetric NormOpenTopology NormDifferentialUP NormOpenDomainLaws
  NormRegularity NormRegularityOperations NormClassOneUP
  NormLocalLipschitzScalarProduct InnerNorm HilbertFormCompactness InnerMetric
  GrassmannSubspaces GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct AffineMaps AffineSubspaceSpace
  AffinePlaneLipschitzSection EuclideanLinearRangePlane EuclideanLinearMaps
  EuclideanAffineSmooth LipschitzUP LipschitzBasic
  MetricLocalLipschitzContinuity MetricLocalLipschitzComposition
  IsotropyGroupTopology FunctionalSupportUP CurrentDomain CurrentSpaces
  CurrentBoundary CurrentBoundarySupport CurrentBoundarySquared
  CurrentSupportLinearUnion SmoothCompactSet FlatCurrentsUP FlatCurrentUnion
  CurrentLocallyFlatBoundary NormalCurrentsUP CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentMassSealed CurrentMassBasic
  CurrentMassFiniteAlgebra CurrentMassRepresentation
  CurrentFiniteMassRepresentation CurrentMeasurableRestriction
  CurrentMeasurableRestrictionVariation CurrentMeasurableFinitePartition
  CurrentSlicesUP CurrentSliceFlatLength CurrentLipschitzCompactImage
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzPushforwardBoundary CurrentFlatLipschitzComposition
  CurrentFlatIdentityPushforward CurrentFlatLipschitzSupportAgreement
  CurrentFlatPushforwardZero CurrentNormalLipschitzMassBound
  EuclideanFundamentalCurrent EuclideanCharacteristicRestriction
  ClassOneDomainNullImage
  EuclideanHausdorffLebesgue HausdorffMeasure
  DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureFiniteUnionBound TopologicalBorel
  EuclideanLebesgueDimensions EuclideanOpenCoordinateBoxUP
  EuclideanOpenCoordinateBoxMeasure ClosedCoordinateBoxConvex
  ClosedCoordinateBoxGeometry FlatBoxRigidityNull FlatBoxRigidityBoundaryMass
  FlatBoxRigiditySpace FlatBoxRigidityBox FlatBoxRigidityProduct
  FlatBoxRigidityAffine CurrentSupportLocalTest CurrentSupportAgreement
  CurrentSupportGeometry CurrentPointEvaluation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FlatBoxAffineBoxFacts.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables k n : nat.
Local Notation m := k.+1.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation FullX := (fun _ : X => True).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullX := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation hFullY := (fun (y : Y) (_ : True) =>
  @norm_full_domain_interior R Y NY y).
Variables a b : Y.
Variable W : set Y.
Hypothesis hW : @is_euclidean_open_coordinate_box R m a b W.
Hypothesis hWm : measure_measurable (@euclidean_lebesgue_measure R m) W.
Local Notation Q := (@euclidean_fundamental_restricted_current R h2 m W hWm).
Let hQSpace := @flat_box_product_space R h2 k a b W hW hWm.
Let hQFlat := proj1 hQSpace.
Variable L : Y -> X.
Hypothesis hL : is_affine_map L.
Hypothesis hInj : injective L.
Let hLLocal := @flat_box_affine_local R m n L hL.
Let hLImage (y : Y) (_ : FullY y) : FullX (L y) := Logic.I.
Local Notation B := (flat_box_affine_box_image h2 hW hWm hL).
Let hLaws := @CurrentFlatLipschitzPushforward.laws R h2 m n m FullY FullX
  hFullY hFullX L hLImage hLLocal Q hQFlat.

(** Source for [flat_box_affine_box_image_flat]:
    L#([a_1,b_1] x ... x [a_m,b_m]) is flat, Federer 4.1.14,
    p. 371. *)
Lemma flat_box_affine_box_image_flat :
  @is_flat_current R h2 n m FullX hFullX B.
Proof. exact: hLaws.1. Qed.

(** Source for [flat_box_affine_box_image_mass]:
    M(L#([a_1,b_1] x ... x [a_m,b_m]))<oo, Federer 4.1.14, p. 372. *)
Lemma flat_box_affine_box_image_mass :
  (@CurrentMass.value R h2 n m FullX hFullX B < +oo)%E.
Proof.
have [K hK] := hQFlat.
exact: (@current_flat_lipschitz_image_finite_mass R h2 m n m FullY FullX
  hFullY hFullX L hLImage hLLocal K Q _ hK hQSpace.2.1 (hLaws.2 K hK)).
Qed.

(** Source for [flat_box_affine_box_image_support]:
    spt L#([a_1,b_1] x ... x [a_m,b_m]) lies in L(Clos W), Federer
    4.1.14, p. 371, and 4.1.7, p. 356. *)
Lemma flat_box_affine_box_image_support :
  @current_support R h2 n FullX hFullX m B `<=` L @` @closure YT W.
Proof.
move=> x hx.
have [y hy <-] := current_flat_lipschitz_pushforward_support hx.
exists y=> //.
exact: (flat_box_restriction_support_closed (@closed_closure YT W)
  (fun z hz => @subset_closure YT W _ hz) hy).
Qed.

(** Source for [flat_box_affine_box_image_nonzero]:
    L#([a_1,b_1] x ... x [a_m,b_m])<>0, because g#L#(E^m restricted W)
    =E^m restricted W<>0 for an affine left inverse g of L, Federer
    4.1.14, p. 371. *)
Lemma flat_box_affine_box_image_nonzero : B <> 0.
Proof.
move=> hB0.
have [g [hg hgL]] := flat_box_affine_left_inverse hL hInj.
have hgLocal := @flat_box_affine_local R n m g hg.
pose hGImage (x : X) (_ : FullX x) : FullY (g x) := Logic.I.
pose hIdImage (y : Y) (_ : FullY y) : FullY y := Logic.I.
have hIdLocal := @flat_box_affine_local R m m (fun y => y)
  (linear_affine_map idfun).
pose hBF : @is_flat_current R h2 n m FullX hFullX B := hLaws.1.
have hEq : @CurrentFlatLipschitzPushforward.value R h2 n m m FullX FullY
    hFullX hFullY g hGImage hgLocal B hBF = Q.
  rewrite -(@current_flat_lipschitz_pushforward_composition R h2 m n m m
    FullY FullX FullY hFullY hFullX hFullY L g hLImage hGImage hLLocal
    hgLocal Q hQFlat).
  rewrite -[RHS](@current_flat_lipschitz_identity_pushforward R h2 m m
    FullY hFullY hIdImage hIdLocal Q hQFlat).
  apply: current_flat_lipschitz_support_agreement=> y _.
  exact: hgL.
have hZero := @flat_current_zero R h2 n m FullX hFullX.
rewrite (current_flat_lipschitz_pushforward_congruence _ _ _ _ hZero hB0)
  in hEq.
rewrite current_flat_lipschitz_pushforward_zero in hEq.
exact: (flat_box_product_nonzero hW (esym hEq)).
Qed.
End FlatBoxAffineBoxFacts.

Section FlatBoxAffineIndependence.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables k n q : nat.
Local Notation m := k.+1.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation FullX := (fun _ : X => True).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullX := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation hFullY := (fun (y : Y) (_ : True) =>
  @norm_full_domain_interior R Y NY y).
Local Notation spt := (@current_support R h2 n FullX hFullX m).
Variables a b : Y.
Variable W : set Y.
Hypothesis hW : @is_euclidean_open_coordinate_box R m a b W.
Hypothesis hWm : measure_measurable (@euclidean_lebesgue_measure R m) W.
Variable L : 'I_q -> Y -> X.
Hypothesis hL : forall j, is_affine_map (L j).
Hypothesis hInj : forall j, injective (L j).
Local Notation ClW := (@closure YT W).
Hypothesis hDisj : forall j i, j != i -> L j @` W `&` L i @` ClW = set0.
Local Notation B j := (flat_box_affine_box_image h2 hW hWm (@hL j)).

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

Let hBoundaryNull j : @hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m
    (L j @` (ClW `\` W)) = 0%E.
Proof.
have hOne := (@norm_class_firstP R Y X NY NX hNY hNX FullY (L j)).1
  (@euclidean_affine_map_smooth R m n FullY hFullY (L j) (@hL j) 1%N).
apply: (@class_one_domain_hausdorff_null_image R m n m FullY (ClW `\` W)
  (L j) hOne (fun _ _ => Logic.I)).
rewrite (euclidean_hausdorff_spherical_lebesgue _).1.
rewrite (proper_coordinate_box_closure hW).
exact: proper_coordinate_box_null_boundary hW.
Qed.

Variable j : 'I_q.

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

(** Source for [flat_box_affine_box_image_meets]: the support of
    L_j#([a_1,b_1] x ... x [a_m,b_m]) meets O_j, by the first
    proposition of Federer 4.2.3, p. 399. *)
Lemma flat_box_affine_box_image_meets : exists x, spt (B j) x /\ O x.
Proof.
apply: contrapT=> hNone.
have hSub : spt (B j) `<=` L j @` (ClW `\` W).
  move=> x hx.
  have [y hy hyx] := flat_box_affine_box_image_support hx.
  have hxD : (\bigcup_i D i) x.
    by apply: contrapT=> hxO; apply: hNone; exists x.
  have [i _] := hxD; rewrite /D; case: eqP=> [_ //|/eqP hij hxi].
  exists y=> //; split=> // hyW.
  have : (L j @` W `&` L i @` ClW) x by split=> //; exists y.
  by rewrite (hDisj (_ : j != i)) // eq_sym.
apply: (@flat_box_affine_box_image_nonzero R h2 k n a b W hW hWm (L j)
  (@hL j) (@hInj j)).
have hH := @hausdorff_measure_is_measure R
  (inner_metric_space (@euclidean_inner_productP R n)) m.
apply: (@federer_4_2_3_1 R h2 n m q (fun i => L i @` setT)
  (fun i => flat_box_affine_range_plane (@hL i) (@hInj i)) _
  (flat_box_affine_box_image_flat _ _ _ _)
  (flat_box_affine_box_image_mass _ _ _ _)).
  apply/eqP; rewrite eq_le (measure_nonnegative hH) andbT.
  by apply: le_trans (measure_mono hH hSub) _; rewrite hBoundaryNull.
move=> x hx; have [y _ hyx] := hSub x hx.
by exists j=> //; exists y.
Qed.

(** Source for [flat_box_affine_box_image_coefficient_zero]: if
    sum_i c_i L_i#([a_1,b_1] x ... x [a_m,b_m])=0, then c_j=0,
    Federer 4.2.3, p. 400 (4.1.7, p. 357). *)
Lemma flat_box_affine_box_image_coefficient_zero (c : 'I_q -> R) :
  \sum_i c i *: B i = 0 -> c j = 0.
Proof.
move=> hSum.
have [x [hx hOx]] := flat_box_affine_box_image_meets.
have [phi [hphi hNonzero]] := @current_support_local_nonzero_test R h2 n m
  FullX hFullX (B j) x O hx (closed_openC hDClosed) hOx.
have hValue := congr1 (fun S => @current_value R h2 n FullX hFullX m S phi)
  hSum.
rewrite /= current_value_finite_sum (bigD1 j) //= big1 ?addr0 in hValue.
  move: hValue; rewrite current_value_scale.
  have -> : @current_value R h2 n FullX hFullX m 0 phi = 0.
    by rewrite -(scale0r 0) current_value_scale mul0r.
  by move/eqP; rewrite mulf_eq0 => /orP [/eqP //|/eqP hB].
move=> i hij; rewrite current_value_scale.
rewrite (@current_test_disjoint_support_zero R h2 n m FullX hFullX (B i) phi)
  ?mulr0 // => y hy hyphi.
apply: (hphi y hyphi); exists i=> //; rewrite /D (negbTE hij).
exact: flat_box_affine_box_image_support hy.
Qed.
End FlatBoxAffineIndependence.

(** Source for [flat_box_affine_box_image_independent]: the currents
    L_j#([a_1,b_1] x ... x [a_m,b_m]) are linearly independent, so the
    numbers r_1,...,r_mu in the third proposition of Federer 4.2.3,
    p. 400, are unique. *)
Theorem flat_box_affine_box_image_independent (R : realType)
    (h2 : (1+1:R)!=0) k n q (a b : R_n R k.+1) (W : set (R_n R k.+1))
    (hW : @is_euclidean_open_coordinate_box R k.+1 a b W)
    (hWm : measure_measurable (@euclidean_lebesgue_measure R k.+1) W)
    (L : 'I_q -> R_n R k.+1 -> R_n R n)
    (hL : forall j, is_affine_map (L j))
    (hInj : forall j, injective (L j))
    (hDisj : forall j i, j != i ->
      L j @` W `&` L i @` @closure (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R k.+1))) W = set0)
    (r s : 'I_q -> R) :
  \sum_j r j *: flat_box_affine_box_image h2 hW hWm (hL j) =
    \sum_j s j *: flat_box_affine_box_image h2 hW hWm (hL j) ->
  r = s.
Proof.
move=> hEq; apply: funext=> j; apply/eqP; rewrite -subr_eq0; apply/eqP.
apply: (flat_box_affine_box_image_coefficient_zero (hW:=hW) (hL:=hL) hInj hDisj
  j
  (c := fun i => r i - s i)).
have hD : \sum_i (r i - s i) *: flat_box_affine_box_image h2 hW hWm (hL i)
    = 0.
  rewrite (eq_bigr (fun i => r i *: flat_box_affine_box_image h2 hW hWm (hL i)
    - s i *: flat_box_affine_box_image h2 hW hWm (hL i))); last first.
    by move=> i _; rewrite scalerBl.
  by rewrite sumrB hEq subrr.
exact: hD.
Qed.
