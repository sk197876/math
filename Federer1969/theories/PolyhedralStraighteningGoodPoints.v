(** Federer (1969), 4.2.19, p. 416, lines 4-14: the points b at which
    the local step of the proof applies.  "Our hypothesis implies
    H^m(spt dR) = 0, hence ||R|| (spt dR) = 0.  Moreover R^n is
    (||R||, m) rectifiable and 3.2.29 enables us to cover ||R|| almost
    all of R^n by a countable family G of m dimensional submanifolds of
    class 1 of R^n.  Using 2.10.19(4) we infer that for ||R|| almost all
    points b in R^n there exist B in G with b in B ~ spt dR and
    Theta^m(||R|| restr (R^n ~ B), b) = 0 < Theta^m(||R||, b) < oo."
    The file proves this for R in I_m(R^n), m = j + 1, with
    dR in P_(m-1)(R^n), where ||R|| is [inner_variation], the measure
    of 4.1.7 on R^n with the metric of its inner product.  The density
    Theta^m(||R||, b) is a positive integer by 4.1.28(5), p. 385, and
    ||R|| is absolutely continuous with respect to H^m by the last
    display of 4.1.28, p. 385.  The formal proof follows the printed
    H^m(spt dR) = 0 ([straightening_boundary_null], through
    [straightening_plane_cover_null]): spt dR lies in finitely many
    affine (m-1) planes (4.1.22, p. 379), whose H^m measure is 0
    (2.10.11, p. 176, and 2.10.12, p. 176, through Lipschitz images of
    R^(m-1)). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets cardinality reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct NormOpenDomainLaws LipschitzUP CurrentDomain
  CurrentSpaces CurrentBoundary CurrentMassSealed NormalCurrentsUP
  IntegralCurrentClassesUP IntegralCurrentUnionInclusions
  PolyhedralCurrentUnion CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureRestriction MeasurePushforward MeasureDensityUP MeasureDensity
  MeasureDensityNullSets BorelRegularMeasureUP TopologicalBorel
  PartialFunctionUP MetricDensities HausdorffMeasure HausdorffLipschitzImages
  EuclideanAboveDimensionNull HausdorffSphericalComparison
  EuclideanCoordinateMetric
  SphericalMetricDensityTheorems RectifiableSetUP RectifiableManifoldCoverUP
  RectifiableManifoldCharacterisation EuclideanSubmanifoldUP SubmanifoldBorel
  RectifiableCurrentCharacterisationUP RectifiableCurrentCharacterisation
  AdmissibleDeformationRectifiableRestriction DeformationTheoremNull
  BoundaryRectifiabilityBallSlice BoundaryRectifiabilityDensityNull.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PolyhedralStraighteningPlaneNull.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).

(** Source for [straightening_plane_null]: supporting lemma; for p < k
    the set b + span{w_1, ..., w_p} has H^k measure 0, being the image
    of R^p under a Lipschitzian map (2.10.11, p. 176) and
    H^k(R^p) = 0 (2.10.12, p. 176); used for "Our hypothesis implies
    H^m(spt dR) = 0", Federer 4.2.19, p. 416, lines 4-5, which the
    formal proof follows through [straightening_plane_cover_null] and
    [straightening_boundary_null]. *)
Lemma straightening_plane_null (p k : nat) (b : X) (w : {ffun 'I_p -> X}) :
  (p < k)%N ->
  @hausdorff_measure R IT k
    [set x | exists t : 'I_p -> R, x = b + \sum_(l < p) t l *: w l] = 0.
Proof.
move=> hpk.
have hm := @hausdorff_measure_is_measure R IT k.
pose IY := inner_metric_space (@euclidean_inner_productP R p).
pose phi (y : IY) : IT := b + \sum_(l < p) y l *: w l.
pose L := \sum_(l < p) NX (w l).
have hNX0 (x : X) : 0 <= NX x := real_seminorm_nonnegative hNX.1 x.
have hL : is_metric_lipschitz_bound setT phi L.
  split; first by apply: sumr_ge0=> l _; exact: hNX0.
  move=> y y' _ _; rewrite !inner_metric_distanceE.
  have -> : phi y - phi y' = \sum_(l < p) (y l - y' l) *: w l.
    rewrite /phi opprD addrACA subrr add0r -sumrB.
    by apply: eq_bigr=> l _; rewrite scalerBl.
  apply: le_trans (real_seminorm_sum hNX.1 _) _.
  rewrite /L mulr_suml; apply: ler_sum=> l _.
  rewrite inner_normZ mulrC; apply: ler_wpM2l; first exact: hNX0.
  have := euclidean_coordinate_norm_bound l (y - y').
  by rewrite !ffunE.
have h0 : @hausdorff_measure R IY k setT = 0.
  exact: euclidean_hausdorff_above_dimension_zero.
have h := @hausdorff_lipschitz_image_bound R IY IT phi L k hL setT.
rewrite h0 mule0 in h.
apply: (measure_null_subset hm (B := phi @` setT)).
  move=> x [t ->]; exists [ffun l => t l]=> //.
  rewrite /phi; congr (_ + _); apply: eq_bigr=> l _.
  by rewrite ffunE.
by apply/eqP; rewrite eq_le h (measure_nonnegative hm).
Qed.

(** Source for [straightening_plane_cover_null]: supporting lemma; for
    p < k the union of finitely many sets b + span{w_1, ..., w_p} has
    H^k measure 0; used for H^m(spt dR) = 0 in Federer 4.2.19,
    p. 416. *)
Lemma straightening_plane_cover_null (p k : nat)
    (s : seq (X * {ffun 'I_p -> X})) :
  (p < k)%N -> @hausdorff_measure R IT k (deformation_plane_cover s) = 0.
Proof.
move=> hpk; have hm := @hausdorff_measure_is_measure R IT k.
elim: s=> [|bw s IH].
  apply: (measure_null_subset hm (B := set0)); last exact: measure_empty hm.
  by move=> x [bw]; rewrite in_nil.
apply: (measure_null_subset hm (B := [set x | exists t : 'I_p -> R,
  x = bw.1 + \sum_(l < p) t l *: bw.2 l] `|` deformation_plane_cover s)).
  move=> x [bw' hbw' ht]; move: hbw'; rewrite in_cons=> /orP [/eqP hbw|hin].
    by left; rewrite -hbw.
  by right; exists bw'.
apply: (measure_null_union hm _ IH).
exact: (straightening_plane_null bw.1 bw.2 hpk).
Qed.
End PolyhedralStraighteningPlaneNull.

Section PolyhedralStraighteningGoodPoints.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation C k := (@current_space R h2 n Full hFull k).
Local Notation bd k := (@current_boundary R h2 n k Full hFull).
Local Notation spt k := (@current_support R h2 n Full hFull k).
Local Notation H := (@hausdorff_measure R IT m).
Variable T : C m.
Hypothesis hI : @is_integral_current R h2 n Full hFull m T.
Local Notation hN := (integral_current_is_normal hI).
Local Notation gamma := (@inner_variation R h2 n j T hN).

(** Source for [straightening_variation_null]: ||R|| is absolutely
    continuous with respect to H^m, by the last display of 4.1.28,
    p. 385, ||R|| = H^m restr Theta^m(||R||, .); used for
    "H^m(spt dR) = 0, hence ||R|| (spt dR) = 0" and for the
    applications of 3.2.29 and 2.10.19(4) in Federer 4.2.19, p. 416. *)
Lemma straightening_variation_null (A : set X) : H A = 0 -> gamma A = 0.
Proof.
move=> hA.
have hRect := integral_current_is_rectifiable hI.
have hComp := rectifiable_current_compact_support hRect.
have hEq := @rectifiable_current_original_metric_density R h2 n m Full hFull
  T hComp (ltn0Sn j) hN.1.1 hRect.
have hd := measure_with_density_laws H
  (@metric_density R XT m
    (@CurrentOpenAmbientVariation.value R h2 n m Full hFull T hN.1.1)).
rewrite -hEq in hd.
exact: (measure_density_null_set (@hausdorff_measure_is_measure R IT m) hd hA).
Qed.

Hypothesis hP : @is_integral_polyhedral_current R h2 n j Full hFull (bd j T).

(** Source for [straightening_boundary_null]: "Our hypothesis implies
    H^m(spt dR) = 0, hence ||R|| (spt dR) = 0", Federer 4.2.19,
    p. 416; spt dR lies in finitely many affine (m-1) planes, 4.1.22,
    p. 379. *)
Lemma straightening_boundary_null : gamma (spt j (bd j T)) = 0.
Proof.
apply: straightening_variation_null.
have hPR := integral_polyhedral_current_is_real_polyhedral hP.
have [s hs] := @deformation_polyhedral_plane_cover R h2 n j (bd j T) hPR.
apply: (measure_null_subset (@hausdorff_measure_is_measure R IT m) hs).
exact: straightening_plane_cover_null.
Qed.

(** Source for [straightening_good_point]: the points b of Federer
    4.2.19, p. 416, lines 10-14: b in spt R ~ spt dR,
    Theta^m(||R||, b) is a positive integer (4.1.28(5), p. 385), and
    some m dimensional submanifold B of class 1 contains b and satisfies
    Theta^m(||R|| restr (R^n ~ B), b) = 0. *)
Definition straightening_good_point (b : X) : Prop :=
  [/\ spt m T b, ~ spt j (bd j T) b,
    exists q : nat, (0 < q)%N /\
      partial_function_graph (@metric_density R IT m gamma) (b : IT)
        (q%:R)%:E &
    exists B : set X, [/\ @is_euclidean_submanifold R n m 1 B, B b &
      partial_function_graph
        (@metric_density R IT m (measure_restrict gamma (~` B))) (b : IT)
        0%E]].

(** Source for [straightening_good_points_full]: "for ||R|| almost all
    points b in R^n there exist B in G with b in B ~ spt dR and
    Theta^m(||R|| restr (R^n ~ B), b) = 0 < Theta^m(||R||, b) < oo",
    Federer 4.2.19, p. 416, by 4.1.28, p. 385, 3.2.29, p. 267, and
    2.10.19(4), p. 181. *)
Theorem straightening_good_points_full :
  gamma (~` [set b | straightening_good_point b]) = 0.
Proof.
have hRect := integral_current_is_rectifiable hI.
have hComp := rectifiable_current_compact_support hRect.
have hgm : is_measure gamma := inner_variation_measure hN.
have hgBR := inner_variation_borel_regular hN.
have hgF := inner_variation_finite hN.
have hHm := @hausdorff_measure_is_measure R IT m.
have h5 := ((@federer_4_1_28 R h2 n m Full hFull T hComp
  (ltn0Sn j)).2.2.2).1 hRect.
case: h5=> _ [hT' []].
have -> : hT' = hN.1.1 := Prop_irrelevance _ _.
move=> [[_ [S [hS hGS]]] _] hAE.
have hSH : is_countably_measure_m_rectifiable H m S.
  split; first exact: hHm.
  exists S; split; first exact: hS.
  by rewrite /measure_almost_included setDv; exact: measure_empty hHm.
have [Cv hCv] := (@federer_3_2_29 R n m S).1 hSH.
have hCvc := submanifold_measure_cover_countable hCv.
have hCvs := submanifold_measure_cover_class hCv.
have hCva := submanifold_measure_cover_almost hCv.
pose good (B : set X) := [set x : X | partial_function_graph
  (@metric_density R IT m (measure_restrict gamma (~` B))) (x : IT) 0%E].
pose N1 := ~` spt m T.
pose N2 := spt j (bd j T).
pose N3 := [set x : X | ~ exists q : nat, (0 < q)%N /\ partial_function_graph
  (@metric_density R IT m gamma) (x : IT) (q%:R)%:E].
pose N4 := ~` S.
pose N5 := S `\` \bigcup_(B in Cv) B.
pose N6 := \bigcup_(B in Cv) (B `\` good B).
have h1 : gamma N1 = 0 := current_open_ambient_variation_carried hN.1.1.
have h2' : gamma N2 = 0 := straightening_boundary_null.
have h3 : gamma N3 = 0.
  rewrite /inner_variation (current_open_ambient_variation_actual hN.1.1).
  rewrite /measure_pushforward.
  apply: (measure_null_subset (measurable_restriction_variation_measure hN.1.1)
    _ hAE).
  move=> z hz hPz; apply: hz.
  have [v [q [_ [_ [hq [hd _]]]]]] := hPz.
  by exists q; split.
have h4 : gamma N4 = 0.
  by apply: (measure_null_subset hgm _ hGS)=> x hx; split.
have h5 : gamma N5 = 0 := straightening_variation_null hCva.
have h6 : gamma N6 = 0.
  apply: (measure_null_countable_union hgm hCvc)=> B hB.
  apply: straightening_variation_null.
  have hBb : borel_set (B : set IT) := euclidean_submanifold_borel (hCvs B hB).
  have hBm : measure_measurable gamma (~` B).
    exact: (borel_regular_borel_measurable hgm hgBR
      (borel_set_complement hBb)).
  have hBf : (gamma (~` B) < +oo)%E.
    exact: le_lt_trans (measure_mono hgm (subsetT _)) hgF.
  have hS0 := @federer_2_10_19_4 R IT m gamma (~` B) hgm hgBR hBm hBf.
  rewrite /measure_almost_everywhere_on setCK in hS0.
  apply/eqP; rewrite eq_le (measure_nonnegative hHm) andbT -hS0.
  exact: hausdorff_measure_le_spherical_measure.
apply: (measure_null_subset hgm
  (B := N1 `|` N2 `|` N3 `|` N4 `|` N5 `|` N6)); last first.
  apply: (measure_null_union hgm _ h6).
  apply: (measure_null_union hgm _ h5).
  apply: (measure_null_union hgm _ h4).
  apply: (measure_null_union hgm _ h3).
  exact: (measure_null_union hgm h1 h2').
move=> b hb.
case: (pselect (spt m T b))=> hbT; last by do 5 left.
case: (pselect (spt j (bd j T) b))=> hbd; first by do 4 left; right.
case: (pselect (exists q : nat, (0 < q)%N /\ partial_function_graph
  (@metric_density R IT m gamma) (b : IT) (q%:R)%:E))=> hq;
  last by do 3 left; right.
case: (pselect (S b))=> hbS; last by do 2 left; right.
case: (pselect ((\bigcup_(B in Cv) B) b))=> [[B hB hbB]|hbC];
  last by left; right; split.
case: (pselect (good B b))=> hgood; last by right; exists B.
by exfalso; apply: hb; split=> //; exists B; split=> //; exact: hCvs B hB.
Qed.
End PolyhedralStraighteningGoodPoints.
