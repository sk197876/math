(** Federer (1969), 4.3.13, pp. 451–452: for one compactly
    localised input, take the Lebesgue density of the coordinate
    image, with its carrier inside the open coordinate patch. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  NormOpenPreimage NormBoundedLinearTopology OpenLocalLipschitzCompact InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading CurrentCoefficientNorms
  CurrentSpaces CurrentContraction CurrentContractionSupport CurrentBoundary CurrentOpenRestriction
  SmoothTestSpaces SmoothCompactSet FlatCurrentsUP CurrentFlatSupportNeighbourhoodRestriction
  CurrentFlatCompactIndexNeighbourhood CurrentCompactClosedTubeInside CurrentCompactTubeIndex
  EuclideanClosedSupportTube CurrentFlatLonePairRepresentation CurrentLonePairImageSealed
  CompactSummableMultivectors CompactSummableMultivectorLinear CompactSummableMultivectorDensity
  CompactSummableMultivectorAmbient CompactSummableMultivectorAboveDimension
  EuclideanFullDomainMeasure CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzComposition CurrentFlatLipschitzSourceNeighbourhood CurrentLipschitzPushforwardExtensional
  LipschitzUP LipschitzBasic MetricLocalLipschitzComposition MapSliceImage SliceManifoldCharts.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceManifoldChartSource.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N D n k : nat.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R n).
Local Notation Z := (R_n R D).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R D)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R D)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation ZT := (real_norm_metric_space hNZ).
Local Notation FullY := (fun _ : Y => True).
Local Notation FullZ := (fun _ : Z => True).
Local Notation hFullY := (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Local Notation hFullZ := (fun (z : Z) (_ : True) => norm_full_domain_interior NZ z).
Variable B : set Z.
Local Notation BT := [the topologicalType of set_type (B : set ZT)].
Variable P : BT -> real_norm_metric_space (@current_vector_mass_real_norm R h2 D n).
Variable chart : @slice_manifold_chart R h2 D n B P.
Local Notation A := (slice_manifold_chart_neighbourhood chart).
Local Notation V := (slice_manifold_chart_parameter chart).
Local Notation phi := (slice_manifold_chart_forward chart).
Local Notation chi := (slice_manifold_chart_backward chart).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable f : X -> Z.
Hypothesis hf : @is_locally_metric_lipschitz R XT ZT U f.
Hypothesis hfB : forall x, U x -> B (f x).
Local Notation ff := (fun x => phi (f x)).
Local Notation hPhi := (@metric_lipschitz_is_local R ZT YT FullZ phi
  (slice_manifold_chart_forward_lipschitz chart)).
Local Notation hChi := (@metric_lipschitz_is_local R YT ZT FullY chi
  (slice_manifold_chart_backward_lipschitz chart)).
Local Notation hff := (@metric_local_lipschitz_composition R XT ZT YT U FullZ
  f phi (fun _ _ => Logic.I) hf hPhi).
Local Notation PushF := (@CurrentFlatLipschitzPushforward.value R h2 N D n U FullZ
  hU hFullZ f (fun _ _ => Logic.I) hf).
Local Notation PushChi := (@CurrentFlatLipschitzPushforward.value R h2 n D n FullY FullZ
  hFullY hFullZ chi (fun _ _ => Logic.I) hChi).
Variable T : @current_space R h2 N U hU (k+n).
Hypothesis hT : @is_flat_current R h2 N (k+n) U hU T.
Hypothesis hSupp : forall x, @current_support R h2 N U hU (k+n) T x -> A (f x).
Variable psi : @current_test_space R h2 N U hU k.
Local Notation Tp := (@current_contraction R h2 N k n U hU
  (smooth_test_inclusion (@current_smooth_space_laws R h2 N U hU k) psi) T).
Local Notation hTp := (@map_slice_contraction_flat R h2 N n k U hU T psi hT).
Local Notation Q := (@map_slice_image R h2 N n k U hU ff hff T hT psi).
Local Notation hQ := (@map_slice_image_flat R h2 N n k U hU ff hff T hT psi).
Local Notation Field d := (@compact_summable_multivector_space R h2 n d FullY hFullY).
Local Notation density d := (@compact_summable_multivector_current_hom R h2 n d FullY hFullY).
Local Notation raw := (@compact_summable_multivector_ambient_value R h2 n n FullY hFullY).

(** Source for [slice_manifold_chart_source_density]: the coordinate
    density of Federer 4.3.13, p. 452. Localise the compact index by
    4.1.12, p. 368, and use the exact closed-tube representation in
    4.1.18, pp. 375–376. Its boundary term has degree n+1 in R^n
    and vanishes by the exterior grading of 1.3.2, p. 15. *)
Theorem slice_manifold_chart_source_density :
  exists xi : Field n, Q = density n xi /\ forall y, ~ V y -> raw xi y = 0.
Proof.
have hImage : @current_support R h2 n FullY hFullY n Q `<=` V.
  move=> y hy.
  have [x hx <-] := @current_flat_lipschitz_pushforward_support R h2 N n n U FullY
    hU hFullY ff (fun _ _ => Logic.I) hff Tp hTp y hy.
  apply: (slice_manifold_chart_forward_range chart).
  apply: hSupp.
  exact: (@current_contraction_support_subset R h2 N k n U hU _ T x hx).
have hV y : V y -> norm_domain_interior NY V y.
  move=> hy; apply: (@norm_domain_interior_neighbourhood R Y NY hNY V y).2.
  have ho : @open YT V := @slice_manifold_chart_parameter_open R h2 D n B P chart.
  by move: ho; rewrite openE=> ho; exact: ho y hy.
have [K hK] := hQ.
have [L [hLV hQL]] := @flat_current_compact_index_neighbourhood R h2 n n FullY V
  hFullY hV K Q hK hImage.
pose LV := @Build_smooth_compact_set R Y NY hNY V (smooth_compact_carrier L)
  hLV (smooth_compact_is_compact L).
have [delta [hDelta hTube]] := @current_compact_closed_tube_inside_exists R n V hV LV.
have hFullTube : @euclidean_closed_support_tube R n (smooth_compact_carrier L) delta `<=` FullY.
  by move=> y _.
have [v [hv [hXi _]]] := @current_flat_lone_pair_representation R h2 n n FullY hFullY
  L Q delta hQL hDelta hFullTube.
have hNext := @compact_summable_multivector_above_dimension R h2 n n.+1 (ltnSn n) FullY hFullY v.2.
rewrite (@CurrentLonePair.laws R h2 n n FullY hFullY v) hNext in hv.
change (density n v.1 + @current_boundary R h2 n n FullY hFullY (density n.+1 0) = Q) in hv.
rewrite !linear0 addr0 in hv.
exists v.1; split; first exact: esym hv.
move=> y hy; pose p := @euclidean_full_domain_point R n y.
change (raw v.1 (set_val p) = 0).
rewrite compact_summable_multivector_ambient_inside.
apply: hXi; rewrite current_compact_closed_tube_index_carrier.
by move=> h; exact: hy (hTube y h).
Qed.

(** Source for [slice_manifold_chart_source_recovery]: the coordinate
    image pushes back to the original f-image in Federer 4.3.13,
    p. 451, by composition and restriction near the support in
    4.1.14, p. 371. *)
Theorem slice_manifold_chart_source_recovery : PushF Tp hTp = PushChi Q hQ.
Proof.
pose W : set X := [set x | U x /\ A (f x)].
have hWOpen : @open XT W := @norm_class_zero_open_preimage R X Z NX NZ hNX hNZ U A f
  (@norm_open_local_lipschitz_class_zero R X Z NX NZ hNX hNZ U f hU hf)
  (@slice_manifold_chart_neighbourhood_open R h2 D n B P chart).
have hW x : W x -> norm_domain_interior NX W x.
  move=> hx; apply: (@norm_domain_interior_neighbourhood R X NX hNX W x).2.
  exact: (open_nbhs_nbhs (conj hWOpen hx)).
have hWU : W `<=` U by move=> x [].
have hTpW : @current_support R h2 N U hU n Tp `<=` W.
  move=> x hx; split; first exact: hx.1.
  exact: hSupp x (@current_contraction_support_subset R h2 N k n U hU _ T x hx).
have [hRestrict _] := @flat_current_support_neighbourhood_restriction R h2 N n U W
  hU hW hWU Tp hTp hTpW.
pose g := fun x => chi (ff x).
pose hg := @metric_local_lipschitz_composition R XT YT ZT U FullY ff chi
  (fun _ _ => Logic.I) hff hChi.
have hAgree x : W x -> f x = g x.
  move=> hx.
  have hIn : (chi @` V) (f x).
    rewrite (slice_manifold_chart_backward_image chart); split.
    - exact: hfB x hx.1.
    - exact: hx.2.
  have [y hy hImage] := hIn.
  by rewrite /g -hImage (slice_manifold_chart_cancel chart hy).
have hComp := @current_flat_lipschitz_pushforward_composition R h2 N n D n U FullY FullZ
  hU hFullY hFullZ ff chi (fun _ _ => Logic.I) (fun _ _ => Logic.I) hff hChi Tp hTp.
have hEq : PushF Tp hTp = @CurrentFlatLipschitzPushforward.value R h2 N D n U FullZ
    hU hFullZ g (fun _ _ => Logic.I) hg Tp hTp.
  rewrite (@current_flat_lipschitz_pushforward_open_restriction R h2 N D n U W FullZ
    hU hW hFullZ hWU f (fun _ _ => Logic.I) hf Tp hTp hTpW hRestrict).
  rewrite (@current_flat_lipschitz_pushforward_open_restriction R h2 N D n U W FullZ
    hU hW hFullZ hWU g (fun _ _ => Logic.I) hg Tp hTp hTpW hRestrict).
  exact: (@current_flat_lipschitz_pushforward_domain_agreement R h2 N D n W FullZ
    hW hFullZ f g _ _ _ _ hAgree _ hRestrict).
apply: (etrans hEq (etrans hComp _)).
exact: (@current_flat_lipschitz_pushforward_proof_independent R h2 n D n FullY FullZ
  hFullY hFullZ chi (fun _ _ => Logic.I) hChi Q _ hQ).
Qed.
End SliceManifoldChartSource.
