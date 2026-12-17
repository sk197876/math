(** Federer (1969), 4.3.13, pp. 451–452: the signed coordinate
    slice and its Hausdorff density for one compactly localised input. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingPairing EuclideanTopScalarCoordinate CurrentCoefficientNorms
  CurrentSpaces CurrentPointEvaluation CurrentContraction CurrentDensityAction FlatCurrentsUP
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic CurrentLipschitzLebesgueActionDensity
  LipschitzUP LipschitzBasic MetricLocalLipschitzComposition SmoothTestSpaces
  EuclideanLebesgueDimensions HausdorffMeasure HausdorffLipschitzImages
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasurableFunctionUP
  SummableRealFunctionUP PartialFunctionUP PartialFunctionBasic
  CompactSummableMultivectors CompactSummableMultivectorAmbient CompactSummableMultivectorDensity
  CompactSummableAmbientFieldRepresentative CompactSummableFullCurrentAction
  MapSliceBallForm MapSliceImage MapSliceDefinition MapSliceLimitExtension MapSliceLocalFlat
  SlicePropertiesDegreeDensity SliceManifoldCharts SliceManifoldChartSource SliceManifoldChartDensity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceManifoldChartSlice.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N D j k : nat.
Local Notation n := j.+1.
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
Local Notation YI := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation ZI := (inner_metric_space (@euclidean_inner_productP R D)).
Local Notation FullY := (fun _ : Y => True).
Local Notation FullZ := (fun _ : Z => True).
Local Notation hFullY := (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Local Notation hFullZ := (fun (z : Z) (_ : True) => norm_full_domain_interior NZ z).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation H := (@hausdorff_measure R ZI n).
Local Notation hH := (@hausdorff_measure_is_measure R ZI n).
Local Notation VZ := (exterior_power Z n).
Local Notation M := (@current_vector_mass R h2 D n).
Local Notation hM := (@current_vector_mass_real_norm R h2 D n).
Variable B : set Z.
Local Notation BT := [the topologicalType of set_type (B : set ZT)].
Variable P : BT -> real_norm_metric_space hM.
Variable chart : @slice_manifold_chart R h2 D n B P.
Local Notation A := (slice_manifold_chart_neighbourhood chart).
Local Notation V := (slice_manifold_chart_parameter chart).
Local Notation phi := (slice_manifold_chart_forward chart).
Local Notation chi := (slice_manifold_chart_backward chart).
Local Notation s := (slice_manifold_chart_sign chart).

(** Source for [slice_manifold_chart_transfer_almost]: transfer the
    common coordinate exceptions in Federer 4.3.13, p. 452, via the
    Lipschitz image estimate 2.10.11, p. 176, and equality of the
    top-dimensional measures 2.10.35, p. 197. *)
Lemma slice_manifold_chart_transfer_almost (G : set Y) :
  measure_almost_everywhere Leb G ->
  measure_almost_everywhere H [set z | (B `&` A) z -> G (phi z)].
Proof.
move=> hG.
have [L [_ hL]] := slice_manifold_chart_backward_lipschitz chart.
have hImage := @hausdorff_lipschitz_image_bound R YI ZI chi L n hL (~` G).
rewrite slice_degree_hausdorff_lebesgue in hImage.
rewrite /measure_almost_everywhere in hG; rewrite hG mule0 in hImage.
have hZero : H (chi @` (~` G)) = 0.
  apply/eqP; by rewrite eq_le hImage (measure_nonnegative hH).
apply: (measure_null_subset hH _ hZero)=> z hBad.
have hIn : (B `&` A) z by apply/not_notP=> hNot; by apply: hBad=> hA; exfalso; exact: hNot hA.
have [y hy hzy] : (chi @` V) z by rewrite (slice_manifold_chart_backward_image chart).
exists y; last exact: hzy.
move=> hGood; apply: hBad=> _.
change (G (phi z)); by rewrite -hzy (slice_manifold_chart_cancel chart hy).
Qed.

Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable f : X -> Z.
Hypothesis hf : @is_locally_metric_lipschitz R XT ZT U f.
Local Notation ff := (fun x => phi (f x)).
Local Notation hPhi := (@metric_lipschitz_is_local R ZT YT FullZ phi
  (slice_manifold_chart_forward_lipschitz chart)).
Local Notation hff := (@metric_local_lipschitz_composition R XT ZT YT U FullZ
  f phi (fun _ _ => Logic.I) hf hPhi).
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation eval := (@current_value R h2 N U hU k).
Variable T : C (k+n).
Hypothesis hT : @is_flat_current R h2 N (k+n) U hU T.
Local Notation S y := (@map_slice R h2 N n k U hU ff hff T hT y).
Local Notation At y := (@is_map_slice_at R h2 N n k U hU ff hff T hT y (S y)).

(** Source for [slice_manifold_chart_slice]: the alternate coordinate
    definition in Federer 4.3.13, p. 452; the sign makes the global
    coordinate extensions agree with the positively oriented chart. *)
Definition slice_manifold_chart_slice (z : Z) : C k :=
  if pselect ((B `&` A) z) then s *: S (phi z) else 0.

Hypothesis hfB : forall x, U x -> B (f x).
Hypothesis hSupp : forall x, @current_support R h2 N U hU (k+n) T x -> A (f x).
Variable psi : @current_test_space R h2 N U hU k.
Local Notation Tp := (@current_contraction R h2 N k n U hU
  (smooth_test_inclusion (@current_smooth_space_laws R h2 N U hU k) psi) T).
Local Notation hTp := (@map_slice_contraction_flat R h2 N n k U hU T psi hT).
Local Notation Q := (@map_slice_image R h2 N n k U hU ff hff T hT psi).
Local Notation hQ := (@map_slice_image_flat R h2 N n k U hU ff hff T hT psi).
Local Notation PushF := (@CurrentFlatLipschitzPushforward.value R h2 N D n U FullZ
  hU hFullZ f (fun _ _ => Logic.I) hf).
Local Notation e := ((-1 : R)^+(n*k)).

(** Source for [slice_manifold_chart_slice_density]: at almost every
    manifold point, the signed coordinate slice in Federer 4.3.13,
    p. 452, gives the coefficient of [f#(T restricted psi)] from
    4.3.1, pp. 435, 437, and the original area formula, 4.1.25, p. 383. *)
Theorem slice_manifold_chart_slice_density :
  exists w : Z -> VZ,
    [ /\ @is_current_density_action R h2 D n H w (PushF Tp hTp),
      is_measure_measurable_function H
        (partial_function_total (fun z : ZI => (w z : real_norm_metric_space hM))),
      is_measure_summable H (real_total_integrand (fun z => M (w z))) &
      measure_almost_everywhere H [set z |
        (~ (B `&` A) z -> w z = 0) /\
        (forall b : BT, set_val b = z ->
          w z = (e * eval (slice_manifold_chart_slice z) psi) *: P b)] ].
Proof.
have [xi [hXi hOff]] := @slice_manifold_chart_source_density R h2 N D n k B P chart
  U hU f hf T hT hSupp psi.
have [w [hAction hMeas hSum hArea]] := @slice_manifold_chart_density R h2 D n B P chart xi hOff.
have hRecover := @slice_manifold_chart_source_recovery R h2 N D n k B P chart
  U hU f hf hfB T hT hSupp psi.
have hPushEquality : PushF Tp hTp = @CurrentFlatLipschitzPushforward.value R h2 n D n FullY FullZ
    hFullY hFullZ chi (fun _ _ => Logic.I) (@metric_lipschitz_is_local R YT ZT FullY chi
      (slice_manifold_chart_backward_lipschitz chart))
    (@compact_summable_multivector_current R h2 n n FullY hFullY xi)
    (@current_lipschitz_lebesgue_action_density_flat R h2 n n FullY hFullY xi).
  rewrite hRecover.
  exact: (@current_flat_lipschitz_pushforward_congruence R h2 n D n FullY FullZ
    hFullY hFullZ chi _ _ Q _ hQ _ hXi).
pose raw := @compact_summable_multivector_ambient_value R h2 n n FullY hFullY xi.
pose scalar := @euclidean_top_scalar_coordinate R h2 n.
have [g [hg _]] := @compact_summable_ambient_field_representative R h2 n n xi.
have hDens := @compact_summable_full_current_action R h2 n n xi.
have hXi' : Q = @compact_summable_multivector_current R h2 n n FullY hFullY xi := hXi.
rewrite -hg -hXi' in hDens.
have hRad := @federer_4_3_1_slice_limit_formula R h2 N n k U hU ff hff T hT psi g hDens.
rewrite hg in hRad.
have hAt := @map_slice_exists_almost R h2 N n k U hU ff hff T hT.
have hCoord : measure_almost_everywhere Leb [set y | eval (S y) psi = e * scalar (raw y)].
  apply: (measure_almost_everywhere_mono hLeb _ (measure_almost_everywhere_and hLeb hAt hRad)).
  move=> y [hy hr].
  change (eval (S y) psi = e * scalar (raw y)).
  have hPair : pairing (raw y) (map_slice_volume_form h2 n) = scalar (raw y) :=
    @slice_manifold_chart_top_pairing R h2 n (raw y).
  rewrite -hPair.
  exact: (map_slice_radial_limit_unique (hy psi) hr).
have hCoeff := @slice_manifold_chart_transfer_almost _ hCoord.
have hSquare : e * e = 1 by rewrite -expr2 sqrr_sign.
have hFactor (t : R) : e * (s * (e * t)) = s * t.
  by rewrite (mulrCA e s (e * t)) (mulrA e e t) hSquare mul1r.
exists w; split=> //.
- by rewrite hPushEquality.
- apply: (measure_almost_everywhere_mono hH _ (measure_almost_everywhere_and hH hArea hCoeff)).
  move=> z [[hOutside hInside] hc]; split; first exact: hOutside.
  move=> b hb; rewrite /slice_manifold_chart_slice; case: pselect=> hz.
  + by rewrite (hInside b hb hz.2) current_value_scale (hc hz) hFactor.
  + by rewrite hOutside // linear0 hom_zeroE mulr0 scale0r.
Qed.
End SliceManifoldChartSlice.
