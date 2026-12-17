(** Federer (1969), 4.3.11, p. 449: the coordinate ball quotient is the
    ordinary mean of the vertical test integrals. The contraction is
    4.3.8(1), p. 444, with the normalization of 4.3.1, p. 437. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm FiniteCoordinates
  ExteriorGrading ExteriorHomogeneousProducts ExteriorMaps FiniteExteriorPowers
  AlternatingForms AlternatingPairing EuclideanBlockCoordinates
  EuclideanBlockLinearMaps EuclideanLebesgueDimensions EuclideanHausdorffLebesgue EuclideanBallVolume
  HausdorffMeasure MetricClosedBalls LipschitzUP SmoothCompactSet CurrentSpaces CurrentPointEvaluation
  CurrentRectifiableFieldUP CurrentRectifiableSourceUP CurrentRectifiableSimpleDensityFlat
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralUniqueness
  MeasureIntegralAlmostEquality MeasureSubsetIntegral SummableRealFunctionUP PartialFunctionBasic
  RealSubsetIntegralGraph MapSliceBallForm MapSliceCurrent MapSliceDefinition MapSliceLimitExtension
  SliceRectifiableContractionTest SliceRectifiableContractionBaire SliceIteratedScalarAverages
  SliceTransverseCoordinateContraction SliceTransverseFibreIntegrals SliceTransverseBallLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CoordinateMeans.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n k : nat.
Local Notation m := (n+k)%N.
Local Notation d := (k+n)%N.
Local Notation E a := (R_n R a).
Local Notation I a := (inner_metric_space (@euclidean_inner_productP R a)).
Local Notation M a := (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R a))).
Local Notation X := (E m).
Local Notation Y := (E n).
Local Notation Z := (E k).
Local Notation Leb a := (@euclidean_lebesgue_measure R a).
Local Notation hLeb a := (euclidean_lebesgue_is_measure R a).
Local Notation p := (@euclidean_first_block_map R n k).
Local Notation j := (@euclidean_last_injection_map R n k).
Local Notation join := (@euclidean_block_join R n k).
Local Notation top a := (e_lambda (@coordinate_basis R a) (ord_tuple a)).
Local Notation vertical := (exterior_power_map (hom_as_linear j) k (top k)).
Local Notation Omega := (@map_slice_volume_form R h2 n).
Local Notation Ball y r := (@metric_closed_ball R [the metricType R of M n] y r).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior (inner_norm (@euclidean_inner_productP R m)) U x.
Variable K : smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R m)) U.
Local Notation C a := (@current_space R h2 m U hU a).
Local Notation D := (@current_test_space R h2 m U hU k).
Local Notation ev := (@current_value R h2 m U hU k).
Local Notation tv := (@current_test_value R h2 m U hU k).
Variable theta : X -> R.
Local Notation xi := (fun x : X => theta x*:exterior_reindex (addnC n k) (top m)).
Hypothesis hXi : @is_current_rectifiable_field R h2 m d U K xi.
Variable T : C d.
Hypothesis hT : @is_current_rectifiable_source R h2 m d U hU xi T.
Hypothesis hp : @is_locally_metric_lipschitz R (M m) (M n) U p.
Local Notation hFlat := (@current_rectifiable_simple_density_flat R h2 m d U hU K xi T hXi hT).
Local Notation Q y r := (@map_slice_ball_quotient R h2 m n k U hU p hp T hFlat y r).
Local Notation Form y r := (@map_slice_ball_form R h2 n y r).
Local Notation F psi := (fun x : X => theta x * pairing vertical (tv psi x)).
Local Notation H := (@hausdorff_measure R (I m) d).

(** Source for [slice_transverse_coordinate_ball_integral]: the
    coordinate numerator in Federer 4.3.1, p. 437, applied to the
    contraction of 4.3.11, p. 449. *)
Local Lemma slice_transverse_coordinate_ball_integral (psi : D) (y : Y) r :
  is_measure_subset_integral (Leb m) (p @^-1` Ball y r)
    (real_total_integrand (F psi))
    (ev (@map_slice_form_contraction R h2 m n k U hU p hp T hFlat (Form y r)) psi)%:E.
Proof.
pose a z := if pselect (Ball y r z) then 1 else 0 : R.
have hForm : Form y r = (fun z => a z*:Omega).
  apply: funext=> z; rewrite /map_slice_ball_form /a.
  by case: (pselect (Ball y r z))=> hz; rewrite ?scale1r ?scale0r.
have hC := @slice_transverse_coordinate_contraction R h2 n k U K theta hXi a.
have eH : H = Leb m.
  rewrite (addnC k n); apply: funext=> A.
  exact: (euclidean_hausdorff_spherical_lebesgue A).1.
have hA := @federer_4_3_8_1 R h2 m n k U hU K xi hXi T hT p hp (Form y r)
  (map_slice_ball_form_baire h2 y r) psi.
rewrite eH in hA hC.
pose u x := a (p x) * F psi x.
have hEqual : measure_almost_equal (Leb m)
    (real_total_integrand (fun x=>pairing (slice_rectifiable_contraction_field h2 xi p (Form y r) x) (tv psi x)))
    (real_total_integrand u).
  apply: (measure_almost_everywhere_mono (hLeb m) _ hC)=> x hx.
  exists (u x)%:E; rewrite !real_total_integrand_graph; split=> //.
  rewrite hForm; change ((pairing (@slice_rectifiable_contraction_field R h2 m n k xi p
    (fun z=>a z*:Omega) x) (tv psi x))%:E = (u x)%:E).
  by rewrite hx (bilZl (@pairing_bilinear R X R^o k)) /u mulrA.
have hI := @measure_integral_almost_equal R X (Leb m) (hLeb m) _ _ _ hA hEqual.
apply: (@real_subset_integral_total R X (Leb m) (p @^-1` Ball y r) (F psi) u _ _ _).2 hI.
- move=> x hx; by rewrite /u /a; case: (pselect (Ball y r (p x)))=> [h|h]; [rewrite mul1r|case: h].
- move=> x hx; by rewrite /u /a; case: (pselect (Ball y r (p x)))=> [h|h]; [case: hx|rewrite mul0r].
Qed.

(** Source for [slice_transverse_coordinate_means]: the ball-mean
    limit defining the slice in Federer 4.3.11, p. 449, for the
    coordinate projection. The specified vertical integrals retain
    their actual values at z. *)
Theorem slice_transverse_coordinate_means (z : Y) (S : C k) :
  (forall psi : D, exists (H0 : Z -> R),
    is_measure_summable (Leb m) (real_total_integrand (F psi)) /\
    (forall y : Y, is_measure_summable (Leb k) (real_total_integrand (fun w=>F psi (join (y,w))))) /\
    is_measure_summable (Leb k) (real_total_integrand H0) /\
    (forall y, measure_almost_everywhere (Leb k) [set w | `|F psi (join (y,w))|<=H0 w]) /\
    measure_almost_everywhere (Leb k) [set w | forall e : R, 0<e -> exists r : R,
      0<r /\ forall y : I n, mdist y (z:I n)<r -> `|F psi (join (y,w))-F psi (join (z,w))|<e] /\
    is_measure_integral (Leb k) (real_total_integrand (fun w=>F psi (join (z,w)))) (ev S psi)%:E) ->
  @is_map_slice_at R h2 m n k U hU p hp T hFlat z S.
Proof.
move=> hTests psi.
have [H0 [hu [hF [hH [hB [hP hS]]]]]] := hTests psi.
have [J [hJ [hVal [hCont hFubini]]]] := @slice_transverse_fibre_integrals R n k
  (F psi) H0 z hu hF hH hB hP.
have eS := EFin_inj (measure_integral_unique hS (hVal z)).
have hBall r : ev (Q z r) psi = @slice_iterated_scalar_ball_mean R n J z r.
  have hI := slice_transverse_coordinate_ball_integral psi z r.
  have hJ0 := hFubini (Ball z r) _ hI.
  have hJ1 := @slice_iterated_subset_scalar_integral_spec R (M n) (Leb n) (hLeb n)
    (Ball z r) J (@slice_iterated_ball_measurable R n z r) hJ.
  have he := EFin_inj (measure_integral_unique hJ0 hJ1).
  rewrite /map_slice_ball_quotient current_value_scale he /slice_iterated_scalar_ball_mean.
  exact: mulrC _ _.
rewrite eS.
have hLim := @slice_transverse_ball_limit R n z J hJ hCont.
move=> e he; have [r [hr hR]] := hLim e he.
by exists r; split=> // s hs hsr; rewrite hBall; exact: hR.
Qed.
End CoordinateMeans.
