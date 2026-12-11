(** Allard (1972), 5.2(2)(b), pp. 446–447.
    Angular coordinate windows generate the open sets of
    the punctured ball. The radial law on these windows
    identifies the scaled weight there. The mass estimate
    at the origin extends the identity across the vertex. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric InnerNormalization HilbertFormCompactness
  MetricClosedBalls CoveringFamilyUP MetricSubsetBackground MetricDensities EuclideanBallVolume
  RealNormUP NormRegularity NormRegularityOperations PartialFunctionUP
  RealMetricBackground
  MeasureUP MeasureBasic MeasurePushforward MeasureRestriction MeasureScaleIntegral
  MeasureNullModification OpenSubspaceMeasure RadonBorelRegularity
  BorelRegularHomeomorphicPushforward BorelRegularMeasureUP MeasureScaleBorelRegular.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardLocalFiniteAmbient AllardLocalWeightRegularity
  AllardLocalVarifoldSimilarity AllardStationaryBallEquality AllardZeroSetTangencyOpen
  AllardRadialCumulativeMeasures
  AllardConicalConstantZero AllardConicalAngularDerivative AllardConicalAngularBoxes
  AllardConicalAngularMass AllardPolarMeasureAgreement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StationaryHomothety.
Variables (R : realType) (n k : nat) (b : R).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation dir := (inner_normalize IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation U := (@metric_open_ball R X (0 : X) b).
Local Notation A := [set x : X | 0 < N x < b].
Local Notation T := (@metric_subset R X A).
Local Notation inc := (set_val : T -> X).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Variable V : set L -> \bar R.
Local Notation ambient := (@allard_local_to_ambient R n k U V).
Local Notation mu := (varifold_weight ambient).
Local Notation eta := (@allard_local_total_first_variation R n k U V).
Local Notation alpha := (euclidean_unit_ball_volume R k).
Local Notation C r := (@metric_closed_ball R X (0 : X) r).

Theorem allard_5_2_2_homothety (c lambda : R) :
  (0 < k)%N -> 0 < b ->
  allard_local_varifold V -> eta U = 0%E ->
  partial_function_graph (metric_density k mu) 0 c%:E ->
  (mu U <= (c*alpha*b^+k)%:E)%E ->
  0 < lambda < 1 ->
  forall B, B `<=` U ->
    mu ((fun x : X => (lambda *: x : X)) @` B) = ((lambda^+k)%:E * mu B)%E.
Proof.
move=> k0 b0 is_V stationary density bound /andP [lambda0 lambda1] B B_U.
have open_U := @metric_open_ball_open R X 0 b.
have A_E : A = U `\` [set (0:X)].
  apply/seteqP; split=> x.
  - move=> /andP [x0 xb]; split.
    + by change (is_true (mdist (0:X) x < b)); rewrite inner_metric_distanceE sub0r inner_normN.
    + by move=> zero_x; change (x=0) in zero_x; move: x0; rewrite zero_x inner_norm0 ltxx.
  - move=> [xb x0]; apply/andP; split.
    + rewrite inner_norm_gt0; exact/eqP.
    + by change (is_true (mdist (0:X) x < b)) in xb; rewrite inner_metric_distanceE sub0r inner_normN in xb.
have total_mu : mu setT = V setT.
  by rewrite /varifold_weight /allard_local_to_ambient /measure_pushforward !preimage_setT.
have finite : (mu U < +oo)%E := le_lt_trans bound (ltry _).
have equal_U : mu U = V setT.
  rewrite /varifold_weight /allard_local_to_ambient /measure_pushforward.
  congr V; by apply/seteqP; split=> // z _; exact: set_valP z.
have finite_V : (V setT < +oo)%E by rewrite -equal_U.
have [measure_mu radon_mu] := allard_3_1
  (@allard_finite_local_to_ambient_varifold R n k U V open_U is_V finite_V).
have regular_mu := radon_borel_regular measure_mu radon_mu.
have finite_mu : (mu setT < +oo)%E by rewrite total_mu.
pose f (x : X) := (lambda *: x : X).
pose g (x : X) := (lambda^-1 *: x : X).
have lambda_ne : lambda != 0 by rewrite gt_eqF.
have gK : cancel g f by move=> x; rewrite /g /f scalerA mulfV ?scale1r.
have fK : cancel f g by move=> x; rewrite /g /f scalerA mulVf ?scale1r.
have continuous_f : continuous f.
  have -> : f = @allard_similarity R n lambda 0.
    by apply: funext=> x; rewrite /f /allard_similarity subr0.
  exact: (@allard_similarity_continuous R n lambda 0 lambda0).
have continuous_g : continuous g.
  have -> : g = @allard_similarity_inverse R n lambda 0.
    by apply: funext=> x; rewrite /g /allard_similarity_inverse add0r.
  exact: (@allard_similarity_inverse_continuous R n lambda 0 lambda0).
pose push := measure_pushforward g mu.
have measure_push := measure_pushforward_is_measure g measure_mu.
have regular_push := @borel_regular_homeomorphic_pushforward R X X mu measure_mu
  g f gK fK continuous_g continuous_f regular_mu.
pose scale := (lambda^+k)^-1.
have scale0 : 0 < scale by rewrite /scale invr_gt0 exprn_gt0.
pose scaled := measure_scale scale push.
have measure_scaled := measure_scale_is_measure measure_push scale0.
have regular_scaled : is_borel_regular_measure scaled.
  exact: (@measure_scale_borel_regular R X push measure_push scale scale0 regular_push).
have finite_scaled : (scaled setT < +oo)%E.
  have fin : mu setT \is a fin_num.
    by rewrite (ge0_fin_numE (measure_nonnegative measure_mu _)).
  rewrite /scaled /measure_scale /push /measure_pushforward preimage_setT -(fineK fin) -EFinM.
  exact: ltry.
have scaledE D : scaled D = (scale%:E * mu (f @` D))%E.
  rewrite /scaled /measure_scale /push /measure_pushforward.
  have -> : g @^-1` D = f @` D.
    apply/seteqP; split.
    - move=> x gx; exists (g x)=> //; exact: gK.
    - by move=> x [y Dy <-]; change (D (g (f y))); rewrite fK.
  by [].
pose m := @open_subspace_measure R X A mu.
pose m' := @open_subspace_measure R X A scaled.
have measure_m : @is_measure R T m := @open_subspace_measure_is_measure R X A mu measure_mu.
have measure_m' : @is_measure R T m' := @open_subspace_measure_is_measure R X A scaled measure_scaled.
have regular_m : @is_borel_regular_measure R T m.
  exact: open_subspace_borel_regular measure_mu regular_mu.
have regular_m' : @is_borel_regular_measure R T m'.
  exact: open_subspace_borel_regular measure_scaled regular_scaled.
have fin_m : (m setT < +oo)%E.
  exact: le_lt_trans (measure_mono measure_mu (subsetT (inc @` setT))) finite_mu.
have fin_m' : (m' setT < +oo)%E.
  exact: le_lt_trans (measure_mono measure_scaled (subsetT (inc @` setT))) finite_scaled.
have compare_rays r lo hi (range_r : 0 < r < b) :
    m [set z : T | N (inc z) <= r /\ forall i, lo i < dir (inc z) i < hi i] =
    m' [set z : T | N (inc z) <= r /\ forall i, lo i < dir (inc z) i < hi i].
  pose angular := @allard_5_2_2_angular_box R n lo hi.
  pose cone := A `&` [set x : X | 0 < angular x].
  have smooth_angular : norm_class_all_orders hN hAbs (U `\` [set (0:X)]) angular.
    move=> j; apply: norm_class_open_restriction; last exact: allard_5_2_2_angular_box_smooth.
    + move=> x [_ nonzero]; exact/eqP.
    + move=> x; rewrite -A_E=> Ax.
      have open_A : open A.
        change (open ((fun x : X => (N x : real_line_metric R)) @^-1`
          (`]0,b[%classic : set (real_line_metric R)))).
        apply: open_comp; last exact: interval_open.
        by move=> y _; exact: allard_base_radius_continuous.
      exact: open_norm_domain_interior open_A Ax.
  have hom_angular x u : (U `\` [set (0:X)]) x -> 0 < u ->
      (U `\` [set (0:X)]) (u *: x) -> angular (u *: x) = angular x.
    by move=> _ u0 _; exact: allard_5_2_2_angular_box_scale.
  have cut := @allard_5_2_2_angular_mass_scale R n k b V angular c r lambda
    k0 b0 is_V stationary density bound smooth_angular hom_angular range_r
    (andb_true_intro (conj lambda0 lambda1)).
  rewrite -A_E in cut.
  have image_cut : inc @` [set z : T | N (inc z) <= r /\ forall i, lo i < dir (inc z) i < hi i] =
      C r `&` cone.
    apply/seteqP; split.
    - move=> x [z [radius_z angles] <-]; split.
      + by change (is_true (mdist (0:X) (inc z) <= r)); rewrite inner_metric_distanceE sub0r inner_normN.
      + split; first exact: set_valP z.
        exact: (allard_5_2_2_angular_box_positive _ _ _).2 angles.
    - move=> x [radius_x [Ax ang_x]].
      exists (exist _ x (mem_set Ax)); last by [].
      split.
      + change (is_true (mdist (0:X) x <= r)) in radius_x.
        by rewrite inner_metric_distanceE sub0r inner_normN in radius_x.
      + exact: (allard_5_2_2_angular_box_positive _ _ _).1 ang_x.
  have image_f : f @` (C r `&` cone) = C (lambda*r) `&` cone.
    apply/seteqP; split.
    - move=> x [y [ry [Ay plus]] <-]; split.
      + change (is_true (mdist (0:X) (f y) <= lambda*r)).
        rewrite inner_metric_distanceE sub0r inner_normN /f inner_normZ (gtr0_norm lambda0).
        change (is_true (mdist (0:X) y <= r)) in ry.
        rewrite inner_metric_distanceE sub0r inner_normN in ry.
        exact (@ler_wpM2l R lambda (ltW lambda0) _ _ ry).
      + split.
        * have /andP [y0 yb] := Ay.
          change (is_true (0 < N (f y) < b)).
          rewrite /f inner_normZ (gtr0_norm lambda0); apply/andP; split.
          -- by rewrite mulr_gt0.
          -- have small : lambda * N y < N y by rewrite -{2}(mul1r (N y)) (ltr_pM2r y0).
             exact: lt_trans small yb.
        * change (is_true (0 < angular (f y))).
          by rewrite /f /angular allard_5_2_2_angular_box_scale.
    - move=> x [rx [Ax plus]].
      have [r0 rb] := andP range_r.
      have x0 : 0 < N x := (andP Ax).1.
      have ilambda0 : 0 < lambda^-1 by rewrite invr_gt0.
      have ry : N (g x) <= r.
        change (is_true (mdist (0:X) x <= lambda*r)) in rx.
        rewrite inner_metric_distanceE sub0r inner_normN in rx.
        rewrite /g inner_normZ (gtr0_norm ilambda0).
        by rewrite mulrC (ler_pdivrMr _ _ lambda0) [r*lambda]mulrC.
      have Ay : A (g x).
        change (is_true (0 < N (g x) < b)).
        apply/andP; split; last exact: le_lt_trans ry rb.
        rewrite /g inner_normZ (gtr0_norm ilambda0).
        exact: mulr_gt0 ilambda0 x0.
      exists (g x); last exact: gK.
      split.
      + by change (is_true (mdist (0:X) (g x) <= r)); rewrite inner_metric_distanceE sub0r inner_normN.
      + split=> //.
        change (is_true (0 < angular (g x))).
        by rewrite /g /angular allard_5_2_2_angular_box_scale.
  rewrite /m /m' /open_subspace_measure image_cut scaledE image_f cut.
  have power_nonzero : lambda^+k != 0 by rewrite (gt_eqF (exprn_gt0 k lambda0)).
  rewrite muleA -EFinM /scale (mulVf power_nonzero).
  by change (mu (C r `&` cone) = (1 * mu (C r `&` cone))%E); rewrite mul1e.
have equal_m := @allard_finite_radial_angular_agreement R n b m m' b0
  measure_m measure_m' regular_m regular_m' fin_m fin_m' compare_rays.
have scaled_on_A D : D `<=` A -> mu D = scaled D.
  move=> D_A.
  have image : inc @` (inc @^-1` D) = D.
    apply/seteqP; split.
    - by move=> x [z Dz <-].
    - by move=> x Dx; exists (exist _ x (mem_set (D_A x Dx))).
  by have h := congr1 (fun m0 => m0 (inc @^-1` D)) equal_m;
    rewrite /m /m' /open_subspace_measure image in h.
have null_mu : mu [set (0:X)] = 0%E.
  have fin0 : mu [set (0:X)] \is a fin_num.
    rewrite (ge0_fin_numE (measure_nonnegative measure_mu _)).
    exact: le_lt_trans (measure_mono measure_mu (subsetT _)) finite_mu.
  rewrite -(fineK fin0); congr (_%:E).
  apply: (@allard_5_2_2_radial_constant_zero R k b _ `|c*alpha| k0 b0 (normr_ge0 _)).
  move=> r range_r; have [r0 rb] := andP range_r.
  have ratio := @allard_5_2_2_radial_mass_constant R n k U V (0:X) b c
    open_U is_V stationary b0 (@subset_refl X U) density bound r range_r.
  have Cfin : mu (C r) \is a fin_num.
    rewrite (ge0_fin_numE (measure_nonnegative measure_mu _)).
    exact: le_lt_trans (measure_mono measure_mu (subsetT _)) finite_mu.
  have mono : (mu [set (0%R:X)] <= mu (C r))%E.
    apply: (@measure_mono R X mu measure_mu [set (0%R:X)] (C r))=> x ->.
    by change (is_true (mdist (0:X) (0:X) <= r)); rewrite mdistxx ltW.
  have compare := fine_le fin0 Cfin mono.
  have equal : fine (mu (C r)) = c*alpha*r^+k.
    by rewrite -ratio mulrAC mulVf ?gt_eqF ?exprn_gt0 // mul1r.
  rewrite (ger0_norm (fine_ge0 (measure_nonnegative measure_mu _))).
  apply: le_trans compare _; rewrite equal.
  exact (@ler_wpM2r R (r^+k) (exprn_ge0 k (ltW r0)) _ _ (ler_norm (c*alpha))).
have null_scaled : scaled [set (0:X)] = 0%E.
  rewrite scaledE.
  have -> : f @` [set (0:X)] = [set (0:X)].
    apply/seteqP; split.
    - by move=> x [y -> <-]; rewrite /f scaler0.
    - move=> x ->; exists (0:X); first by [].
      by rewrite /f scaler0.
  by rewrite null_mu mule0.
have equal_B : mu B = scaled B.
  have equal_cut := scaled_on_A (B `\` [set (0:X)])
    (ltac:(by rewrite A_E; move=> x [Bx not0]; split=> //; exact: B_U)).
  have equivalent x : x <> (0:X) -> (B `\` [set (0:X)]) x <-> B x.
    by move=> off0; split; [case | move=> Bx; split].
  by rewrite (@measure_null_modification_value R X mu measure_mu _ B _ null_mu equivalent)
    (@measure_null_modification_value R X scaled measure_scaled _ B _ null_scaled equivalent) in equal_cut.
rewrite scaledE in equal_B.
have power_nonzero : lambda^+k != 0 by rewrite (gt_eqF (exprn_gt0 k lambda0)).
have multiply := congr1 (fun z : \bar R => ((lambda^+k)%:E * z)%E) equal_B.
rewrite muleA -EFinM /scale (mulfV power_nonzero) in multiply.
change (((lambda^+k)%:E * mu B)%E = (1 * mu (f @` B))%E) in multiply.
by rewrite mul1e in multiply; symmetry.
Qed.

End StationaryHomothety.
