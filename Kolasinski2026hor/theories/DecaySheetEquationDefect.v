(** Kolasiński, Lemma 9.18, eq:fv:integrand. Stationarity and
    the support and trace estimates bound the residual first variation
    by the omitted mass of the thin cylinder over the open base. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct InnerProductUP InnerMetric InnerNorm
  EuclideanHomOperator EuclideanRectangularAdjoint HomSpaceTopology CoveringFamilyUP MetricClosedBalls
  NormMetricScaleContinuity HomInner
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureRestriction MeasureSupport MeasurePushforward
  MeasureAlmostUP MeasureAlmostBasic RestrictedAlmostEverywhere BorelRegularMeasureUP RadonMeasureUP RadonBorelRegularity RadonSupport
  RegularMeasurePushforward ExtendedRealOrderTopology MeasureIntegralUP SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariation AllardFirstVariationFunctional.
From Menne2012 Require Import ProjectionPairGeometry.
From MK2 Require Import Section8LemmaSetting HeightCylinderGeometry
  DecaySheetVerticalSupport DecaySheetVerticalIntegrand DecaySheetResidualIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySheetEquationDefect.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation GA := (projection_grassmann R n k).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation onorm := (@euclidean_operator_norm R k l).
Variables (T : GA) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Variables (V : set GB -> \bar R) (G : set (X n)).
Variables (s r0 epsilon delta B b : R) (Dtheta : E k -> Hom (E k) (E l)).
Variables (Z : E n -> E n) (DZ : E n -> Hom (E n) (E n)).
Local Notation W := (measure_restrict V (pi @^-1` G)).
Local Notation mu := (varifold_weight V).
Local Notation omitted := (measure_restrict mu (~` G)).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation vertical z := (hom_comp i (hom_comp (Dtheta (p z)) p)).
Local Notation height := (delta*(64*s)).
Local Notation C := (@mk2_closed_cylinder R n k T (0:X n) (64*s) height).
Local Notation D := (C `&` [set z : X n | N k (p z) < 64*s]).
Local Notation integrand := (@simplified_first_variation_integrand R n k DZ).

Theorem mk2_9_18_omitted_mass_bounds_test :
  mk2_8_2_projections T p q -> 0 < (2:R)^+18*s < r0 -> 0 <= epsilon <= 1/8 ->
  epsilon <= 2*delta -> delta <= 1 ->
  is_varifold V -> (V setT < +oo)%E -> measure_measurable mu G ->
  (forall z, measure_support mu z -> N n z < 4*r0 -> N l (q z) <= epsilon*N n z/4) ->
  is_first_variation_test_field setT Z DZ -> first_variation V DZ = 0 ->
  (forall z, 64*s <= N k (p z) \/ 256*s <= N l (q z) -> DZ z = 0) ->
  (forall z, N l (q z) < 128*s -> DZ z = vertical z) ->
  (forall x, N k x < 64*s -> onorm (Dtheta x) <= B) ->
  is_measure_integral W (real_total_integrand integrand) b%:E ->
  `|b| <= k%:R*B*fine (omitted D).
Proof.
move=> frame scale tolerance margin delta1 is_V finite_V measured_G cone test stationary zero outside_cutoff test_bound I_W.
have s0 : 0 < s.
  have two_pos : (0 < (2:R)^+18) := exprn_gt0 18 (ltr0n R 2).
  by move: (andP scale).1; rewrite -{1}(mulr0 ((2:R)^+18)) ltr_pM2l.
have measure_V := varifold_measure is_V.
have regular_V := borel_regular_is_regular measure_V (radon_borel_regular measure_V (varifold_radon is_V)).
have [measure_mu radon_mu] := allard_3_1 is_V.
have pre_measurable P := @regular_measure_pushforward_measurable_preimage R GB (X n) V
  measure_V regular_V pi P finite_V.
have measured_fibre := pre_measurable G measured_G.
have measured_C := radon_compact_measurable measure_mu radon_mu (@mk2_closed_cylinder_compact R n k T 0 (64*s) height).
pose B0 := metric_open_ball (0:X k) (64*s).
pose proj := (fun z : X n => (p z : X k)).
have continuous_p : continuous proj.
  apply: (@metric_fixed_lipschitz_continuous R (X n) (X k) proj 1 ler01)=> x y.
  rewrite !inner_metric_distanceE mul1r -(linB (hom_linear p)).
  exact: (menne_projection_contract (mk2_8_2_projections_menne frame) (x-y)).1.
have open_p : open (proj @^-1` B0).
  exact: (@open_comp (X n) (X k) proj B0 (fun z _ => continuous_p z) (metric_open_ball_open (0:X k) (64*s))).
have base_set : [set z : X n | N k (p z) < 64*s] = proj @^-1` B0.
  apply/seteqP; split=> z.
  - change (N k (p z) < 64*s -> mdist (0:X k) (p z) < 64*s).
    by rewrite inner_metric_distanceE sub0r inner_normN.
  change (mdist (0:X k) (p z) < 64*s -> N k (p z) < 64*s).
  by rewrite inner_metric_distanceE sub0r inner_normN.
have measured_D : measure_measurable mu D.
  rewrite base_set.
  exact: (@measure_measurable_intersection R (X n) mu measure_mu C (proj @^-1` B0) measured_C
    (@radon_open_measurable R (X n) mu radon_mu (proj @^-1` B0) open_p)).
have measured_capture := pre_measurable D measured_D.
pose rho := measure_restrict V (~` (pi @^-1` G)).
pose Cb := pi @^-1` D.
have measure_rho := measure_restrict_is_measure measure_V (~` (pi @^-1` G)).
have mass_E : rho Cb = omitted D by rewrite /rho /Cb /measure_restrict /varifold_weight /measure_pushforward preimage_setI preimage_setC.
have mass_finite : rho Cb \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative measure_rho Cb)).
  exact: le_lt_trans (measure_mono measure_V (subsetT _)) finite_V.
have support_V : measure_almost_everywhere V [set z : GB | measure_support mu z.1].
  exact: (@radon_support_complement_null R (X n) mu measure_mu radon_mu).
have support_rho := almost_everywhere_for_restricted_measure measure_V (~` (pi @^-1` G)) support_V.
have supported : measure_almost_everywhere rho [set z | (~ Cb z -> integrand z = 0) /\
    (Cb z -> `|integrand z| <= k%:R*B)].
  apply: (measure_almost_everywhere_mono measure_rho _ support_rho)=> z on_support.
  split.
  - move=> off.
    have vanish : DZ z.1 = 0.
      case: (lerP (64*s) (N k (p z.1)))=> [large_p|small_p]; first exact: zero _ (or_introl large_p).
      case: (lerP (256*s) (N l (q z.1)))=> [large_q|small_q]; first exact: zero _ (or_intror large_q).
      have thin := @mk2_9_18_vertical_test_thin_support R k l T p q s r0 epsilon z.1 delta
        frame scale tolerance margin small_p (ltW small_q) (cone _ on_support).
      exfalso; exact: off (conj thin small_p).
    rewrite /simplified_first_variation_integrand vanish.
    exact: (bil0l (inner_bilinear (hom_inner_productP _ _ _))).
  move=> [in_C small_p].
  have [p_norm q_norm] := mk2_8_2_projections_norms frame z.1.
  have [_ q_bound] : N k (p z.1) <= 64*s /\ N l (q z.1) <= height.
    by move: in_C; rewrite /mk2_closed_cylinder /mkset subr0 p_norm
      (linB (hom_eval_linear z.1)) hom_of_linearE q_norm.
  have height_bound : height <= 64*s.
    have scaled := @ler_wpM2r R (64*s) (mulr_ge0 (ler0n R 64) (ltW s0)) _ _ delta1.
    by rewrite mul1r in scaled.
  have small_q : N l (q z.1) < 128*s by apply: le_lt_trans (le_trans q_bound height_bound) _; rewrite ltr_pM2r ?ltr_nat.
  apply: le_trans (@mk2_9_18_vertical_variation_integrand_bound R k l T p q DZ z
    (Dtheta (p z.1)) frame (outside_cutoff z.1 small_q)) _.
  have size : onorm (Dtheta (p z.1)) <= B := test_bound _ small_p.
  exact: (@ler_wpM2l R (k%:R) (ler0n R k) _ _ size).
have I_V := @first_variation_integral R n k V Z DZ is_V test.
rewrite stationary in I_V.
have result := @mk2_9_18_residual_integral_bound R GB V (pi @^-1` G) Cb integrand
  0 b (fine (rho Cb)) (k%:R*B) measure_V measured_fibre measured_capture (esym (fineK mass_finite)) I_V I_W supported.
by rewrite sub0r normrN mass_E in result.
Qed.

End DecaySheetEquationDefect.
