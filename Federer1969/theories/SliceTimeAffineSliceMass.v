(** Federer (1969), 4.3.9 (3), p. 446: the mass estimate
    of the projected ball quotient passes first to its
    slice and then to the integral over a Borel set. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormRegularity
  InnerNorm InnerMetric InnerOwnNormTopology HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLebesgueDimensions EuclideanBallVolume
  CurrentDomain CurrentSpaces CurrentCartesianDomain CurrentHomotopyUP CurrentHomotopyDomain
  CurrentAffineHomotopySealed CurrentAffineHomotopyLocalLipschitz
  CurrentFlatTimeCylinder CurrentCompactTimeCylinder CurrentDegreeTransport
  CurrentMassSealed CurrentFiniteMassHomogeneity CurrentEvaluation CurrentPointEvaluation
  FlatCurrentsUP FlatCurrentFinite SmoothCompactSet LipschitzUP LipschitzConstant
  LipschitzConstantSealed OpenLocalLipschitzCompact
  MapSliceTopAction MapSliceBallForm MapSliceImage MapSliceCurrent MapSliceContinuity
  MapSliceLimitExtension MapSliceDefinition SlicePropertiesFlat
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureDerivationContext
  MeasureIntegralUP MeasureSubsetIntegral TopologicalBorel BorelRegularMeasureUP
  MetricClosedBalls PartialFunctionBasic
  SliceTimeProducts SliceTimeDegreeTransport SliceTimeVariation SliceTimeAffineMeasure
  SliceTimeAffineBall SliceTimeDensityBound SliceTimeProjectionLimits.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [slice_time_total_projection]: the projection
    in Federer 4.3.9 (3), p. 446, is used on the almost
    everywhere flat slices of 4.3.2 (4), p. 438. This
    total representative assigns zero where the flat
    pushforward is undefined. *)
Definition slice_time_total_projection (R : realType) (h2 : (1 + 1 : R) != 0)
    N p (U : set (R_n R N))
    (hU : forall x, U x -> norm_domain_interior (inner_norm
      (@euclidean_inner_productP R N)) U x)
    (S : @current_space R h2 N.+1 (@current_homotopy_product_domain R N setT U)
      (@current_cartesian_domain_open R 1 N (@current_homotopy_time_domain R setT) U
        (@current_homotopy_time_domain_open R setT (slice_time_full_interval R)) hU) p) :
    @current_space R h2 N U hU p :=
  if pselect (@is_flat_current R h2 N.+1 p (@current_homotopy_product_domain R N setT U)
      (@current_cartesian_domain_open R 1 N (@current_homotopy_time_domain R setT) U
        (@current_homotopy_time_domain_open R setT (slice_time_full_interval R)) hU) S)
    is left hS then @slice_time_projected_current R h2 N U hU p S hS else 0.

Section SliceTimeAffineSliceMass.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N j p m : nat.
Hypothesis e : m = (j+p)%N.
Local Notation n := (j.+1).
Local Notation X := (R_n R N).
Local Notation Z := (R_n R N.+1).
Local Notation Y := (R_n R n).
Local Notation Nrm d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hNrm d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation M d := (real_norm_metric_space (hNrm d)).
Local Notation A := (@current_homotopy_time_domain R setT).
Local Notation hA := (@current_homotopy_time_domain_open R setT (slice_time_full_interval R)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior (Nrm N) U x.
Local Notation V := (@current_homotopy_product_domain R N setT U).
Local Notation hV := (@current_cartesian_domain_open R 1 N A U hA hU).
Local Notation CX d := (@current_space R h2 N U hU d).
Local Notation FlatZ d := (@is_flat_current R h2 N.+1 d V hV).
Local Notation MX d := (@CurrentMass.value R h2 N d U hU).
Local Notation valX := (@current_value R h2 N U hU p).
Local Notation valZ := (@current_value R h2 N.+1 V hV p).
Local Notation Test := (@current_test_space R h2 N U hU p).
Local Notation H f g := (@CurrentAffineHomotopy.value R N n f g).
Variable K : smooth_compact_set (hNrm N) U.
Variable T : CX m.
Hypothesis hTK : @is_flat_current_supported_in R h2 N m U hU K T.
Hypothesis hTFin : (MX m T < +oo)%E.
Local Notation KC := (@current_compact_time_cylinder R N setT U (slice_time_full_interval R) K).
Let hTF : @is_flat_current R h2 N m U hU T := ex_intro _ K hTK.
Local Notation P0 := (slice_time_product T).
Local Notation eP := (slice_time_product_slice_degree e).
Local Notation P := (@current_degree_transport R h2 N.+1 V hV m.+1 (p+n) eP P0).
Let hPF := @slice_time_flat_transport R h2 N.+1 V hV m.+1 (p+n) eP P0
  (@slice_time_product_flat R h2 N U hU m T hTF).
Variables f g : X -> Y.
Hypotheses (hF : @is_locally_metric_lipschitz R (M N) (M n) U f)
  (hG : @is_locally_metric_lipschitz R (M N) (M n) U g).
Variable L : R.
Hypotheses (hLKf : @is_metric_lipschitz_bound R (M N) (M n) (smooth_compact_carrier K) f L)
  (hLKg : @is_metric_lipschitz_bound R (M N) (M n) (smooth_compact_carrier K) g L).
Local Notation h := (H f g).
Let hL := @current_affine_homotopy_locally_lipschitz R N n f g setT
  (slice_time_full_interval R) U hU hF hG.
Local Notation Mu := (@slice_time_affine_measure R h2 N n m j U hU T hTFin f g L).
Local Notation Ball y r := (@metric_closed_ball R [the metricType R of M n] y r).
Local Notation phi y r := (@map_slice_ball_form R h2 n y r).
Local Notation Vol r := (euclidean_unit_ball_volume R n * r^+n).
Local Notation S y r := (@map_slice_form_contraction R h2 N.+1 n p V hV h hL P hPF (phi y r)).
Local Notation hPhi y r := (@map_slice_ball_form_baire R h2 n y r).
Local Notation hSF y r :=
  (@slice_time_contraction_supported_flat R h2 N j p m e U hU h hL T hTF (phi y r) (hPhi y r)).
Local Notation Push S hS := (@slice_time_projected_current R h2 N U hU p S hS).
Local Notation Q y r := (Push (S y r) (hSF y r)).
Local Notation Sliced y := (@map_slice R h2 N.+1 n p V hV h hL P hPF y).
Local Notation Projected y := (@slice_time_total_projection R h2 N p U hU (Sliced y)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).

(** Source for [slice_time_affine_slice_mass_upper]: integration
    of the projected slice mass in Federer 4.3.9 (3), p. 446.
    The quotient has the true slice limit of 4.3.1, p. 437,
    and the derivative comparison integrates over the original
    Borel set by 2.9.7, pp. 155–156. *)
Lemma slice_time_affine_slice_mass_upper (B : set (M n)) (hB : borel_set B) :
  (measure_subset_upper_integral Leb B
    (partial_function_total (fun y : M n => MX p (Projected y))) <= Mu B)%E.
Proof.
have hL0 := hLKf.1.
have hMeasure := @slice_time_affine_measure_derivation R h2 N n m j U hU
  K T hTK hTFin f g hF hG L hL0.
have hMu := derivation_measure_law hMeasure.
have hMuFin := @slice_time_affine_measure_finite R h2 N n m j U hU
  K T hTK hTFin f g hF hG L hL0.
have hP0K := @flat_current_time_cylinder R h2 N m setT U (slice_time_full_interval R) hU K T hTK.
have hPK := @slice_time_flat_transport_supported R h2 N.+1 V hV m.+1 (p+n)
  eP KC P0 hP0K.
pose Quot y r := (Vol r)^-1 *: Q y r.
apply: (@slice_time_mass_upper_integral_from_quotients R h2 N n p U hU
  Mu hMeasure (fun y => Projected y) Quot B hMuFin).
- (* Euclidean distance and Borel regularity, Federer 1.7.1,
     p. 28, and 2.6.5, p. 120. *)
  have hBI := (@inner_own_norm_borel_iff R Y _ (@euclidean_inner_productP R n) B).2 hB.
  exact (@borel_regular_borel_measurable R
    [the topologicalType of inner_metric_space (@euclidean_inner_productP R n)]
    Leb hLeb (euclidean_lebesgue_borel_regular R n) B hBI).
- (* Almost everywhere compact flat slice, Federer 4.3.2 (4), p. 438. *)
  have hLip := @norm_open_local_lipschitz_compact R Z Y (Nrm N.+1) (Nrm n)
    (hNrm N.+1) (hNrm n) V h (smooth_compact_carrier KC) hV hL
    (smooth_compact_is_compact KC) (smooth_compact_in_domain KC).
  have hExists := @federer_4_3_2_4 R h2 N.+1 n V hV h hL KC _
    (LipschitzConstant.laws hLip) p P hPK hPF.
  apply: (measure_almost_everywhere_mono hLeb _ hExists)=> y [hAt hYK] psi.
  have hFlat : FlatZ p (Sliced y) := ex_intro _ KC hYK.
  have hSptY := @flat_current_supported_support R h2 N.+1 p V hV KC _ hYK.
  have [rho hRho] := @slice_time_projection_common_test R h2 N p U hU KC psi.
  have hQ r : valX (Quot y r) psi =
      valZ (@map_slice_ball_quotient R h2 N.+1 n p V hV h hL P hPF y r) rho.
    have hSK := @federer_4_3_1_flat R h2 N.+1 n V hV h hL p KC P hPF
      (phi y r) (hPhi y r) hPK.
    have hSptQ := @flat_current_supported_support R h2 N.+1 p V hV KC _ hSK.
    by rewrite /Quot /map_slice_ball_quotient !current_value_scale (hRho _ (hSF y r) hSptQ).
  have hY : valX (Projected y) psi = valZ (Sliced y) rho.
    rewrite /slice_time_total_projection; case: pselect=> [hY|hy].
    - exact: hRho _ hY hSptY.
    - by exfalso; exact: hy hFlat.
  by rewrite (funext hQ) hY; exact: hAt rho.
- move=> y r hr.
  have hVol : 0 < Vol r :=
    mulr_gt0 (euclidean_unit_ball_volumeE R n).2 (exprn_gt0 n hr).
  have hBall := @slice_time_affine_ball_mass R h2 N j p m e U hU K T hTK
    hTFin f g hF hG L hLKf hLKg y r (ltW hr).
  have hFinite : (Mu (Ball y r) < +oo)%E.
    exact: le_lt_trans (measure_mono hMu (subsetT (Ball y r))) hMuFin.
  have hNum : Mu (Ball y r) \is a fin_num.
    rewrite (ge0_fin_numE (measure_nonnegative hMu _)); exact: hFinite.
  have hMass := @current_finite_mass_homogeneous R h2 N p U hU
    (Q y r) ((Vol r)^-1) (le_lt_trans hBall hFinite).
  have hInv : 0 <= (Vol r)^-1 by rewrite invr_ge0; exact: ltW hVol.
  rewrite /Quot hMass (ger0_norm hInv).
  have hNumEq : Mu (Ball y r) = (fine (Mu (Ball y r)))%:E by rewrite fineK.
  have hInvE : (0 <= ((Vol r)^-1)%:E)%E by rewrite lee_fin.
  rewrite [fine (Mu (Ball y r)) * (Vol r)^-1]mulrC EFinM -hNumEq.
  exact (@lee_wpmul2l R ((Vol r)^-1)%:E hInvE _ _ hBall).
Qed.
End SliceTimeAffineSliceMass.
