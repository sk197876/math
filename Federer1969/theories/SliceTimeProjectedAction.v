(** Federer (1969), 4.3.9 (2), p. 446: evaluate the projection
    of the contraction on a spatial test. The original support
    properness supplies a compact replacement of the pullback test. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormRegularity
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations ScalarCoefficients
  EuclideanInnerProduct EuclideanBlockLinearMaps AlternatingForms
  AlternatingDual AlternatingProduct AlternatingPairing ExteriorHomogeneousProducts
  CurrentSpaces CurrentDomain CurrentCartesianDomain CurrentCartesianProjections
  CurrentHomotopyUP CurrentHomotopyDomain LipschitzUP SmoothTestSpaces
  SmoothCompactSet CurrentMassSealed
  CurrentProperPullbackTests CurrentProperSupport CurrentCompactMapProper CurrentLipschitzCompactImage
  CurrentPushforwardSealed CurrentMapDifferential
  SmoothFormPullbackUP SmoothFormPullbackSealed SmoothTestEvaluation FlatCurrentsUP
  CurrentFlatSmoothPushforward CurrentIntegrationCriterion NormalisedCurrentSealed
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  CurrentRadonSupport MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralAlmostEquality SummableRealFunctionUP
  MapSliceCurrent MapSliceTopAction MapSliceSupport SliceTimeProducts SliceTimeBaireContraction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceTimeProjectedAction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N n p : nat.
Local Notation X := (R_n R N).
Local Notation Z := (R_n R N.+1).
Local Notation Y := (R_n R n).
Local Notation Nrm d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hNrm d :=
  (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation M d := (real_norm_metric_space (hNrm d)).
Local Notation A := (@current_homotopy_time_domain R setT).
Local Notation hA :=
  (@current_homotopy_time_domain_open R setT (slice_time_full_interval R)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior (Nrm N) U x.
Local Notation V := (@current_homotopy_product_domain R N setT U).
Local Notation hV := (@current_cartesian_domain_open R 1 N A U hA hU).
Local Notation Full := (fun _ : Y => True).
Local Notation hFull := (fun (y : Y) (_ : True) =>
  @norm_full_domain_interior R Y (Nrm n) y).
Local Notation CT := (current_domain R N.+1 V).
Local Notation CZ d := (@current_space R h2 N.+1 V hV d).
Local Notation FlatZ d := (@is_flat_current R h2 N.+1 d V hV).
Local Notation DX d := (@current_test_space R h2 N U hU d).
Local Notation tvZ d := (@current_test_value R h2 N.+1 V hV d).
Local Notation tvX d := (@current_test_value R h2 N U hU d).
Local Notation valZ d := (@current_value R h2 N.+1 V hV d).
Local Notation valX d := (@current_value R h2 N U hU d).
Local Notation ESZ d := (@current_smooth_space R h2 N.+1 V hV d).
Local Notation ESX d := (@current_smooth_space R h2 N U hU d).
Local Notation sz d := (@current_smooth_value R h2 N.+1 V hV d).
Local Notation sx d := (@current_smooth_value R h2 N U hU d).
Local Notation hEX d := (@current_smooth_space_laws R h2 N U hU d).
Local Notation incX d := (smooth_test_inclusion (hEX d)).
Local Notation q := (@euclidean_last_block_map R 1 N).
Local Notation hq := (@slice_time_projection_image R N U).
Local Notation hqL := (@slice_time_projection_local R N U hU).
Local Notation hqS := (@current_cartesian_last_projection_smooth R 1 N A U hA hU).
Local Notation hWedge := (scalar_bilinear R).
Variable h : Z -> Y.
Hypothesis hL : @is_locally_metric_lipschitz R (M N.+1) (M n) V h.
Hypothesis hh : norm_class_all_orders (hNrm N.+1) (hNrm n) V h.
Local Notation Dh z := (@current_map_differential R N.+1 n V h z).
Local Notation pq := (@SmoothFormPullback.operator R h2 N.+1 N p
  V U hV hU q hq hqS).
Variable P : CZ (p+n).
Hypothesis hPF : FlatZ (p+n) P.
Hypothesis hRep : @is_integration_representable_current R h2 N.+1 (p+n) V hV P.
Hypothesis hFin : (@CurrentMass.value R h2 N.+1 (p+n) V hV P < +oo)%E.
Local Notation mu := (@NormalisedCurrent.measure R h2 N.+1 (p+n) V hV P hRep).
Local Notation xi := (@NormalisedCurrent.auxiliary_density R h2 N.+1 (p+n) V hV P hRep).
Local Notation Spt d T := (@current_support R h2 N.+1 V hV d T).
Variable phi : Y -> A_m Y R^o n.
Hypothesis hPhi : is_map_slice_bounded_baire_form h2 phi.
Local Notation S := (@map_slice_form_contraction R h2 N.+1 n p V hV h hL P hPF phi).
Local Notation Raw := (fun (z : Z) (psi : DX p) =>
  form_reindex (esym (addnC p n))
    (form_wedge h2 hWedge (A_m_dual (hom_as_linear (Dh z)) (phi (h z)))
      (A_m_dual (hom_as_linear q) (tvX p psi (q z))))).

(** Source for [slice_time_projected_test_action]: the first
    equality in the proof of Federer 4.3.9 (2), p. 446.
    The contracted current tested after projection is the
    original integral of the two pullbacks wedged in the
    printed order. *)
Lemma slice_time_projected_test_action (hSF : FlatZ p S) (psi : DX p) :
  is_measure_integral mu (real_total_integrand
    (fun z : CT => pairing (xi z) (Raw (set_val z) psi)))
    (valX p (@slice_time_projected_current R h2 N U hU p S hSF) psi)%:E.
Proof.
have hSptS : Spt p S `<=` Spt (p+n) P.
  move=> z hz.
  (* Support inclusion in Federer 4.3.1, p. 435. *)
  exact: (@federer_4_3_1_support R h2 N.+1 n p V hV h hL P hPF phi hPhi z hz).2.
have [L hL'] := hPF.
have hPC := @flat_supported_current_compact R h2 N.+1 (p+n) V hV L P hL'.
have hSCompact : @compact (M N.+1) (Spt p S).
  have [J hJ] := hSF.
  exact: (@flat_supported_current_compact R h2 N.+1 p V hV J S hJ).
have hCont := norm_class_continuous (hqS 0%N).
have hPProper := @current_compact_map_proper R h2 N.+1 N (p+n) V U hV
  P q hq hCont hPC.
have hSProper := @current_compact_map_proper R h2 N.+1 N p V U hV
  S q hq hCont hSCompact.
have [K hK] := smooth_test_support_bound (hEX p) psi.
(* Proper pullback tests in Federer 4.1.14, p. 371. *)
have [Wmake [_ [W [hW [hPW [hWV hReplace]]]]]] :=
  @current_proper_pullback_tests R h2 N.+1 N p (p+n) V U hV hU
    P q hq hqS hPProper K.
pose rho := Wmake (incX p psi).
have hRho z : W z -> tvZ p rho z = sz p (pq (incX p psi)) z.
  exact: (hReplace (incX p psi) hK z).
have hValue : valX p (@slice_time_projected_current R h2 N U hU p S hSF) psi
    = valZ p S rho.
  rewrite /slice_time_projected_current
    (@current_flat_lipschitz_pushforward_smooth R h2 N.+1 N p V U hV hU
      q hq hqL S hSF hqS hSProper).
  apply: (@CurrentPushforward.laws R h2 N.+1 N p V U hV hU
    S q hq hqS hSProper psi rho).
  exists W; split=> //.
  split; first by move=> z hz; apply: hPW; exact: hSptS.
  exact: conj hWV hRho.
rewrite hValue.
have hBase := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 N.+1 (p+n) V hV P hRep).
have hm := distribution_representation_measure hBase.
have hIntegral := @slice_time_baire_test_action R h2 N.+1 n p V hV h hL hh
  P hPF hRep hFin phi hPhi rho.
have hSupport := @current_radon_outside_support_null R h2 N.+1 (p+n)
  V hV P hRep.
apply: (@measure_integral_almost_equal R CT mu hm _ _ _ hIntegral).
apply: (measure_almost_everywhere_mono hm _ hSupport)=> z hz.
have hzU := set_valP z.
have hDq := @current_cartesian_last_projection_differential R 1 N
  A U hA hU (set_val z) hzU.
have hPullQ := @smooth_form_pullback_values R N.+1 N p V U (ESX p) (ESZ p)
  (sx p) (sz p) q pq
  (@SmoothFormPullback.laws R h2 N.+1 N p V U hV hU q hq hqS)
  (incX p psi) (set_val z) q hzU hDq.
exists (pairing (xi z) (Raw (set_val z) psi))%:E.
by split; rewrite real_total_integrand_graph // /slice_time_baire_pairing
  (hRho _ (hPW _ hz)) hPullQ.
Qed.
End SliceTimeProjectedAction.
