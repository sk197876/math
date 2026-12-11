(** Federer (1969), 4.5.9, p. 488. The original top current and its
    smoothing approach one another in mass on every compact set, by
    the test-homotopy estimate and the variation gauge of 4.1.5. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Bilinear Hom RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  FiniteNormEquivalence EuclideanClosedSupportTube
  EuclideanClosedSupportTubeNorm
  AlternatingForms CurrentCoefficientNorms CurrentSpaces CurrentBoundary
  CurrentIntegrationCriterion CurrentRepresentableLinear CurrentAmbientVariation
  CurrentSmoothingOperators CurrentSmoothingRepresentable SmoothCompactSet
  SmoothTestEvaluation CompactSupportFunctionUP CompactCutoffUP
  CompactCutoffSealed FunctionLatticeUP DistributionVariationBasic
  RadonCompactScalarIntegral RadonMeasureUP RadonBorelRegularity
  RealIntegralFunctionalUP RealTotalCharacteristicBounds MeasureBasic
  MeasureUP SmoothingKernelUP SmoothingDilationUP
  SubgraphSmoothingLocalEstimate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphSmoothingMassLimit.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C d := (@current_space R h2 n Full hFull d).
Local Notation DT := (@current_test_space R h2 n Full hFull m.+1).
Local Notation cv := (@current_value R h2 n Full hFull m.+1).
Local Notation tv := (@current_test_value R h2 n Full hFull m.+1).
Local Notation hE := (@current_smooth_space_laws R h2 n Full hFull m.+1).
Local Notation A := (A_m X R^o m.+1).
Local Notation cm := (@current_form_comass R h2 n m.+1).
Local Notation hCM := (@current_form_comass_real_norm R h2 n m.+1).
Local Notation Rep d := (@is_integration_representable_current
  R h2 n d Full hFull).
Local Notation var d S hS := (@current_ambient_variation R h2 n d S hS).
Local Notation bdx := (@current_boundary R h2 n m Full hFull).
Variables (phi : X -> R) (family : R -> X -> R).
Hypotheses (hPhi : is_smoothing_kernel phi)
  (hFamily : is_smoothing_dilation phi family).
Variable T : C m.+1.
Local Notation Smooth := (@current_smoothing R h2 n m.+1 phi family
  hPhi hFamily T).
Local Notation Dif e := (Smooth e - T).

(** Source for [subgraph_smoothing_difference_representable]: the
    current T_e - T in the local mass estimate of Federer 4.5.9,
    p. 488, is representable by the original linearity of 4.1.7,
    p. 358, and the density of T_e in 4.1.18, p. 375. Supporting lemma. *)
Lemma subgraph_smoothing_difference_representable e :
  Rep m.+1 T -> 0 < e -> Rep m.+1 (Dif e).
Proof.
move=> hT he.
have hSm := current_smoothing_representable R h2 n m.+1 phi family
  hPhi hFamily T e he.
have hD := @represented_current_linear R h2 n m.+1 Full hFull
  (-1) T (Smooth e) hT hSm.
by rewrite scaleN1r addrC in hD.
Qed.

(** Source for [subgraph_smoothing_top_compact_mass_bound]: Federer
    4.5.9, p. 488. On a given compact K, choose a scalar cutoff equal to
    one on K. The boundary variation on the closed unit neighborhood
    of the cutoff support supplies a fixed finite constant. The exact
    gauge in 4.1.5, p. 349, then gives the compact mass bound. *)
Theorem subgraph_smoothing_top_compact_mass_bound
    (hTop : n = m.+1) (hB : Rep m (bdx T)) (K : set XT) :
  compact K -> exists c : R, 0 <= c /\
    forall e, 0 < e -> e < 1 -> forall hQ : Rep m.+1 (Dif e),
      (var m.+1 (Dif e) hQ K <= (e * c)%:E)%E.
Proof.
move=> hK.
have hh := @metric_hausdorff R XT.
have hLocal := @finite_norm_locally_compact R X n (@coordinate_basis R n)
  (@coordinate_basisP R n) NX hNX.
pose chi := @CompactCutoff.value R XT K hh hLocal hK.
have hCut := @CompactCutoff.laws R XT K hh hLocal hK.
have hPos x : 0 <= chi x := (andP (compact_cutoff_range hCut x)).1.
have hChi : positive_function_lattice
    (@compactly_supported_continuous_functions R XT) chi.
  split; [exact: compact_cutoff_function hCut | exact: hPos].
pose L := @Build_smooth_compact_set R X NX hNX Full
  (real_function_support chi) (fun _ _ => Logic.I) hChi.1.2.
pose F := euclidean_closed_support_tube (smooth_compact_carrier L) 1.
pose mu := var m (bdx T) hB.
have [hm hRadon] := @current_ambient_variation_laws R h2 n m (bdx T) hB.
have hCompF : compact (F : set XT).
  exact: (@euclidean_closed_support_tube_norm_compact R n
    (smooth_compact_carrier L) 1 (smooth_compact_is_compact L)).
have hFinite : mu F \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative hm F)).
  exact: (radon_compact_finite hRadon hCompF).
pose c := fine (mu F).
have hC : mu F = c%:E by rewrite /c fineK.
exists c; split; first exact: fine_ge0 (measure_nonnegative hm F).
move=> e he he1 hQ.
pose nu := var m.+1 (Dif e) hQ.
pose hNu := @current_ambient_variation_laws R h2 n m.+1 (Dif e) hQ.
pose D := @radon_positive_compact_integral R XT nu hNu.1 hNu.2.
have hInt := @radon_positive_compact_integral_laws R XT nu
  hNu.1 hNu.2 chi hChi.
have hOne x : K x -> 1 <= chi x.
  move=> hx.
  have hEq : chi x = 1 := compact_cutoff_on_set hCut hx.
  by rewrite hEq.
have hLower := @real_total_integral_level_lower_bound R XT nu hNu.1
  K chi (D chi)%:E 1 (radon_compact_measurable hNu.1 hNu.2 hK) ltr01
  hInt hPos hOne.
rewrite mul1e in hLower.
apply: (le_trans hLower).
have hGauge := @current_ambient_variation_original_gauge R h2 n m.+1
  (Dif e) hQ chi hChi.
refine (@distribution_variation_least_finite_bound R X A cm DT
  (smooth_test_values_hom hE) (cv (Dif e)) chi _ (e * c) hGauge _).
move=> omega hOmega.
have hOmegaOff x : ~ smooth_compact_carrier L x -> tv omega x = 0.
  move=> hx.
  have hZero : chi x = 0 := real_function_zero_off_support hx.
  have hNorm : cm (tv omega x) <= chi x := hOmega x.
  rewrite hZero in hNorm.
  apply: hCM.2.
  by apply/eqP; rewrite eq_le hNorm (real_seminorm_nonnegative hCM.1).
have hOmegaOne x : cm (tv omega x) <= 1.
  exact: le_trans (hOmega x) (andP (compact_cutoff_range hCut x)).2.
have hBound := @subgraph_smoothing_top_test_local_estimate R h2 n m
  phi family hPhi hFamily e he hTop T hB L omega hOmegaOff hOmegaOne.
have hSub : euclidean_closed_support_tube (smooth_compact_carrier L) e
    `<=` F.
  exact: (@euclidean_closed_support_tube_mono R n _ _ e 1
    (fun _ hx => hx) (ltW he1)).
have hMeasure := measure_mono hm hSub.
have hEpos : (0 <= e%:E)%E by rewrite lee_fin; exact: ltW he.
have hFinal : (`|cv (Smooth e) omega - cv T omega|%:E <= e%:E * mu F)%E :=
  le_trans hBound (lee_wpmul2l hEpos hMeasure).
rewrite hC -EFinM lee_fin in hFinal.
rewrite (Bilinear.linB (hom_linear cv)).
exact: le_trans (ler_norm _) hFinal.
Qed.

End SubgraphSmoothingMassLimit.
