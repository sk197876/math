(** Federer (1969), 4.3.18, p. 459. The coefficient from 4.3.8
    equals the lifted unit spatial orientation on a good time
    fibre. The Jacobian is recovered from the norm of the
    contraction, so its value need not be chosen separately. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom ModuleQuotient RealNormUP NormMetric NormDifferentialUP InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  NormOpenDomainLaws EuclideanLinearMaps EuclideanBlockLinearMaps EuclideanOneCoordinate EuclideanScalarCoordinateMaps
  EuclideanCoordinateForms EuclideanSeparatedExteriorNorm CurrentEuclideanLinearSmooth
  RealMetricBackground LipschitzUP SmoothCompactSet GradedComponents
  ExteriorGrading ExteriorMaps FiniteExteriorPowers ExteriorHomogeneousProducts
  ExteriorNorm ExteriorNormNaturality AlternatingForms AlternatingDual
  AlternatingPairing CovectorProducts OneFormIdentification OneFormLinear
  LeftInterior InteriorNaturality SimpleElementary AssociatedSubspace
  SimpleUnitPartialExteriorNorm PartialFunctionUP PartialFunctionBasic
  PartialFunctionSourceRestriction HausdorffMeasure MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureApproximateTangentUP MeasureApproximateDifferentialUP MeasureApproximateDifferentialUniqueness
  AmbientApproximateDifferentialRestriction CurrentRectifiableFieldUP MapSliceBallForm
  SliceIteratedTopTests SliceRectifiableDifferential SliceRectifiableZeta
  SliceRectifiableContractionTest SliceRectifiableTwoAlmost SliceRectifiableZetaNorm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticBlowupTimeSliceDensity.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation d := (1+n)%N.
Local Notation j := (m+1)%N.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation T i := (real_norm_metric_space (hN i)).
Local Notation EN i := (exterior_norm (euclidean_two_nonzero R) (@euclidean_inner_productP R i)).
Local Notation Full := (@setT (X d)).
Local Notation hFull := (fun x : X d => fun _ : True => @norm_full_domain_interior R (X d) (N d) x).
Local Notation H := (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R d)) j).
Local Notation I := (hom_as_linear (@euclidean_last_injection_map R 1 n)).
Local Notation P := (@euclidean_first_block_map R 1 n).
Local Notation a := (@euclidean_scalar_coordinate_map R d (lshift n (@ord0 0))).
Local Notation Ω := (@map_slice_volume_form R h2 1).

(** Source for [analytic_blowup_time_volume_pullback]: the
    target volume of 4.3.1, p. 435, pulls back by the
    first block to Dp in Federer 4.3.18, p. 459. *)
Lemma analytic_blowup_time_volume_pullback : A_m_dual (hom_as_linear P) Ω = one_form a.
Proof.
have eO : Ω = @euclidean_coordinate_form R 1 ord0.
  have hT : ord_tuple 1 = [tuple (ord0 : 'I_1)].
    by apply: eq_from_tnth => i; rewrite (ord1 i) tnth_ord_tuple.
  have hCoeff : @slice_iterated_top_form_coefficient R 1 (@euclidean_coordinate_form R 1 ord0) = 1.
    rewrite /slice_iterated_top_form_coefficient hT pairing_e_lambda.
    change ((@euclidean_coordinate_form R 1 ord0) [tuple @coordinate_basis R 1 ord0] = 1).
    by rewrite euclidean_coordinate_form_dual eqxx.
  have h := @slice_iterated_top_form_expansion R h2 1 (@euclidean_coordinate_form R 1 ord0).
  by rewrite hCoeff scale1r in h.
rewrite eO.
apply: one_hom_injective; apply: hom_ext=> y.
rewrite !one_homE A_m_dualE.
have -> : map_tuple (hom_as_linear P) [tuple y] = [tuple P y] by apply: val_inj.
by rewrite /euclidean_coordinate_form !one_formE /euclidean_first_block /= ffunE.
Qed.

Variable K : smooth_compact_set (hN d) Full.
Variable ξ : X d -> exterior_power (X d) j.
Hypothesis hξ : @is_current_rectifiable_field R h2 d j Full K ξ.
Hypothesis hP : @is_locally_metric_lipschitz R (T d) (T 1) Full P.
Local Notation W := (current_rectifiable_field_locus ξ).
Local Notation μ := (measure_restrict H W).
Local Notation fW := (partial_function_source_restrict W (partial_function_total P)).
Local Notation D x := (slice_rectifiable_differential ξ P x).
Local Notation J x := (slice_rectifiable_jacobian ξ P x).
Local Notation Z x := (slice_rectifiable_zeta h2 ξ P x).
Local Notation η x := (@slice_rectifiable_contraction_field R h2 d 1 m ξ P (fun _ => Ω) x).
Local Notation E v := (exterior_reindex (addnK 1 m) (left_interior h2 (leq_addl m 1) v (one_form a))).

Local Lemma blowup_time_exact_contraction x : simple (ξ x) -> EN d (ξ x) = 1 ->
  measure_approximate_tangent_cone (hN d) μ j x = [set v | FedererSimple.T (ξ x) v] ->
  η x = E (ξ x).
Proof.
move=> hs hn hTan.
have hH := @hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R d)) j.
have hPD := @current_euclidean_linear_differential R d 1 P Full hFull x Logic.I.
have hA := @ambient_differential_restricted_approximate_witness R (X d) (X 1)
  (N d) (N 1) (hN d) H j W P x P hH hPD.
have hAD := @slice_rectifiable_differential_spec R d 1 j ξ P x (ex_intro _ P hA).
have hSame := @measure_approximate_linear_maps_agree_on_cone R (X d) (X 1) (N d) (N 1)
  (hN d) (hN 1) μ j fW x (D x) P (measure_restrict_is_measure hH W) hAD hA.
have [L [v [_ [hRange [hMap _]]]]] := @simple_unit_orthogonal_frame_lift R j d (ξ x) hs hn.
have eCov : A_m_dual L (A_m_dual (hom_as_linear (D x)) Ω) = A_m_dual L (one_form a).
  rewrite -analytic_blowup_time_volume_pullback.
  apply: form_ext=> z.
  rewrite !A_m_dualE; congr (Ω _).
  apply: eq_from_tnth=> i; rewrite !tnth_map.
  apply: hSame; rewrite hTan.
  exact: (hRange _).1 (ex_intro _ _ erefl).
rewrite /slice_rectifiable_contraction_field -hMap -!left_interior_natural.
by rewrite eCov.
Qed.

Variable ψ : X d -> exterior_power (X n) m.
Hypothesis hψ : forall x, W x -> EN d (ξ x) = 1 /\ EN n (ψ x) = 1 /\
  exists c : R, 0 < c /\ E (ξ x) = c *: exterior_power_map I m (ψ x).
Hypothesis hψ0 : forall x, ~ W x -> ψ x = 0.

(** Source for [analytic_blowup_time_slice_density]: the lifted
    spatial coefficient of the fibre in Federer 4.3.18, p. 459,
    obtained from the contraction and 4.3.8(3), pp. 444–445. *)
Theorem analytic_blowup_time_slice_density :
  measure_almost_everywhere H [set x | Z x = exterior_power_map I m (ψ x)].
Proof.
have hH := @hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R d)) j.
have hJ := @slice_rectifiable_two_jacobian_almost R h2 d 1 m Full hFull K ξ hξ P hP.
have hT := (measure_almost_everywhere_on_implication _ _ _).1 (current_rectifiable_field_tangent hξ).
apply: (measure_almost_everywhere_mono hH _ (measure_almost_everywhere_and hH hJ hT))=> x [hJx hTx].
change (Z x = exterior_power_map I m (ψ x)).
case: (pselect (W x))=> hx; last first.
  have hZ0 : Z x = 0.
    apply: slice_rectifiable_zeta_other.
    exact: (fun h => hx h.1).
  by rewrite hZ0 (@hψ0 x hx) linear0.
have [hSimple hTan] := hTx hx.
have [hUnit [hUnit' [c [hc hE]]]] := @hψ x hx.
pose Y := exterior_power_map I m (ψ x).
have hY : EN d Y = 1.
  by rewrite /Y (@exterior_norm_orthogonal_natural R (euclidean_two_nonzero R) (X n) (X d)
    _ _ (@euclidean_inner_productP R n) (@euclidean_inner_productP R d) I
    (@euclidean_last_injection_orthogonal R 1 n)) hUnit'.
have hY0 : Y != 0.
  apply/eqP=> h0; by move: hY; rewrite h0 exterior_norm_zero=> /eqP; rewrite eq_sym oner_eq0.
have eJ : c *: Y = J x *: Z x.
  rewrite -hE -(blowup_time_exact_contraction hSimple hUnit hTan).
  exact hJx.
have hZ0 : Z x != 0.
  apply/eqP=> h0; move: eJ; rewrite h0 scaler0 => /eqP.
  by rewrite scaler_eq0 (gt_eqF hc) (negbTE hY0).
have hPos : 0 < J x := (slice_rectifiable_zeta_nonzero_locus hZ0).2.2.2.
have hN0 : EN d (Z x) = 1 := eq_trans (federer_4_3_8_3_norm hZ0) hUnit.
have eqC := congr1 (fun v : exterior_power (X d) m => EN d v) eJ.
rewrite !exterior_norm_scale hN0 hY !mulr1 !ger0_norm ?ltW // in eqC.
have eC : c = J x := eqC.
have eQ : c *: Y = c *: Z x by rewrite {2}eC; exact eJ.
have hc0 : c != 0 by rewrite (gt_eqF hc).
have eYZ : Y = Z x := scalerI hc0 eQ.
exact: (esym eYZ).
Qed.
End AnalyticBlowupTimeSliceDensity.
