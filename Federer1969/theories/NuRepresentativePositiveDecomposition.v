(** Federer (1969), 4.2.26, p. 430. Existence of a representative
    modulo nu in positive current degree. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear
  GrassmannAbbreviations EuclideanInnerProduct RealNormUP NormMetric
  NormDifferentialUP InnerNorm InnerMetric SmoothCompactSet
  HilbertFormCompactness
  ExteriorGrading AlternatingPairing CurrentSupportGeometry
  CurrentSpaces CurrentCoefficientNorms CurrentSimpleVectorEuclideanNorm
  CurrentPointEvaluation CurrentRectifiableSourceUP
  RectifiableCurrentBasic RectifiableIntegerTangentEquivalence
  IntegerTangentDensityMassData AdmissibleDeformationRectifiableRestriction
  CurrentFiniteMassRepresentation IntegralCurrentClassesUP
  CurrentOpenAmbientVariationSealed
  HausdorffMeasure HausdorffClosedCoverAgreement BorelRegularMeasureUP
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralAlmostEquality
  MeasureIntegralUP MeasureDensity SummableRealFunctionUP SummableRealArithmetic
  NuRepresentativeDefinition NuRepresentativeDensityBound
  NuRepresentativeBalance NuRepresentativeMultiplicity
  NuRepresentativeReweightedCurrent NuRepresentativeCarrierVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [nu_representative_positive_decomposition]:
    the first paragraph of Federer 4.2.26, p. 430. Both the balanced
    representative and the current removed after division by nu
    are rectifiable on the original open U. *)
Theorem nu_representative_positive_decomposition (R : realType)
    (h2 : (1 + 1 : R) != 0) n d
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (nu : nat) (hnu : (0 < nu)%N)
    (T : @current_space R h2 n U hU d.+1) :
  @is_rectifiable_current R h2 n U hU d.+1 T ->
  exists S Q : @current_space R h2 n U hU d.+1,
    @nu_representative R h2 n U hU nu d.+1 S /\
    @is_rectifiable_current R h2 n U hU d.+1 Q /\
    T = S + (nu%:R : R) *: Q.
Proof.
move=> hTRect.
pose X := R_n R n.
pose IT := inner_metric_space (@euclidean_inner_productP R n).
pose H := @hausdorff_measure R IT d.+1.
pose V := exterior_power X d.+1.
pose VN := @current_vector_mass R h2 n d.+1.
pose hVN := @current_vector_mass_real_norm R h2 n d.+1.
pose c := (nu%:R : R).
have hH := @hausdorff_measure_is_measure R IT d.+1.
have hRegular := borel_regular_is_regular hH
  (@hausdorff_measure_borel_regular R IT d.+1).
have hTCompact := rectifiable_current_compact_support hTRect.
have hChar := (@rectifiable_integer_tangent_equivalence R h2 n d.+1 U hU
  T (ltn0Sn d) hTCompact).1 hTRect.
have [B [g [hB [hR [hSupport [hOff [hLp [_ [_ [hT hGeometry]]]]]]]]]] :=
  @integer_tangent_density_mass_data R h2 n d.+1 U hU T hChar.
have [K hK] := hTRect.
have hTK := rectifiable_current_support hK.
have hBK x (hx : B x) : smooth_compact_carrier K x := hTK x (hSupport x hx).
have hBU x (hx : B x) : U x := smooth_compact_in_domain K x (hBK x hx).
pose a := nu_balanced_residue nu.
pose b := fun k => Posz (nu_balanced_quotient nu k).
pose w := fun x => @nu_multiplicity_vector R a V VN (g x).
pose u := fun x => @nu_multiplicity_vector R b V VN (g x).
have hA j : `|((a j)%:~R : R)| <= 1 * j%:R by rewrite mul1r;
  exact: (@nu_balanced_nat_magnitude R nu hnu j).2.
have hBnd j : `|((b j)%:~R : R)| <= 2 * j%:R.
  change (`|((nu_balanced_quotient nu j)%:R : R)| <= 2 * j%:R).
  by rewrite normr_nat; exact: (@nu_balanced_nat_quotient_bound R nu hnu j).
have [S [hSRect [hS [hSLp hSOff]]]] :=
  @nu_reweighted_integer_tangent_source R h2 n d U hU K B g
    hB hR hBK hOff hLp hGeometry a 1 (ler01) hA.
have h2R : (0 : R) <= 2 by rewrite ler0n.
have [Q [hQRect [hQ [_ hQOff]]]] :=
  @nu_reweighted_integer_tangent_source R h2 n d U hU K B g
    hB hR hBK hOff hLp hGeometry b 2 h2R hBnd.
have hWBound x : VN (w x) <= c / 2.
  have [h|h] := pselect (exists j, (0 < j)%N /\ VN (g x) = j%:R).
  - have [j [hj hNorm]] := h.
    rewrite /w (@nu_multiplicity_vector_weight R a V VN hVN (g x) j hj hNorm).
    exact: (@nu_balanced_nat_magnitude R nu hnu j).1.
  have e : w x = 0.
    apply: (@nu_multiplicity_vector_zero R a V VN (g x)) => j hj hNorm.
    by apply: h; exists j.
  have e0 : VN (0%R : V) = 0 := real_seminorm_zero hVN.1.
  by rewrite e e0 divr_ge0 ?ler0n.
have hWAe : measure_almost_everywhere H [set x | VN (w x) <= c / 2].
  exact: (measure_almost_everywhere_mono hH
    (fun x _ => hWBound x) (measure_almost_everywhere_true hH)).
have hSCompact := rectifiable_current_compact_support hSRect.
have [L hL] := hSRect.
have hSRep :=
  current_finite_mass_representation (rectifiable_current_finite_mass hL).
have hVariation := @nu_representative_carrier_variation R h2 n d.+1 U hU B
  w S hSRep hB hR hBU hSOff hSCompact hSLp hS.
have hc : 0 < c / 2 by rewrite /c divr_gt0 ?ltr0n.
have hRep : @nu_representative R h2 n U hU nu d.+1 S.
  split; first exact hSRect.
  exists hSRep => A; rewrite hVariation.
  exact: (@nu_density_bound_from_ae R X H hH (fun x => VN (w x))
    (c / 2) hRegular hc hWAe A).
have hReconstruct : measure_almost_everywhere H [set x |
    w x + c *: u x = g x].
  apply: (measure_almost_everywhere_mono hH _
    ((measure_almost_everywhere_on_implication H B _).1 hGeometry))
    => x hAt.
  have [hx|hx] := pselect (B x).
  - have [j [hSimple [hj [hEN _]]]] := hAt hx.
    have hNorm : VN (g x) = j%:R.
      exact: eq_trans (@current_simple_vector_euclidean_norm R h2 n d.+1
        (g x) (fun _ => hSimple)) hEN.
    have hJ : (j%:R : R) != 0 by rewrite pnatr_eq0 -lt0n.
    change (w x + c *: u x = g x).
    rewrite /w /u /nu_multiplicity_vector hNorm !nu_multiplicity_factor_nat.
    rewrite scalerA -scalerDl.
    have hRj := @nu_balanced_nat_reconstruct R nu hnu j.
    have e : (a j)%:~R / j%:R + c * ((b j)%:~R / j%:R) = 1.
      change ((a j)%:~R / j%:R +
        c * ((nu_balanced_quotient nu j)%:R / j%:R) = 1).
      by rewrite mulrA -mulrDl hRj divff.
    by rewrite e scale1r.
  change (w x + c *: u x = g x).
  have eW : w x = 0 := @hSOff x hx.
  have eU : u x = 0 := @hQOff x hx.
  by rewrite eW eU (@hOff x hx) scaler0 addr0.
exists S,Q; split; first exact hRep.
split; first exact hQRect.
apply: (@current_rectifiable_source_unique R h2 n d.+1 U hU g T (S + c *: Q)).
- exact hT.
move=> phi.
pose phiX := @current_test_value R h2 n U hU d.+1 phi.
pose act := fun A => @current_value R h2 n U hU d.+1 A phi.
have hI := @real_total_integral_add R X H hH (fun x => pairing (w x) (phiX x))
  (fun x => c * pairing (u x) (phiX x)) (act S) (c * act Q)
  (hS phi) (real_total_integral_scale hH c (hQ phi)).
have hAction : act (S + c *: Q) = act S + c * act Q.
  pose l := @current_point_evaluation R h2 n d.+1 U hU phi.
  change (l (S + c *: Q) = l S + c * l Q).
  by rewrite (linD (hom_linear l)) (linZ (hom_linear l)).
change (is_measure_integral H
  (real_total_integrand (fun x => pairing (g x) (phiX x)))
  (act (S + c *: Q))%:E).
rewrite hAction.
apply: (measure_integral_almost_equal hH hI).
apply: (measure_almost_everywhere_mono hH _ hReconstruct) => x hx.
exists (pairing (g x) (phiX x))%:E; split.
- apply/real_total_integrand_graph.
  change (w x + c *: u x = g x) in hx.
  change ((pairing (w x) (phiX x) + c * pairing (u x) (phiX x))%:E =
    (pairing (g x) (phiX x))%:E).
  have hPair : pairing (w x + c *: u x) (phiX x) =
      pairing (w x) (phiX x) + c * pairing (u x) (phiX x).
    rewrite (bilDl (@pairing_bilinear R X R^o d.+1)).
    by rewrite [pairing (c *: u x) (phiX x)]
      (bilZl (@pairing_bilinear R X R^o d.+1)).
  have e := congr1 (fun v => pairing v (phiX x)) hx.
  exact (congr1 (fun t : R => t%:E) (eq_trans (esym hPair) e)).
exact/real_total_integrand_graph.
Qed.
