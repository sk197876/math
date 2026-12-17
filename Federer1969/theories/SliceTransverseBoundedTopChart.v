(** Federer (1969), 4.3.11, p. 449: outside the boundary
    of the coordinate current the signed top coefficient
    has a bounded locally constant version. Use the
    compact top-degree description of 4.1.18, p. 376,
    and constancy from 4.1.31(2), pp. 389–390. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  FiniteCoordinates ExteriorGrading FiniteExteriorPowers EuclideanTopScalarCoordinate
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext EuclideanNormClosedBalls EuclideanLebesgueBoxes
  CurrentSpaces CurrentDomain CurrentDensityUP CurrentDensityAction CurrentSupportGeometry
  CurrentCoefficientNorms CurrentIntegrationCriterion CurrentSummableDensityLocal SmoothCompactSet
  CurrentTopFlatDensity CompactSummableMultivectors CompactSummableMultivectorAmbient
  CompactSummableMultivectorDensity CompactSummableMultivectorSupport CompactSummableFullCurrentAction
  CurrentOpenAmbientVariationSealed FlatCurrentsUP TopCurrentAllDegreeConstancy
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureDensity
  BorelFunctionUP RealMetricBackground SummableRealFunctionUP
  NuRepresentativeDensityBound SliceTransverseCompactDensityVariation SliceTransverseTopDensity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundedTopChart.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation U := (fun _ : X=>True).
Local Notation hU := (fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x).
Local Notation C := (@full_current_space R h2 m m).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (euclidean_lebesgue_is_measure R m).
Local Notation W := (@compact_summable_multivector_space R h2 m m U hU).
Local Notation current := (@compact_summable_multivector_current R h2 m m U hU).
Local Notation coord := (@euclidean_top_scalar_coordinate R h2 m).
Local Notation raw := (@compact_summable_multivector_ambient_value R h2 m m U hU).
Local Notation gamma T hT := (@CurrentOpenAmbientVariation.value R h2 m m U hU T hT).
Variable (T : C) (hT : @is_integration_representable_current R h2 m m U hU T).
Variable (B : set X) (c : R).
Hypotheses (hTF : @is_flat_current R h2 m m U hU T)
  (hB : @closed XT B) (hBoundary : @top_current_boundary_carried R h2 m T B)
  (hc : 0<=c) (hCap : forall A, (gamma T hT A<=c%:E*Leb A)%E).

(** Source for [slice_transverse_bounded_top_chart]: the point
    values of the original signed coefficient away from the
    boundary sheets used at each level in Federer 4.3.11,
    p. 449. *)
Theorem slice_transverse_bounded_top_chart :
  exists (xi : W) (theta : X->R),
    T=current xi /\
    is_borel_function (fun x : XT=>(theta x:real_line_metric R)) /\
    measure_almost_everywhere_on Leb (~` B)
      [set x | coord (raw xi x)=theta x] /\
    (forall x,B x -> theta x=0) /\
    (forall x,`|theta x|<=c) /\
    forall x, ~B x -> exists O : set XT, open O /\ O x /\ O `<=` (~` B) /\
      forall y,O y -> theta y=theta x.
Proof.
have [xi eT] := (@current_top_flat_density R h2 m U hU T).1 hTF.
pose hXi := @compact_summable_multivector_current_representable R h2 m m U hU xi.
have eCap : forall A,(gamma (current xi) hXi A<=c%:E*Leb A)%E.
  pose hP (S : C) := forall (hS : @is_integration_representable_current R h2 m m U hU S) A,
    (gamma S hS A<=c%:E*Leb A)%E.
  have hPT : hP T.
    move=> hS A; rewrite (Prop_irrelevance hS hT); exact: hCap.
  exact: (eq_ind T hP hPT (current xi) eT hXi).
pose r x := coord (raw xi x).
pose top := e_lambda (@coordinate_basis R m) (ord_tuple m).
have eRaw : raw xi=(fun x=>r x*:top).
  exact: (funext (fun x=>@euclidean_top_scalar_reconstruction R h2 m (raw xi x))).
have hMeas := @compact_summable_multivector_ambient_measurable R h2 m m U hU xi.
have hI := @compact_summable_multivector_ambient_integral R h2 m m U hU xi.
have hF := @current_summable_density_locally_integrable R h2 m m Leb hLeb
  (@euclidean_distribution_measure_open R m) (raw xi) _ hMeas hI.
have hAction := @compact_summable_full_current_action R h2 m m xi.
have [K [hOff0 hSpt]] := @compact_summable_multivector_compact_index R h2 m m U hU xi.
have hCompact := @current_support_compact_bound R h2 m m U hU K (current xi) hSpt.
have hV := @slice_transverse_compact_density_variation R h2 m m (raw xi) (current xi) hXi hF hAction hCompact
  (ex_intro _ (@compact_summable_multivector_size R h2 m m U hU xi) hI).
have eNorm : (fun x=>@current_vector_mass R h2 m m (raw xi x))=(fun x=>`|r x|).
  exact: (funext (fun x=>@euclidean_top_scalar_mass R h2 m (raw xi x))).
rewrite eNorm in hV.
have hKI : @compact IT (smooth_compact_carrier K).
  have h := continuous_compact (continuous_subspaceT (@euclidean_distribution_norm_to_inner R m))
    (smooth_compact_is_compact K).
  have e : ((fun x : XT=>(x:IT)) @` smooth_compact_carrier K)=smooth_compact_carrier K.
    by apply/seteqP; split=> x; [move=> [u hu <-]|move=> hx; exists x].
  by rewrite e in h.
have hOff x : ~smooth_compact_carrier K x -> `|r x|=0.
  move=> hx; pose p : current_domain R m U := exist _ x (mem_set Logic.I).
  have e := eq_trans (@compact_summable_multivector_ambient_inside R h2 m m U hU xi p)
    (@hOff0 p hx).
  by rewrite /r e (lin0 (hom_linear coord)) normr0.
have hBound := @nu_density_bound_from_measure R X Leb hLeb (fun x=>`|r x|) c (smooth_compact_carrier K)
  (@euclidean_compact_finite R m _ hKI) hOff hc (fun x=>normr_ge0 _) (fun A=>ltac:(by rewrite -hV; exact: eCap A)).
have hBound0 : measure_almost_everywhere_on Leb (~` B) [set x | `|r x|<=c].
  apply: (@measure_null_subset R X Leb hLeb _ _ _ hBound).
  by move=> x [hx hn]; exact: hn.
have hBoundary0 : @top_current_boundary_carried R h2 m (current xi) B
  := eq_ind T (fun Q=>@top_current_boundary_carried R h2 m Q B) hBoundary (current xi) eT.
rewrite eRaw in hF hAction.
have [theta hTheta] := @slice_transverse_top_density R h2 m (current xi) r hF hAction B c hB hBoundary0 hc hBound0.
by exists xi,theta; split=> //.
Qed.
End BoundedTopChart.
