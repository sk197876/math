(** Federer (1969), 4.3.11, p. 449, with m=n=0.
    The boundary support is empty. The projection slice is
    the original weighted zero-current, and the Hausdorff
    action is the finite sum over its atoms by 2.10.2(1),
    p. 171. The variation and orientation are those of
    4.1.7, pp. 355–358. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions cardinality reals constructive_ereal topology.
From Federer Require Import Hom ModuleQuotient Bilinear RealNormUP NormMetric NormDifferentialUP NormClassOneUP NormOpenDomainLaws
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  EuclideanDistributionMeasureContext EuclideanSubmanifoldUP CompactSubmanifoldRectifiable RectifiableSetUP
  ExteriorAlgebra ExteriorGrading ExteriorPowers FiniteExteriorPowers GradedComponents
  ExteriorQuotient FiniteCoordinates ExteriorNorm EuclideanLinearMaps
  EuclideanCoordinateForms ExteriorDeterminant CovectorProducts SimpleZeroDegree
  AlternatingForms AlternatingZero AlternatingDual AlternatingPairing ZeroFormScalarProduct
  ZeroDegreeCovectorNorm CurrentVectorContraction CurrentZeroDegreeExteriorLaws
  CurrentDiracDensity CurrentSpaces CurrentDomain CurrentPointEvaluation CurrentSupportGeometry
  CurrentIntegrationCriterion CurrentMassSealed NormalCurrentsUP IntegralCurrentClassesUP
  IntegralCurrentUnionInclusions CurrentOrientationSealed CurrentOrientationAlmost CurrentCoefficientNorms
  CurrentMultivectorDual MultivectorDualSealed NormalisedCurrentSealed NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP CurrentRadonSupport CurrentMassRepresentation
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws CurrentCompactOpenAmbientVariation
  FlatCurrentsUP FlatCurrentFinite SmoothCompactSet
  HausdorffMeasure HausdorffClosedCoverAgreement HausdorffCountingMeasure CountingMeasure
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralUniqueness SummableRealFunctionUP PointMassMeasure MeasurePushforward
  BorelRegularMeasureUP RadonBorelRegularity TopologicalBorel IsotropyGroupTopology
  MetricDensities NuRepresentativeZeroMetricDensity PartialFunctionUP
  MapSliceDefinition MapSliceBallForm SliceEmptyTarget LipschitzUP
  IntegralClosureZeroAtoms CurrentRectifiableSourceUP SliceTransverseFiniteAtoms SliceTransverseWeight
  SliceTransverseTopBoundary
  SliceTransverseWeightAlgebra SliceTransverseInclusion SliceTransverseOpenCoefficient.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ZeroDegree.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable N : nat.
Local Notation X := (R_n R N).
Local Notation Z := (R_n R 0).
Local Notation NX a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation hNX a := (inner_norm_real_norm (@euclidean_inner_productP R a)).
Local Notation XT a := (real_norm_metric_space (hNX a)).
Local Notation IT a := (inner_metric_space (@euclidean_inner_productP R a)).
Variable U : set (XT N).
Hypothesis hU : forall x,U x -> norm_domain_interior (NX N) U x.
Local Notation UT := (current_domain R N U).
Local Notation C := (@current_space R h2 N U hU 0%N).
Local Notation Dt := (@current_test_space R h2 N U hU 0%N).
Local Notation ev := (@current_value R h2 N U hU 0%N).
Local Notation tv := (@current_test_value R h2 N U hU 0%N).
Local Notation spt := (@current_support R h2 N U hU 0%N).
Local Notation Flat := (@is_flat_current R h2 N 0%N U hU).
Local Notation Vec := (exterior_power X 0%N).
Local Notation VN := (@exterior_norm R (euclidean_two_nonzero R) X
  (@euclidean_inner_product R N) (@euclidean_inner_productP R N) 0%N).
Local Notation H := (@hausdorff_measure R (IT N) 0%N).
Local Notation hH := (@hausdorff_measure_is_measure R (IT N) 0%N).
Variables (T:C) (hTI : @is_integral_current R h2 N U hU 0%N T).
Let hTN := @integral_current_is_normal R h2 N 0%N U hU T hTI.
Local Notation hT := hTN.1.1.
Local Notation mu := (@NormalisedCurrent.measure R h2 N 0%N U hU T hT).
Local Notation eta := (@NormalisedCurrent.auxiliary_density R h2 N 0%N U hU T hT).
Local Notation Gamma := (@CurrentOpenAmbientVariation.value R h2 N 0%N U hU T hT).
Local Notation Ori := (@CurrentOrientation.value R h2 N 0%N U hU T hT).
Variables (alpha : X->R) (f : X->Z) (D : X->Hom X Z) (z : Z).
Hypotheses (hAlpha : norm_class_zero (NX N) (fun u:R^o=>`|u|) U alpha)
  (hf : @is_locally_metric_lipschitz R (XT N) (XT 0) U f).
Variable A : set (XT N).
Hypotheses (hA : @is_euclidean_submanifold R N 0%N 1 A) (hS : spt T `<=` A).
Local Notation W0 := (@slice_transverse_weight R h2 N 0%N U hU T hT alpha hAlpha).
Local Notation rho := (@slice_transverse_open_multiplicity R h2 N 0%N 0%N U hU T hT).
Local Notation xi := (@slice_transverse_open_orientation R h2 N 0%N 0%N U hU T hT).
Local Notation Field := (@slice_transverse_open_fibre_field R h2 N 0%N 0%N U hU T hT f D z alpha).

(** Source for [zero_contracted_unit]: the empty target volume
    form in Federer 4.3.1, p. 437, acts by the scalar unit of
    1.4.3, p. 19. This gives the normalization in 4.3.11, p. 449. *)
Local Lemma zero_contracted_unit x (w:Vec) :
  @current_vector_contraction R h2 X 0%N 0%N w
    (A_m_dual (hom_as_linear (D x)) (@map_slice_volume_form R h2 0%N))=w.
Proof.
have hDual := @euclidean_coordinate_products_dual R h2 0 0 (Lambda_top 0) (Lambda_top 0).
rewrite eqxx in hDual.
have hUnit : e_lambda (@coordinate_basis R 0) (ord_tuple 0)=@current_scalar_multivector_unit R 0.
  apply: val_inj.
  change (component_val (e_lambda (@coordinate_basis R 0) (ord_tuple 0)) =
    component_val (@current_scalar_multivector_unit R 0)).
  by rewrite (tuple0 (ord_tuple 0)) e_lambdaE /current_scalar_multivector_unit
    zeroth_inclusion_val /exterior_scalar scale1r /= ?exterior_word_nil.
change (pairing (e_lambda (@coordinate_basis R 0) (ord_tuple 0)) (map_slice_volume_form h2 0)= 1) in hDual.
rewrite hUnit current_scalar_multivector_unit_pairing in hDual.
have eO : @map_slice_volume_form R h2 0%N=@zero_form R Z R^o 1.
  by rewrite -{1}(zero_form_valueK (map_slice_volume_form h2 0)) hDual.
have ePull : A_m_dual (hom_as_linear (D x)) (map_slice_volume_form h2 0)=@zero_form R X R^o 1.
  rewrite eO; apply: form_ext=> t; by rewrite A_m_dualE !zero_formE.
apply: (can_inj (@exterior_zeroth_inverseK R X)).
rewrite -!(@integral_closure_unit_pairing R N) !MultivectorDual.laws.
by rewrite ePull current_vector_contraction_pairing original_zero_form_wedge_scalar scale1r.
Qed.

(** Source for [federer_4_3_11_transverse_zero_degree]:
    the literal zero-degree weighted formula, Federer
    4.3.11, p. 449, with an empty boundary. *)
Theorem federer_4_3_11_transverse_zero_degree :
  H (@slice_transverse_open_boundary_support R h2 N U hU 0%N T)=0%E /\
  exists hW:Flat W0,
    @is_map_slice_at R h2 N 0%N 0%N U hU f hf W0 hW z W0 /\
    @is_current_rectifiable_source R h2 N 0%N U hU Field W0.
Proof.
split; first exact: (measure_empty hH).
have hSub : spt T `<=` U by move=> x hx; exact: hx.1.
pose K := @Build_smooth_compact_set R X (NX N) (hNX N) U (spt T) hSub hTN.2.
have hTK : @is_flat_current_supported_in R h2 N 0%N U hU K T.
  apply: (@supported_normal_current_is_flat R h2 N 0%N U hU K T).
  split; first exact: hTN.
  exact: subset_refl.
pose hW := (ex_intro _ K (@slice_transverse_weight_flat R h2 N 0%N U hU T hT alpha hAlpha K hTK) : Flat W0).
exists hW; split.
- have h := @slice_empty_target_at R h2 N 0%N U hU f hf W0 hW z.
  by rewrite (Prop_irrelevance (addn0 0) (erefl 0%N)) in h.
have hComp : @compact (IT N) (spt T).
  have h := continuous_compact (continuous_subspaceT (@euclidean_distribution_norm_to_inner R N)) hTN.2.
  by rewrite image_id in h.
have hRect := @compact_submanifold_measure_rectifiable R N 0%N 1 A (spt T)
  (leqnn 1%N) hA hS hComp.
have hFin : finite_set (spt T).
  apply: contrapT=> hNot.
  have h := hRect.2.
  by rewrite (@hausdorff_zero_counting_measure R (IT N)) counting_measure_infinite // ltxx in h.
pose S := fset_set (spt T).
pose I := [the finType of (S : Type)].
pose x (i:I) := (val i : X).
have hx i : spt T (x i).
  have h := valP i; by rewrite /S in_fset_set // in h; exact: (set_mem h).
have hxInj : injective x by move=> i j e; exact: val_inj e.
pose p (i:I) : UT := exist _ (x i) (mem_set (@hSub _ (hx i))).
have hVal : injective (@set_val (XT N) U) by move=> a b; exact: val_inj.
have hpInj : injective p.
  move=> i j e; exact: hxInj (congr1 set_val e).
have hCarrier y : spt T y -> (x @` setT) y.
  move=> hy; have hp0 : y \in S by rewrite /S in_fset_set //; exact: mem_set hy.
  by exists (Sub y hp0 : I).
have hCarrierU y : spt T (set_val y) -> (p @` setT) y.
  move=> hy; have [i _ hi] := @hCarrier _ hy.
  exists i; first exact: Logic.I.
  exact: (@hVal (p i) y hi).
have hRep := @NormalisedCurrent.laws R h2 N 0%N U hU T hT.
have hBase := normalised_distribution_representation_laws hRep.
have hm := distribution_representation_measure hBase.
have hr := distribution_representation_radon hBase.
pose gm i := fine (mu [set p i]).
have eMass i : mu [set p i]=(gm i)%:E.
  rewrite /gm fineK // (ge0_fin_numE (measure_nonnegative hm _)).
  apply: le_lt_trans (measure_mono hm (subsetT _)) _.
  rewrite -current_represented_mass_total.
  exact: (@normal_current_is_flat_finite_mass R h2 N 0%N U hU T hTN).2.
have hMeasureU i : measure_measurable mu [set p i].
  apply: (borel_regular_borel_measurable hm (radon_borel_regular hm hr)).
  apply: closed_borel_set.
  have eS : [set p i] = ((@set_val (XT N) U) @^-1` [set x i]).
    apply/seteqP; split=> b; first by move=> ->.
    move=> hb; exact: (@hVal b (p i) hb).
  rewrite eS.
  apply: ((@continuous_closedP UT (XT N) (@set_val (XT N) U)).1
    (@set_type_val_continuous (XT N) U)).
  apply: accessible_closed_set1; apply: hausdorff_accessible.
  exact: (@metric_hausdorff R (XT N)).
have hGam := @current_open_ambient_variation_measure R h2 N 0%N U hU T hT.
have hGamB := radon_borel_regular hGam
  (@current_compact_open_ambient_variation_radon R h2 N 0%N U hU T hT hTN.2).
have hGamF : (Gamma setT< +oo)%E.
  rewrite current_open_ambient_variation_total.
  exact: (@normal_current_is_flat_finite_mass R h2 N 0%N U hU T hTN).2.
have hTheta i : rho (x i)=gm i.
  have h := @nu_zero_metric_density_atom R (XT N) Gamma hGam hGamB hGamF (x i).
  have e : Gamma [set x i]=mu [set p i].
    rewrite current_open_ambient_variation_actual /measure_pushforward.
    congr mu; apply/seteqP; split=> b; [move=> hb; exact: (@hVal b (p i) hb)|by move=> ->].
  rewrite e eMass in h.
  pose P a := partial_function_graph (@metric_density R (XT N) 0%N Gamma) (x i) a%:E.
  have hR := @xgetPex R 0 P (ex_intro P (gm i) h).
  exact: (EFin_inj (@partial_function_single_valued _ _ _ (x i) _ _ hR h)).
have hAt i (P:set UT) : gm i!=0 -> measure_almost_everywhere mu P -> P (p i).
  move=> h0 hP; apply: contrapT=> hn.
  have hS0 : [set p i] `<=` (~` P) by move=> b ->.
  have h := @measure_null_subset R UT mu hm _ _ hS0 hP.
  rewrite eMass in h.
  by move: h0; rewrite (EFin_inj h) eqxx.
have hVec i : gm i!=0 -> xi (x i)=eta (p i) /\ VN (eta (p i))= 1.
  move=> h0.
  have hG := @hAt i _ h0 (@current_orientation_normalised_agreement R h2 N 0%N U hU T hT).
  have hNorm := @hAt i _ h0 (normalised_distribution_density_unit_norm hRep).
  split.
  - have hX := @xgetPex _ 0 [set w | exists b:UT,set_val b=x i /\ partial_function_graph Ori b w]
      (ex_intro _ _ (ex_intro _ (p i) (conj (erefl _) hG))).
    have [b [hb hO]] := hX.
    have eb : b=p i := @hVal b (p i) hb.
    rewrite eb in hO.
    exact: (@partial_function_single_valued _ _ Ori (p i) _ _ hO hG).
  rewrite -{1}(exterior_zeroth_inverseK (eta (p i))) zeroth_exterior_scalar_norm.
  by rewrite -current_vector_mass_zeroth_value.
move=> psi.
pose g b := alpha (set_val b)*pairing (eta b) (tv psi (set_val b)).
have hOff : measure_almost_everywhere_on mu (~` (p @` setT)) [set y | g y=0].
  apply: (measure_almost_everywhere_on_implication mu _ _).2.
  apply: (@measure_almost_everywhere_mono R UT mu hm _ _ _
    (@current_radon_outside_support_null R h2 N 0%N U hU T hT))=> b hb hn.
  exact: False_rect _ (hn (@hCarrierU b hb)).
have hGI := @slice_transverse_finite_atom_integral R UT mu hm I p gm g hpInj hMeasureU eMass hOff.
have hAction := @slice_transverse_weight_integral R h2 N 0%N U hU T hT alpha hAlpha psi.
have eValue := measure_integral_unique hGI hAction.
pose w y := pairing (Field y) (tv psi y).
have hHMeasure i : measure_measurable H [set x i].
  apply: (borel_regular_borel_measurable hH (@hausdorff_measure_borel_regular R (IT N) 0%N)).
  apply: closed_borel_set; apply: accessible_closed_set1.
  apply: hausdorff_accessible; exact: (@metric_hausdorff R (IT N)).
have eH i : H [set x i]=(1:R)%:E := @hausdorff_zero_singleton R (IT N) (x i).
have hHOff : measure_almost_everywhere_on H (~` (x @` setT)) [set y | w y=0].
  apply: (measure_almost_everywhere_on_implication H _ _).2.
  apply: (@measure_almost_everywhere_mono R (IT N) H hH _ _ _ (measure_almost_everywhere_true hH))=> y _ hy.
  have hN : ~spt T y by move=> h; exact: hy (@hCarrier y h).
  have eW : Field y=0.
    rewrite /slice_transverse_open_fibre_field; case: pselect=> h //.
    exact: False_rect _ (hN h.2).
  change (pairing (Field y) (tv psi y)=0).
  by rewrite eW (bil0l (@pairing_bilinear R X R^o 0%N)).
have hHI := @slice_transverse_finite_atom_integral R (IT N) H hH I x (fun _=>1) w hxInj hHMeasure eH hHOff.
have e : \sum_i (1:R)*w (x i)=\sum_i gm i*g (p i).
  apply: eq_bigr=> i _; rewrite mul1r /w /slice_transverse_open_fibre_field.
  case: (pselect (f (x i)=z /\ spt T (x i)))=> hi; last first.
  - exact: False_rect _ (hi (conj (etrans (coordinate_zero (f (x i))) (esym (coordinate_zero z))) (hx i))).
  rewrite (@hTheta i).
  case: (eqP : reflect (gm i=0) (gm i==0))=> h0.
  - by rewrite h0 scale0r scaler0 mul0r (bil0l (@pairing_bilinear R X R^o 0%N)).
  have hh : gm i!=0 by apply/eqP.
  have [he hn] := @hVec i hh.
  rewrite he zero_contracted_unit hn invr1 scale1r !(bilZl (@pairing_bilinear R X R^o 0%N)) /g.
  by rewrite mulrCA.
rewrite e eValue in hHI.
exact: hHI.
Qed.
End ZeroDegree.
