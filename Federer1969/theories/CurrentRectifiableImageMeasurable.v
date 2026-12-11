(** Federer (1969), 4.1.30, p. 388:
    the actual full-fibre image field is
    Hausdorff measurable. Its constant covector pairings
    are integrable by the preceding original
    scalar identity, and the old finite-coordinate
    theorem assembles measurability without defining a
    new field from coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import NormDifferentialUP
  Hom RealNormUP NormMetric NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading AlternatingForms AlternatingIsomorphism
  AlternatingPairing LinearBasis FiniteDualDimension FiniteCoordinateMeasurability
  CurrentCoefficientNorms CurrentVectorSpaces SmoothCompactSet LipschitzUP
  PartialFunctionUP PartialFunctionBasic PartialFunctionPostcomposition
  PartialFunctionExtensionUP PartialFunctionExtensionSealed
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  SummableRealFunctionUP MeasurableFunctionUP MeasurablePostcomposition
  MeasurableGraphEquivalence MeasurableAlmostModification
  ExtendedRealOrderTopology ExtendedFiniteProjectionBorel RealMetricBackground
  HausdorffMeasure CurrentRectifiableFieldUP CurrentRectifiableImageDensity
  CurrentRectifiableImageDensityDomain CurrentRectifiableFixedPairingIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section RectifiableImageMeasurable.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n nu m:nat.
Local Notation X:=(R_n R n).
Local Notation Y:=(inner_metric_space (@euclidean_inner_productP R nu)).
Local Notation V:=(exterior_power (R_n R nu) m).
Local Notation M:=(@current_vector_mass R h2 nu m).
Local Notation hM:=(@current_vector_mass_real_norm R h2 nu m).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Variable K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U.
Variable xi:X->exterior_power X m.
Variable G:X->R_n R nu.
Hypothesis hXi:@is_current_rectifiable_field R h2 n m U K xi.
Hypothesis hLocal:@is_locally_metric_lipschitz R
  (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)))
  (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R nu))) U G.
Local Notation eta:=(@current_rectifiable_image_density R h2 n nu m
  (current_rectifiable_field_locus xi) G xi).
Local Notation H:=(@hausdorff_measure R Y m).

(** Source for [current_rectifiable_image_representative_measurable]:
    the original measurability conclusion of
    4.1.30, p. 388, for every
    representative preserving the actual partial graph.
    No ambient Hausdorff Radon premise is used. *)
Theorem current_rectifiable_image_representative_measurable (w:Y->V):
  is_partial_function_total_extension eta w->
  is_measure_measurable_function H
    (partial_function_total (fun y=>(w y:real_norm_metric_space hM))).
Proof.
move=>hW.
pose hH:=@hausdorff_measure_is_measure R Y m.
have[d [b hB]]:=@current_vector_finite_basis R h2 nu m.
apply:(@finite_coordinate_field_measurable R Y V M hM d b hB H hH w)=>i.
pose a:=hom_to_form (dual_basis hB i).
have[c hIntegral]:=@current_rectifiable_fixed_pairing_integral
  R h2 n nu m U hU K xi G w a hXi hLocal hW.
have hScalar:=@measurable_function_borel_postcomposition R Y
  (extended_real_line R) [the topologicalType of real_line_metric R]
  H hH (real_total_integrand (fun y=>pairing (w y) a))
  (fun z=>(fine z:real_line_metric R)) hIntegral.1
  (@extended_finite_projection_borel R).
apply:(measurable_function_graph_equivalent _ hScalar)=>y z;split.
- move=>[v [hValue <-]].
  move/real_total_integrand_graph:hValue=> <-.
  change (dual_basis hB i (w y)=pairing (w y) a).
  by rewrite /a /pairing hom_to_formK.
- move=>hValue.
  exists (pairing (w y) a)%:E;split;first by apply/real_total_integrand_graph.
  change (pairing (w y) a=z).
  by rewrite /a /pairing hom_to_formK.
Qed.

(** Source for [current_rectifiable_image_density_measurable]:
    the literal original partial eta is
    measurable in 4.1.30, p. 388.
    Its conull domain stays unchanged; a
    total auxiliary is used only inside
    the proof of this public partial-field law. *)
Theorem current_rectifiable_image_density_measurable:
  is_measure_measurable_function H (eta:partial_function Y (real_norm_metric_space hM)).
Proof.
pose w:=@PartialFunctionExtension.value Y V eta 0%R.
have hW:=@PartialFunctionExtension.laws Y V eta 0%R.
have hTotal:=current_rectifiable_image_representative_measurable hW.
have hDomain:=@current_rectifiable_image_density_conull_domain
  R h2 n nu m U hU K xi G hXi hLocal.
apply:(measurable_function_almost_equal (@hausdorff_measure_is_measure R Y m) hTotal).
apply:(measure_almost_everywhere_mono (@hausdorff_measure_is_measure R Y m) _ hDomain)
  =>y [v hValue].
exists v;split;first exact:hW y v hValue.
exact:hValue.
Qed.
End RectifiableImageMeasurable.
