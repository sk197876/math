(** Federer (1969), 4.1.30, p. 388:
    the actual image field eta is
    Hausdorff summable. All constant covector pairings
    have genuine finite integrals; the existing
    finite coefficient basis and scalar L1
    arithmetic give the actual mass-norm integral.
    Undefined exceptional points retain their original domain. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import NormDifferentialUP
  Hom RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingForms AlternatingIsomorphism AlternatingPairing
  LinearBasis FiniteDualDimension CurrentCoefficientNorms CurrentVectorSpaces
  SmoothCompactSet LipschitzUP PartialFunctionUP PartialFunctionBasic
  PartialFunctionExtensionUP PartialFunctionExtensionSealed MeasureUP
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureLpMembershipUP
  MeasureLpAlmostEquality SummableRealFunctionUP HausdorffMeasure
  FiniteCoordinateFieldSummable CurrentRectifiableFieldUP
  CurrentRectifiableImageDensity CurrentRectifiableImageDensityDomain
  CurrentRectifiableFixedPairingIntegral CurrentRectifiableImageMeasurable.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section RectifiableImageSummable.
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

(** Source for [current_rectifiable_image_representative_lone]: the
    full finite-dimensional L1 assertion for eta
    in 4.1.30, p. 388. Every
    representative preserving its original partial graph
    is included; no integrable target field
    or representation is an extra hypothesis. *)
Theorem current_rectifiable_image_representative_lone (w:Y->V):
  is_partial_function_total_extension eta w->
  exists a:R,
    is_measure_integral H (real_total_integrand (fun y=>M (w y))) a%:E /\
    is_measure_lp_function H 1
      (partial_function_total (fun y=>(w y:real_norm_metric_space hM))).
Proof.
move=>hW.
pose hH:=@hausdorff_measure_is_measure R Y m.
have[d [b hB]]:=@current_vector_finite_basis R h2 nu m.
have hCoordinates i:summable_real_functions H (fun y=>dual_basis hB i (w y)).
  pose a:=hom_to_form (dual_basis hB i).
  have[c hC]:=@current_rectifiable_fixed_pairing_integral
    R h2 n nu m U hU K xi G w a hXi hLocal hW.
  have hValues:(fun y=>dual_basis hB i (w y))=(fun y=>pairing (w y) a).
    apply:funext=>y;by rewrite /a /pairing hom_to_formK.
  rewrite hValues;by exists c.
exact:(@finite_coordinate_field_lone R Y V M hM d b hB H hH w hCoordinates).2.
Qed.

(** Source for [current_rectifiable_image_density_lone]: the
    original partial eta is H^m summable
    as stated in 4.1.30, p. 388.
    The conull-domain and null-modification laws of
    the original L1 space retain its
    actual partial field rather than replace it. *)
Theorem current_rectifiable_image_density_lone:
  is_measure_lp_function H 1 (eta:partial_function Y (real_norm_metric_space hM)).
Proof.
pose w:=@PartialFunctionExtension.value Y V eta 0%R.
have hW:=@PartialFunctionExtension.laws Y V eta 0%R.
have[a [_ hLone]]:=current_rectifiable_image_representative_lone hW.
have hDomain:=@current_rectifiable_image_density_conull_domain
  R h2 n nu m U hU K xi G hXi hLocal.
apply:(measure_lp_function_almost_equal (@hausdorff_measure_is_measure R Y m) hLone).
apply:(measure_almost_everywhere_mono (@hausdorff_measure_is_measure R Y m) _ hDomain)
  =>y [v hValue].
exists v;split;first exact:hW y v hValue.
exact:hValue.
Qed.
End RectifiableImageSummable.
