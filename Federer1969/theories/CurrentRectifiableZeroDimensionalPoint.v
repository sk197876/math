(** Federer (1969), 4.1.30, pp. 387–388:
    the actual unit point current in R^0
    satisfies the original field and action
    hypotheses. These endpoint laws reuse counting
    measure, the literal scalar exterior unit
    and the existing Dirac current. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import ModuleQuotient Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  ExteriorGrading ExteriorPowers SimpleZeroDegree AssociatedSubspace
  AlternatingForms AlternatingPairing AlternatingZero CurrentCoefficientNorms
  CurrentZeroDegreeExteriorLaws CurrentSpaces CurrentDirac CurrentDiracDensity
  CurrentEvaluation SmoothCompactSet PartialFunctionUP PartialFunctionBasic
  MeasurableTotalBasic MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP SummableRealFunctionUP HausdorffMeasure HausdorffCountingMeasure
  PointMassMeasure PointMassIntegral RectifiableSetUP RectifiableElementary
  MeasureRestriction MeasureApproximateTangentUP OpenEuclideanApproximateTangent
  CurrentRectifiableFieldUP CurrentRectifiableSourceUP CurrentPointEvaluation
  CurrentSimpleVectorEuclideanNorm ExteriorNorm MeasureLpMembershipUP
  FiniteMeasureVectorConstant CountingPair FiniteHausdorffZeroRectifiability
  FiniteZeroHausdorffPointData IntegerTangentCarriedField.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section RectifiableZeroDimensionalPoint.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Local Notation X:=(R_n R 0%N).
Local Notation XT:=(inner_metric_space (@euclidean_inner_productP R 0%N)).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R 0%N)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R 0%N)).
Local Notation Full:=(fun _:X=>True).
Local Notation hFull:=(fun (x:X) (_:True)=>norm_full_domain_interior NX x).
Local Notation K:=( @smooth_compact_singleton R X NX hNX Full 0 Logic.I).
Local Notation unit:=( @current_scalar_multivector_unit R 0%N).
Local Notation xi:=(fun _:X=>unit).
Local Notation H:=( @hausdorff_measure R XT 0%N).
Local Notation hH:=( @hausdorff_measure_is_measure R XT 0%N).

(** Source for [current_rectifiable_rzero_hausdorff_point_mass]:
    the actual zero-dimensional measure used by
    the endpoint of 4.1.30, p. 388,
    is the unit point mass on
    R^0, by 2.10.2(1), p. 171. *)
Lemma current_rectifiable_rzero_hausdorff_point_mass:
  H=@point_mass R X 0.
Proof. exact:(@zero_dimensional_hausdorff_point_mass R).
Qed.

(** Source for [current_rectifiable_rzero_unit_locus]:
    the original nonzero locus W in
    4.1.30, p. 387, is all
    of R^0 for its actual exterior unit. *)
Lemma current_rectifiable_rzero_unit_locus:
  @current_rectifiable_field_locus R 0%N 0%N xi=Full.
Proof.
have hUnit:unit!=0.
  apply/eqP=>hZero.
  have hScalar:=congr1 (@exterior_zeroth_inverse R X) hZero.
  rewrite /unit /current_scalar_multivector_unit exterior_zeroth_inclusionK linear0 in hScalar.
  by move:(@oner_neq0 R);rewrite hScalar eqxx.
apply/seteqP;split=>x _;first by [].
exact:hUnit.
Qed.

(** Source for [current_rectifiable_rzero_unit_field]: the
    actual nonzero R^0 endpoint satisfies every
    original hypothesis in 4.1.30, p. 387.
    Its mass integral is one and
    the actual approximate tangent is the
    full, zero-dimensional source space. *)
Theorem current_rectifiable_rzero_unit_field:
  @is_current_rectifiable_field R h2 0%N 0%N Full K xi.
Proof.
have hFinite : (H Full < +oo)%E.
  rewrite current_rectifiable_rzero_hausdorff_point_mass (@point_mass_in R X 0 Full I).
  exact: ltry.
have hRect := @finite_hausdorff_zero_rectifiable R XT Full hFinite.
constructor.
- exact:(@measurable_total_constant R X
    [the topologicalType of real_norm_metric_space
      (@current_vector_mass_real_norm R h2 0%N 0%N)] H hH unit).
- exists 1%R.
  rewrite current_rectifiable_rzero_hausdorff_point_mass.
  pose f := fun x : X => @current_vector_mass R h2 0%N 0%N (xi x).
  have hOne : f (0:X) = 1.
    by rewrite /f /current_scalar_multivector_unit current_vector_mass_zeroth_scalar normr1.
  rewrite -hOne.
  exact: (@point_mass_real_integral R X 0 f).
- move=>x hOutside;exfalso;apply:hOutside.
  exact:(@coordinate_zero R x).
- by rewrite current_rectifiable_rzero_unit_locus.
- rewrite current_rectifiable_rzero_unit_locus.
  have hTangent := @finite_zero_carrier_unit_tangent R h2 0%N Full
    (@hausdorff_zero_every_set_measurable R XT Full) hRect.
  apply: (measure_null_subset hH _ hTangent)=> x [hX hNot].
  split; first exact: hX.
  move=> hPlane; apply: hNot; split; last exact: hPlane.
  exact: (simple_zero_iff unit).2 erefl.
Qed.

(** Source for [current_rectifiable_rzero_unit_dirac_action]:
    the original Hausdorff-density action in 4.1.30,
    p. 387, is the actual
    unit Dirac current at this endpoint. *)
Theorem current_rectifiable_rzero_unit_dirac_action:
  @is_current_rectifiable_source R h2 0%N 0%N Full hFull xi
    (@dirac_current R h2 0%N Full hFull 0).
Proof.
move=>phi;rewrite dirac_current_evaluation
  current_rectifiable_rzero_hausdorff_point_mass.
have hIntegral:=@point_mass_real_integral R X 0
  (fun x=>pairing (xi x) (@current_test_value R h2 0%N Full hFull 0%N phi x)).
by rewrite /xi current_scalar_multivector_unit_pairing in hIntegral.
Qed.
End RectifiableZeroDimensionalPoint.

(** Source for [current_rectifiable_unit_pair_field]: in 4.1.30,
    p. 387, the exterior unit on two distinct points and zero elsewhere
    gives the zero-dimensional source current δ_a + δ_b. Its tangent
    plane on the carrier is the zero plane. This uses counting measure
    and the degree-zero tangent law from the qualification of 4.1.28. *)
Theorem current_rectifiable_unit_pair_field (R : realType) (h2 : (1+1:R)!=0)
    n (a b : R_n R n) (hab : a!=b) :
  let X := R_n R n in
  let U := fun _ : X => True in
  let NX := inner_norm (@euclidean_inner_productP R n) in
  let hNX := inner_norm_real_norm (@euclidean_inner_productP R n) in
  let hU := fun (x : X) (_ : True) => norm_full_domain_interior NX x in
  let B := [set a] `|` [set b] in
  let unit := @current_scalar_multivector_unit R n in
  let xi := fun x => if pselect (B x) then unit else 0 in
  let D := @dirac_current R h2 n U hU in
  exists K : smooth_compact_set hNX U,
    @is_current_rectifiable_field R h2 n 0%N U K xi /\
    @is_current_rectifiable_source R h2 n 0%N U hU xi (D a+D b).
Proof.
move=> X U NX hNX hU B unit xi D.
pose XT := real_norm_metric_space hNX.
pose IT := inner_metric_space (@euclidean_inner_productP R n).
pose H := @hausdorff_measure R IT 0%N.
pose hH := @hausdorff_measure_is_measure R IT 0%N.
pose gamma := measure_restrict H B.
pose hG := measure_restrict_is_measure hH B.
pose VN := @current_vector_mass R h2 n 0%N.
pose hVN := @current_vector_mass_real_norm R h2 n 0%N.
pose K := @Build_smooth_compact_set R X NX hNX U B (fun _ _ => Logic.I)
  (@compactU XT [set a] [set b] (@compact_set1 XT a) (@compact_set1 XT b)).
have hB := @hausdorff_zero_every_set_measurable R IT B.
have hMass : H B=(2:R)%:E by rewrite /H /B hausdorff_zero_counting_measure
  (@counting_measure_distinct_pair R IT a b hab).
have hTotal : gamma setT=(2:R)%:E by rewrite /gamma /measure_restrict setIT.
have hFinite : (H B < +oo)%E by rewrite hMass ltry.
have hRect := @finite_hausdorff_zero_rectifiable R IT B hFinite.
have hLp := (@finite_measure_vector_constant_integral R X (exterior_power X 0%N)
  VN hVN gamma hG 2 unit hTotal).1.
have hAction : forall phi : @current_test_space R h2 n U hU 0%N,
    is_measure_integral gamma (real_total_integrand (fun x =>
      pairing unit (@current_test_value R h2 n U hU 0%N phi x)))
      (@current_value R h2 n U hU 0%N (D a+D b) phi)%:E.
  move=> phi.
  pose f x := pairing unit (@current_test_value R h2 n U hU 0%N phi x).
  have hI := @hausdorff_zero_distinct_pair_integral R IT a b f hab.
  pose E := @current_point_evaluation R h2 n 0%N U hU phi.
  have he : E (D a+D b)=f a+f b.
    rewrite (linD (hom_linear E)) /E !current_point_evaluation_values !dirac_current_evaluation.
    by rewrite /f /unit !current_scalar_multivector_unit_pairing.
  change (is_measure_integral gamma (real_total_integrand f) (E (D a+D b))%:E).
  by rewrite he.
have hs : simple unit := (simple_zero_iff unit).2 erefl.
have hn : exterior_norm h2 (@euclidean_inner_productP R n) unit = 1.
  rewrite -(@current_simple_vector_euclidean_norm R h2 n 0%N unit (fun _ => hs)).
  by rewrite /unit /current_scalar_multivector_unit current_vector_mass_zeroth_scalar normr1.
have ht := @finite_zero_carrier_unit_tangent R h2 n B hB hRect.
have hGeometry : measure_almost_everywhere_on H B [set x | exists q : nat,
    simple unit /\ (0<q)%N /\ exterior_norm h2 (@euclidean_inner_productP R n) unit=q%:R /\
    measure_approximate_tangent_cone hNX gamma 0%N x=[set v | FedererSimple.T unit v]].
  apply: (measure_null_subset hH _ ht)=> x [hBX hNot].
  split; first exact: hBX.
  move=> hTangent; apply: hNot; exists 1%N.
  split; first exact: hs.
  split; first by [].
  by split.
have [g [hg [hSource [_ hValues]]]] := @integer_tangent_carried_field R h2 n 0%N
  U hU K B hB hRect (fun x hx => hx) (fun _ : X => unit) hLp (D a+D b) hAction hGeometry.
have e : g=xi := funext hValues.
by exists K; rewrite -e; split.
Qed.
