(** Federer (1969), 4.1.28, p. 385,
    implication (3) to (4): apply
    the original area formula of
    4.1.25 to a characteristic source.
    Its full-fibre density has integer
    Euclidean length. This supporting result
    permits every source field whose
    Euclidean length is integer almost
    everywhere; no pointwise representative
    restriction is imposed. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading ExteriorNorm CurrentCoefficientNorms CurrentSimpleVectorEuclideanNorm
  CompactSummableMultivectors CompactSummableMultivectorAmbient
  LipschitzUP HausdorffMeasure EuclideanLebesgueDimensions
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralGraphEquivalence
  ExtendedRealOrderTopology SummableRealFunctionUP PartialFunctionUP PartialFunctionBasic
  PartialFunctionExtensionUP PartialFunctionExtensionSealed
  CurrentAreaNormalisedImageSealed CurrentAreaNormalisedImageMass
  CurrentAreaFibreSumUP CurrentAreaFibreDensitySealed CurrentAreaFibreMassIntegral
  CurrentLipschitzAreaGeometry CurrentAreaFibreIntegerMass
  NonnegativeSum NonnegativeSumSupport FibreNonnegativeSum
  VitaliNonmeasurableSet LipschitzLebesgueGoodFibres.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section IntegerAreaDensity.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables m n : nat.
Local Notation X := (R_n R m).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation V := (exterior_power (R_n R n) m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Variable xi : @compact_summable_multivector_space R h2 m m Full hFull.
Local Notation raw := (@compact_summable_multivector_ambient_value R h2 m m Full hFull xi).
Local Notation NS := (@exterior_norm R h2 (R_n R m) (@euclidean_inner_product R m)
  (@euclidean_inner_productP R m) m).
Local Notation N := (@exterior_norm R h2 (R_n R n) (@euclidean_inner_product R n)
  (@euclidean_inner_productP R n) m).
Local Notation M := (@current_vector_mass R h2 n m).
Local Notation r := (fun x => @current_vector_mass R h2 m m (raw x)).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation H := (@hausdorff_measure R Y m).
Variable f : X -> R_n R n.
Hypothesis hLip : @is_metric_lipschitz R
  (inner_metric_space (@euclidean_inner_productP R m)) Y setT f.
Local Notation u := (@CurrentAreaNormalisedImage.value R m n f raw).
Local Notation eta := (@CurrentAreaFibreDensity.value R h2 X n m f u).

(** Source for [current_integer_source_area_density]:
    the original integer multiplicity assertion
    needed in 4.1.28(4), p. 385.
    All original source points of each
    defined fibre remain, and undefined
    normalized terms receive no assigned
    values. The actual area geometry
    supplies the common signed unit line. *)
Theorem current_integer_source_area_density :
  measure_almost_everywhere mu [set x | exists q : nat, NS (raw x) = q%:R] ->
  measure_almost_everywhere H [set y | exists v : V,
    partial_function_graph eta y v /\
    (v != 0 -> exists q : nat, (0 < q)%N /\ N v = q%:R)].
Proof.
move=> hSourceInteger.
have hH := @hausdorff_measure_is_measure R Y m.
have hGeometry := @current_lipschitz_area_geometry R h2 m n xi f hLip.
have hIntegerFibres := @lipschitz_lebesgue_good_fibres R m n f
  [set x | exists q : nat, NS (raw x) = q%:R] hLip hSourceInteger.
have hMass : exists b : R, is_measure_integral mu
    (partial_function_total (fun x => ((r x)%:E : extended_real_line R))) b%:E.
  exists (@compact_summable_multivector_size R h2 m m Full hFull xi).
  apply: (measure_integral_graph_equivalent _
    (@compact_summable_multivector_ambient_integral R h2 m m Full hFull xi))
    => x z; exact: real_total_integrand_graph.
have hNonnegative x : (0 <= r x)%R.
  exact: real_seminorm_nonnegative (@current_vector_mass_real_norm R h2 m m).1 _.
have hFinite := @current_area_fibre_mass_almost_finite R m n f r
  hLip hNonnegative hMass.
pose w := @PartialFunctionExtension.value X V u 0%R.
have hW : is_partial_function_total_extension u w :=
  @PartialFunctionExtension.laws X V u 0%R.
apply: (@measure_almost_everywhere_mono R Y H hH _ _ _
  (measure_almost_everywhere_and hH hGeometry
    (measure_almost_everywhere_and hH hIntegerFibres hFinite)))
  => y [[v [hValue [hSimple [_ hGeometryAt]]]] [hIntegerAt hFiniteAt]].
exists v; split; first exact hValue.
move=> hNonzero.
have hSum := (@CurrentAreaFibreDensity.laws R h2 X n m f u y v).1 hValue.
have hMassNorm := @current_simple_vector_euclidean_norm R h2 n m v hSimple.
have hIntegerTerms x z : f x = y -> partial_function_graph u x z ->
    exists a : R, @real_integers R a /\ z = a *: ((M v)^-1 *: v).
  move=> hXY hGraph.
  have [s [hSign hSigned]] := (hGeometryAt hNonzero).2 x z hXY hGraph.
  have [q hNorm] := hIntegerAt x hXY.
  exists (s*NS (raw x)); split.
  - rewrite hNorm; case: hSign => ->.
    + exists (Posz q); by rewrite mul1r.
    + exists (- Posz q)%Z; by rewrite mulN1r mulrNz.
  - rewrite hMassNorm; exact hSigned.
have hMassEquality : nonnegative_sum [set x | f x = y]
    (fun x => (M (w x))%:E) = fibre_nonnegative_sum f (fun x => (r x)%:E) y.
  apply: nonnegative_sum_ext => x hXY.
  have [z hGraph] := @current_area_fibre_sum_input_domain R X n m f u y v hSum x hXY.
  rewrite (hW x z hGraph).
  by rewrite (@current_area_normalised_image_mass R h2 m n f raw x z hGraph).
have hFiniteNorm : (nonnegative_sum [set x | f x = y]
    (fun x => (M (w x))%:E) < +oo)%E by rewrite hMassEquality.
have [q [hQ hIntegerNorm]] := @current_area_fibre_integer_mass R h2 X n m
  f u w y v hW hSum hNonzero hIntegerTerms hFiniteNorm.
exists q; split; first exact hQ.
exact: eq_trans (esym hMassNorm) hIntegerNorm.
Qed.
End IntegerAreaDensity.
