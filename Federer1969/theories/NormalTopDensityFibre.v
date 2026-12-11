(** Federer (1969), 4.5.8, pp. 481-482: the masses of the slices
    <S restricted beta_r, p, y> on the fibres.  For phi in D^n(R^n),
    n = d + 1, and beta_r = b_(r+1)(Y_{n+1}) Y_{n+1} (f_phi o p) of
    NormalTopDensityTests.v, for L^n almost all y,
      M<S restricted beta_r, p, y>
        = |f_phi(y)| ||<S,p,y>||(b_(r+1)(Y_{n+1}) |Y_{n+1}|),
    because <S restricted beta_r,p,y> = <S,p,y> restricted beta_r
    (4.3.1, p. 437), ||Z restricted beta|| = |beta| ||Z|| (4.1.7,
    p. 356) and ||<S,p,y>|| vanishes off p^{-1}{y}, where
    f_phi(p x) = f_phi(y).  Supplied proof detail of "T = E^n
    restricted gamma" (step P6'-a of PROGRESS.md). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  AlternatingForms AlternatingZero CurrentCoefficientNorms
  CurrentZeroCovectorMaps CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion NormalisedCurrentSealed NormalCurrentsUP
  FlatCurrentsUP MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureSplit
  MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness
  MeasureSubsetIntegral MeasureSubsetConstantIntegral
  MeasureUpperAlmostEquality MeasureUpperIntegralScale PartialFunctionUP
  PartialFunctionBasic PartialFunctionPostcomposition PartialZeroExtension
  PartialZeroExtensionLaws SummableRealFunctionUP
  DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP
  EuclideanLebesgueDimensions LipschitzUP SmoothTestSpaces
  SmoothTestEvaluation CurrentTestFormProduct CurrentContraction
  CurrentMassSealed MapSliceDefinition MapSliceSliceLaws MapSliceLocalFlat
  NormalTopCutoff NormalTopSlab NormalTopSlabForm NormalTopSliceBasic
  NormalTopCoefficient NormalTopForms NormalTopStatement
  NormalTopDensityTests NormalTopSliceNormal NormalTopSliceSupport
  NormalTopDensityUpper ExtendedRealOrderTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopDensityFibre.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation Z := (R_n R n).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation C m := (@current_space R h2 (n + 1) setT hU m).
Local Notation DTZ m := (@current_test_space R h2 n setT hV m).
Local Notation hE m := (@current_smooth_space_laws R h2 (n + 1) setT hU m).
Local Notation inc m := (smooth_test_inclusion (hE m)).
Local Notation contract0 m beta T :=
  (@current_contraction R h2 (n + 1) 0 m setT hU (inc 0 beta) T).
Local Notation rep m :=
  (@is_integration_representable_current R h2 (n + 1) m setT hU).
Local Notation var m P hP :=
  (@NormalisedCurrent.measure R h2 (n + 1) m setT hU P hP).
Local Notation lnormal S :=
  (@is_locally_normal_current R h2 (n + 1) setT hU n S).
Local Notation p := (@normal_top_projection R n).
Local Notation hp := (@normal_top_projection_lipschitz R n).
Local Notation Y := (@normal_top_height R n).
Local Notation slice T hT y :=
  (@map_slice R h2 (n + 1) n 0 setT hU p hp T hT y).
Local Notation M0 := (@CurrentMass.value R h2 (n + 1) 0 setT hU).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation beta phi r := (@normal_top_density_test R h2 d phi r).

(** Source for [normal_top_fibre_upper]: if ||P|| vanishes off the
    fibre p^{-1}{y} and F = c G on that fibre, c >= 0, then
    ||P||(F) = c ||P||(G) for upper integrals, Federer 2.4.2, p. 81,
    and 2.4.4, p. 82 (integrals of almost equal functions and of
    positive multiples), as used for the slices of 4.5.8, p. 482.
    Supporting lemma. *)
Lemma normal_top_fibre_upper (P : C 0) (hP : rep 0 P) (y : Z)
    (F G : UT -> R) (c : R) :
  var 0 P hP [set x : UT | p (set_val x) <> y] = 0%E ->
  (forall x : UT, p (set_val x) = y -> F x = c * G x) -> 0 <= c ->
  measure_upper_integral (var 0 P hP) (partial_function_zero_extension
    (0 : extended_real_line R) setT (real_total_integrand F)) =
  (c%:E * measure_upper_integral (var 0 P hP) (real_total_integrand G))%E.
Proof.
move=> hnull hFG hc.
have hm := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 (n + 1) 0 setT hU P hP)).
have hAE g : (forall x : UT, p (set_val x) = y -> partial_function_agreement
    (partial_function_zero_extension (0 : extended_real_line R) setT
      (real_total_integrand F)) g x) ->
    measure_almost_equal (var 0 P hP) (partial_function_zero_extension
      (0 : extended_real_line R) setT (real_total_integrand F)) g.
  move=> hag; apply: (measure_null_subset hm _ hnull) => x hx hpx.
  exact: hx (hag x hpx).
case: (eqVneq c 0) => [c0|cn0].
  rewrite c0 mul0e.
  have hZ := @measure_nonnegative_constant_subset_integral R UT (var 0 P hP)
    setT 0 hm (measure_measurable_whole hm) (lexx 0).
  rewrite mul0e in hZ.
  pose g0 := partial_function_zero_extension (0 : extended_real_line R) setT
    (partial_function_total (fun _ : UT => (0 : extended_real_line R))).
  rewrite (measure_upper_integral_almost_equal hm (hAE g0 _)).
    exact: measure_upper_integral_unique
      (measure_upper_integral_specification _ _) hZ.2.1.
  move=> x hx; exists 0%E; split.
    apply/partial_zero_extension_whole_graph/real_total_integrand_graph.
    by rewrite hFG // c0 mul0r.
  exact/partial_zero_extension_whole_graph.
have hc0 : 0 < c by rewrite lt_def cn0 hc.
rewrite -(measure_upper_integral_positive_scale hm _ hc0).
apply: (measure_upper_integral_almost_equal hm); apply: hAE => x hx.
exists (c * G x)%:E; split.
  apply/partial_zero_extension_whole_graph/real_total_integrand_graph.
  by rewrite hFG.
by exists (G x)%:E; split; first exact/real_total_integrand_graph.
Qed.

Variables (S : C n) (hS : lnormal S).
Local Notation hL := (normal_top_locally_flat hS).
Local Notation Zy y := (normal_top_slice hL y).

(** Source for [normal_top_density_fibre]: for L^n almost all y,
    M<S restricted beta_r,p,y> = |f_phi(y)| ||<S,p,y>||(b_(r+1)(Y_{n+1})
    |Y_{n+1}|), from <S restricted beta,p,y> = <S,p,y> restricted beta
    (Federer 4.3.1, p. 437), M(Z restricted beta) = ||Z||(|beta|)
    (4.1.7, p. 356), and spt <S,p,y> in p^{-1}{y} (4.3.1, p. 437), in
    the proof of 4.5.8, p. 482.  Supplied proof detail. *)
Lemma normal_top_density_fibre (phi : DTZ n) r :
  measure_almost_everywhere Leb [set y | forall hR : rep 0 (Zy y),
    M0 (slice (contract0 n (beta phi r) S) (hL (beta phi r)) y) =
    (`|coef phi y|%:E * measure_upper_integral (var 0 (Zy y) hR)
      (real_total_integrand (fun x : UT =>
        (normal_top_slab_cutoff r.+1 (set_val x) * `|Y (set_val x)|)%R)))%E].
Proof.
have hA := measure_almost_everywhere_and hLeb
  (normal_top_slice_contraction hS) (normal_top_slice_fibre_null hS).
apply: (measure_almost_everywhere_mono hLeb _ hA) => y [hc hf] hR.
rewrite -hc (normal_top_contraction_mass hR) /measure_subset_upper_integral.
apply: (normal_top_fibre_upper (hf hR) _ (normr_ge0 _)) => x hx.
have [h1 _] := normal_top_density_test_values phi r x.
have hv : zero_form_value (@current_test_value R h2 (n + 1) setT hU 0
    (beta phi r) (set_val x)) = normal_top_slab_cutoff r.+1 (set_val x) *
    (Y (set_val x) * coef phi (p (set_val x))).
  by rewrite -[RHS](@current_scalar_zero_form_inverse R (n + 1)) -h1.
rewrite hv hx.
have /andP[hb _] := normal_top_cutoff_range r.+1 (Y (set_val x)).
by rewrite !normrM (ger0_norm hb) mulrA mulrC.
Qed.

End NormalTopDensityFibre.
