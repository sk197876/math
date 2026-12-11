(** Federer (1969), 4.5.9, p. 482: supplied proof detail for "f is L^n
    almost determined by T".  Let f and g be L^n measurable real
    functions on R^n such that, for every phi in D^n(R^n), the function
    <e_1 ^ ... ^ e_n, phi> (f - g) is L^n summable (this holds when
    T = E^n restricted f = E^n restricted g).  Then (f - g) e_1 ^ ... ^
    e_n is an L^n locally summable n-vectorfield in the sense of 4.1.1,
    p. 346 (and 4.1.7, p. 358): it is measurable and, testing with the
    forms u_r Omega of SubgraphCurrentBumpTest.v with u_r = 1 on a
    compact set K, the integral of |f - g| ||e_1 ^ ... ^ e_n|| over K is
    finite. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct
  FiniteCoordinates FiniteExteriorPowers ExteriorGrading AlternatingForms
  NormHigherCurveDerivativeUP NormBoundedLinearTopology
  CompactScalarVectorIdentification TotalScalarMeasurability
  BorelFunctionUP BorelFunctionBasic
  TopologicalBorel SmoothCompactSet CurrentCoefficientNorms CurrentSpaces
  CurrentDensityUP CurrentDensityNormMeasurable MeasureUP MeasureIntegralUP
  MeasurableFunctionUP MeasurableTotalBasic RealTotalMeasurabilityProjection
  MeasurableExtendedParts MeasurableExtendedArithmetic
  MeasurableGraphEquivalence MeasureFiniteRealSumIntegral
  MeasureIntegralGraphEquivalence PartialFunctionUP PartialZeroExtension
  PartialExtendedArithmetic SummableRealFunctionUP SummableRealArithmetic
  SummableSubsetRestriction MeasureAlmostUP MeasureAlmostBasic
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  AdmissibleDeformationPushforward NormalTopCoefficient
  SubgraphCurrentBumpTest.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphCurrentLocalSummable.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation M := (@current_vector_mass R h2 n n).
Local Notation hM := (@current_vector_mass_real_norm R h2 n n).
Local Notation hAbs := (scalar_absolute_value_norm R).
Local Notation top := (e_lambda (@coordinate_basis R n) (ord_tuple n)).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation DT := (@current_test_space R h2 n setT hV n).
Local Notation coef := (@normal_top_coefficient R h2 n).

Variables f g : X -> R.
Hypothesis hf : is_measure_measurable_function Leb (real_total_integrand f).
Hypothesis hg : is_measure_measurable_function Leb (real_total_integrand g).

(** Source for [subgraph_current_difference_measurable]: f - g is L^n
    measurable, Federer 2.3.3, p. 74 (sums of measurable functions),
    as used for "f is L^n almost determined by T" in 4.5.9, p. 482.
    Supplied proof detail. *)
Lemma subgraph_current_difference_measurable :
  is_measure_measurable_function Leb
    (real_total_integrand (fun x => f x - g x)).
Proof.
have hn := measurable_extended_negation hLeb hg.
have hng : is_measure_measurable_function Leb
    (real_total_integrand (fun x => - g x)).
  apply: (measurable_function_graph_equivalent _ hn) => x y.
  rewrite real_total_integrand_graph /=; split.
    by case=> b [/real_total_integrand_graph <- <-].
  by move=> <-; exists (g x)%:E; split=> //; exact/real_total_integrand_graph.
have hdom : measure_almost_everywhere Leb (partial_function_domain
    (partial_extended_function_add (real_total_integrand f)
      (real_total_integrand (fun x => - g x)))).
  apply: (measure_almost_everywhere_mono hLeb _
    (measure_almost_everywhere_true hLeb)) => x _.
  exists (f x - g x)%:E.
  apply: (real_total_sum_embedding_graph f (fun x => - g x) x _).2.
  exact/real_total_integrand_graph.
have hs := measurable_extended_function_add hLeb hf hng hdom.
exact: (measurable_function_graph_equivalent
  (real_total_sum_embedding_graph f (fun x => - g x)) hs).
Qed.

Hypothesis hfg : forall phi : DT, exists a : R, is_measure_integral Leb
  (real_total_integrand (fun y => coef phi y * f y - coef phi y * g y)) a%:E.

(** Source for [subgraph_current_difference_density]: (f - g) e_1 ^ ...
    ^ e_n is L^n locally summable, Federer 4.1.1, p. 346 and 4.1.7,
    p. 358; the hypothesis "T = E^n restricted f" of 4.5.9, p. 482,
    presupposes it.  Supplied proof detail: on a compact K with
    |x| <= c, u_r = 1 for r = |c| + 1, and
    |f - g| ||e_1 ^ ... ^ e_n|| = ||e_1 ^ ... ^ e_n|| |u_r (f - g)|. *)
Lemma subgraph_current_difference_density :
  @is_locally_integrable_current_density R h2 n n Leb
    (fun x => (f x - g x) *: top).
Proof.
constructor.
  apply: (@current_density_weak_topology_measurable R h2 n n X Leb hLeb).
  have hh := real_total_measurability_projection hLeb
    subgraph_current_difference_measurable.
  have h1 := real_total_scalar_measurable hLeb hh.
  pose L := scalar_coefficient_linear_map top.
  have hL : norm_bounded_linear (fun t : R^o => `|t|) M L.
    exists (M top); split; first exact: real_seminorm_nonnegative hM.1 _.
    move=> t; rewrite /L /=.
    change (M (t *: top) <= M top * `|t|).
    by rewrite (real_seminorm_scale hM.1) mulrC.
  have h3 := measurable_total_borel_postcomposition hLeb h1
    (continuous_borel_function
      (@norm_bounded_linear_continuous R R^o _ _ _ hAbs hM L hL)).
  apply: (measurable_function_graph_equivalent _ h3) => x y.
  exact: iff_refl.
move=> K.
have [c hc] := @admissible_compact_norm_bound R n _
  (smooth_compact_is_compact K).
pose r := `|c| + 1.
have hr : 0 < r by exact: ltr_wpDl (normr_ge0 c) ltr01.
have [phi hphi] := @subgraph_current_bump_test R h2 n r hr.
have [a ha] := hfg phi.
have hsum : summable_real_functions Leb
    (fun y => coef phi y * f y - coef phi y * g y) by exists a.
have [b hb] := summable_real_absolute hLeb hsum.
have hs := real_total_integral_scale hLeb (M top) hb.
have hKMeas : measure_measurable Leb (smooth_compact_carrier K).
  apply: (@euclidean_distribution_measure_borel R n).
  apply: closed_borel_set; apply: compact_closed (smooth_compact_is_compact K).
  exact: metric_hausdorff.
have [d hd] := summable_measurable_zero_extension hLeb hKMeas
  (ex_intro _ (M top * b) hs).
exists d; apply: (measure_integral_graph_equivalent _ hd) => x y.
rewrite real_total_integrand_graph.
case: pselect => hx.
  rewrite (partial_function_zero_extension_on _ _ _ hx).
  rewrite real_total_integrand_graph !hphi.
  have hxr : NX x <= r.
    apply: le_trans (hc x hx) _; apply: le_trans (ler_norm c) _.
    by rewrite /r lerDl.
  have [_ h1 _] := subgraph_current_bump_laws x hr.
  by rewrite (h1 hxr) (real_seminorm_scale hM.1) !mul1r mulrC.
rewrite (partial_function_zero_extension_off _ _ _ hx).
change (y = 0%E <-> 0%E = y); by split=> ->.
Qed.

End SubgraphCurrentLocalSummable.
