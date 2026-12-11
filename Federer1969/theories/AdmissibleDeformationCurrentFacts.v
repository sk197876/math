(** Federer (1969), 4.2.2, p. 397: "If m > 0, then dT is also u
    admissible."  The zero current is u admissible in every degree, and
    the boundary of an m dimensional u admissible current, m > 0, is an
    m - 1 dimensional u admissible current. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct NormOpenDomainLaws CurrentDomain CurrentSpaces
  CurrentBoundary CurrentBoundarySquared CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentMassSealed CurrentMassFiniteAlgebra
  CurrentMassRepresentation NormalCurrentsUP NormalCurrentLinear
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureUpperAlmostEquality MeasureDensityNullSets
  PartialFunctionUP PartialFunctionBasic ExtendedRealOrderTopology
  SummableRealFunctionUP
  AdmissibleDeformationUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section AdmissibleDeformationCurrentFacts.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C := (fun p => @current_space R h2 n Full hFull p).
Variable u : X -> R.

(** Source for [admissible_zero_variation]: ||0|| = 0, by
    M(0) = ||0||(R^n) = 0, Federer 4.1.7, p. 358, supporting 4.2.2,
    p. 397. *)
Lemma admissible_zero_variation p
    (h0 : @is_integration_representable_current R h2 n p Full hFull (0 : C p))
    (A : set UT) :
  @NormalisedCurrent.measure R h2 n p Full hFull (0 : C p) h0 A = 0%E.
Proof.
have hm := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n p Full hFull (0 : C p) h0)).
have hTot := current_represented_mass_total h0.
rewrite current_mass_zero in hTot.
apply/eqP; rewrite eq_le (measure_nonnegative hm) andbT hTot.
exact: (measure_mono hm (@subsetT _ A)).
Qed.

(** Source for [admissible_degree_current_zero]: the zero current
    satisfies the conditions T in N_p(R^n), ||T||{u = 0} = 0 and
    ||T||(u^-p) < oo of Federer 4.2.2, p. 397. *)
Lemma admissible_degree_current_zero p :
  is_admissible_degree_current u (0 : C p).
Proof.
split; first exact: normal_current_zero.
move=> h0; split; first exact: admissible_zero_variation.
have hm := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n p Full hFull (0 : C p) h0)).
rewrite /admissible_weight_integral.
rewrite (@measure_upper_integral_almost_equal R UT _ hm _
  (partial_function_total (fun _ : UT => (0 : extended_real_line R)))).
  by rewrite (measure_upper_extended_zero hm) ltry.
rewrite /measure_almost_equal /measure_almost_everywhere.
exact: admissible_zero_variation.
Qed.

(** Source for [admissible_boundary_current]: if m > 0 and T is an m
    dimensional u admissible current, then dT is u admissible, Federer
    4.2.2, p. 397. *)
Theorem admissible_boundary_current j (T : C j.+1) :
  is_admissible_current u T ->
  is_admissible_current u (@current_boundary R h2 n j Full hFull T).
Proof.
case: j T=> [|i] T [_ hB] //=; split=> //.
rewrite current_boundary_squared.
exact: admissible_degree_current_zero.
Qed.
End AdmissibleDeformationCurrentFacts.
