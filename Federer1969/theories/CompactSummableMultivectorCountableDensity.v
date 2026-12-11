(** Federer (1969), 4.1.29, p. 387, separability assertion:
    the original Omega_m(U), with its actual Lebesgue L1 size,
    has one countable approximating family. Use the preceding
    compact-coordinate nets and the original compact neighbourhood
    exhaustion of 4.1.1, p. 344. This is an input to the
    retracted image argument for F_(m,K), not separability of
    arbitrary fixed-index flat spaces. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets cardinality reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct ExteriorGrading CurrentDomain
  CurrentCoefficientNorms CurrentVectorSpaces EuclideanOpenDomainMeasure
  CompactSummableMultivectors CompactSummableFieldSealed
  CompactSummableFieldLaws CompactSummableCountableContinuousDensity
  MetricSubsetBackground IsotropyGroupTopology SmoothCompactSet
  SmoothCompactExhaustionUP SmoothCompactExhaustionSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section OriginalMultivectorDensity.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation UT := [the metricType R of metric_subset (U : set XT)].
Local Notation V := (exterior_power X m).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation mu := (@euclidean_open_domain_measure R n U).
Local Notation hMu := (proj1 (@euclidean_open_domain_measure_laws R n U hU)).
Local Notation W := (@compact_summable_multivector_space R h2 n m U hU).
Local Notation size := (@compact_summable_multivector_size R h2 n m U hU).

(** Source for [compact_summable_multivector_countable_density]:
    one countable L1-dense family in the actual Omega_m(U),
    supporting 4.1.29, p. 387. All original natural dimensions,
    empty U and above-dimensional coefficients are retained. The
    approximants have compact supports in U, which need not be
    one common compact or the support of the original field. *)
Theorem compact_summable_multivector_countable_density :
  exists D : set W, countable D /\
    forall f : W, forall epsilon : R, 0<epsilon ->
      exists g, D g /\ size (f-g)<epsilon.
Proof.
pose E := @SmoothCompactExhaustion.value R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) U hU.
have hE := @SmoothCompactExhaustion.laws R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) U hU.
pose K (j : nat) : set UT := (set_val : UT -> XT) @^-1` smooth_compact_carrier (E j).
have hCompact (j : nat) : @compact UT (K j).
  exact: (@set_type_compact_preimage XT U (smooth_compact_carrier (E j))
    (smooth_compact_is_compact (E j)) (smooth_compact_in_domain (E j))).
have hCofinal (C : set UT) (hC : @compact UT C) :
    exists j, C `<=` K j.
  pose S : set X := (set_val : UT -> XT) @` C.
  have hInclusion : continuous (set_val : UT -> XT).
    exact: (@metric_subset_inclusion_continuous R XT U).
  have hS : @compact XT S.
    exact: (continuous_compact (continuous_subspaceT hInclusion) hC).
  have hSU : S `<=` U.
    move=> y [z hz <-]; exact: set_valP z.
  pose J := @Build_smooth_compact_set R X NX hNX U S hSU hS.
  have [j [O [hO [hJO hOK]]]] := @smooth_compact_exhaustion_neighbourhood
    R X NX hNX U E hE J.
  exists j=> z hz.
  apply: (@hOK (set_val z)); apply: (@hJO (set_val z)); by exists z.
have [d [b hb]] := @current_vector_finite_basis R h2 n m.
have [D [hCountable [_ hDense]]] := @compact_summable_countable_continuous_density
  R UT V VN hVN mu hMu (proj2 (@euclidean_open_domain_measure_laws R n U hU))
  d b hb K hCompact hCofinal.
exists D; split; first exact: hCountable.
exact: hDense.
Qed.
End OriginalMultivectorDensity.
