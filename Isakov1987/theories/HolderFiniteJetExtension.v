(** Isakov (1987), Theorem 2, pp. 284–285, for the power
    modulus used by Santilli (2019), Theorem 2.12. All Taylor
    coefficients agree on a compact set of arbitrarily large
    measure and the highest differential is locally Hölder. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm FiniteCoordinates Hom
  EuclideanLebesgueDimensions EuclideanLebesgueCompactInner HilbertFormCompactness MeasureUP MeasureBasic MeasureSplit MeasureRestriction
  RadonMeasureUP RadonBorelRegularity RadonCompactApproximation ExtendedRealBounds
  MetricDensities SymmetricMultiIndices SymmetricIndexBounds SymmetricMonomialTuples
  ContinuousMultilinearUP ContinuousMultilinearSealed NormClassHigherUP NormHigherDifferentialUP
  NormHigherSymmetricFormUP PolynomialTaylor WhitneyModulusUP WhitneyExtension.
From Isakov1987 Require Import ApproximateJet CompactApproximateJet CompactDensityPoints UniformTaylorGoodSet
  PolynomialJet JetWhitneyCondition.

From Isakov1987 Require Import HolderApproximateJet HolderCompactWhitneyJet HolderWhitneyExtension.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolderFiniteJetExtension.
Variables (R : realType) (n m r : nat).
Local Notation E := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation LM := (@euclidean_lebesgue_is_measure R n).
Local Notation LR := (@euclidean_lebesgue_radon R n).
Local Notation Z i := (@ContinuousMultilinear.space R i E Y (N n) (N m) (hN n) (hN m)).
Local Notation ev i := (@ContinuousMultilinear.evaluation R i E Y (N n) (N m) (hN n) (hN m)).
Local Notation ZN i := (@ContinuousMultilinear.norm R i E Y (N n) (N m) (hN n) (hN m)).
Local Notation hZ i := (ContinuousMultilinear.laws i (hN n) (hN m)).
Local Notation M := (symmetric_multi_index n).
Variables (A : set X) (f : M -> E -> Y) (alpha : R).
Local Notation g := (@isakov_1_extended_coefficients R n m r A f).
Local Notation P := (@isakov_1_jet_polynomial R n m r g).

Theorem isakov_1987_theorem_2_holder_extension (epsilon : R) :
  measure_measurable L A -> (L A < +oo)%E -> 0 < alpha < 1 ->
  @isakov_1987_approximate_holder_remainder_jet R n m r A f alpha -> 0 < epsilon ->
  exists (K : set X) (u : E -> Y) (F : X -> Z r),
    compact K /\ K `<=` A /\ (L (A `\` K) < epsilon%:E)%E /\
    norm_class_higher (N n) (N m) (fun i => ev i) (fun i => ZN i) setT u r /\
    (forall x, has_norm_higher_differential (N n) (fun i => ev i) (fun i => ZN i) setT u r x (F x)) /\
    @isakov_2_holder_top_field R n (fun i => Z i) (fun i => ZN i) r F alpha /\
      forall x, K x -> forall i, (i <= r)%N ->
        exists z : Z i,
          has_norm_higher_differential (N n) (fun j => ev j) (fun j => ZN j) setT u i x z /\
          forall a : symmetric_indices n i,
            ev i [ffun j => tnth (symmetric_monomial_tuple (@coordinate_basis R n) a) j] z =
              f (symmetric_indices_unbound a) x.
Proof.
move=> measured_A finite_A alpha_range approx positive.
have [alpha0 _] := andP alpha_range.
have [K [J [delta [compact_K [K_A [loss [J0 [delta0 [jet_K modulus]]]]]]]]] :=
  isakov_1987_theorem_2_compact_holder_whitney_jet measured_A finite_A alpha0 approx positive.
have [u [F [smooth [actual [holder extension]]]]] :=
  @isakov_2_holder_whitney_extension R n Y (N m) (hN m) (fun i => Z i) (fun i => ev i) (fun i => ZN i)
    (fun i => hZ i) r K P alpha J delta alpha_range (ltW J0) delta0 jet_K modulus.
exists K,u,F; repeat (split; first assumption).
move=> x Kx i ir.
  have [z [diff form]] := extension x Kx i ir.
  exists z; split=> // a.
  have tuple_eq : [tuple [ffun j => tnth (symmetric_monomial_tuple (@coordinate_basis R n) a) j] h | h < i] =
      symmetric_monomial_tuple (@coordinate_basis R n) a.
    by apply: eq_from_tnth=> h; rewrite tnth_mktuple ffunE.
  pose j : 'I_r.+1 := @Ordinal r.+1 i (ltac:(by rewrite ltnS)).
  have at_x : polynomial_taylor_coefficient (P x) i x = @isakov_1_coefficient_form R n m g x i.
    exact: (@isakov_1_jet_polynomial_at_centre R n m r g x j).
  rewrite form tuple_eq at_x isakov_1_coefficient_form_tuple.
  by apply: isakov_1_extended_coefficients_agree; [rewrite symmetric_indices_unbound_degree|exact: K_A x Kx].
Qed.

Corollary isakov_1987_theorem_2_holder_agreement (epsilon : R) :
  measure_measurable L A -> (L A < +oo)%E -> 0 < alpha < 1 ->
  @isakov_1987_approximate_holder_remainder_jet R n m r A f alpha -> 0 < epsilon ->
  exists (K : set X) (u : E -> Y) (F : X -> Z r),
    compact K /\ K `<=` A /\ (L (A `\` K) < epsilon%:E)%E /\
    norm_class_higher (N n) (N m) (fun i => ev i) (fun i => ZN i) setT u r /\
    (forall x, has_norm_higher_differential (N n) (fun i => ev i) (fun i => ZN i) setT u r x (F x)) /\
    @isakov_2_holder_top_field R n (fun i => Z i) (fun i => ZN i) r F alpha /\
    forall x, K x -> u x = f (symmetric_multi_zero n) x.
Proof.
move=> measured_A finite_A alpha_range approx positive.
have [K [u [F [compact_K [included [error [smooth [actual [holder extension]]]]]]]]] :=
  isakov_1987_theorem_2_holder_extension measured_A finite_A alpha_range approx positive.
exists K,u,F; repeat (split; first assumption).
move=> x Kx.
have [z [[_ value] coordinates]] := extension x Kx 0%N (leq0n r).
pose a0 : symmetric_degree_indices n 0 := Sub (symmetric_multi_zero n)
  (introT eqP (@symmetric_multi_degree_zero n)).
pose a := symmetric_indices_bound a0.
have unbound : symmetric_indices_unbound a = symmetric_multi_zero n.
  exact: (congr1 val (symmetric_indices_boundK a0)).
have args : [ffun j : 'I_0 => tnth (symmetric_monomial_tuple (@coordinate_basis R n) a) j] =
    [ffun _ : 'I_0 => (0:E)].
  apply/ffunP=> j.
  by have impossible := ltn_ord j; rewrite ltn0 in impossible.
by move: (coordinates a); rewrite args value unbound.
Qed.

End HolderFiniteJetExtension.
