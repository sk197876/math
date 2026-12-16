(** Menne (2010), 2.2, p. 374. The metric slope lies
    between the largest sheet operator norm and sqrt(Q)
    times that norm. The Hilbert seminorm is at most
    sqrt(m) sqrt(Q) times the slope, where m is the
    target dimension. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals constructive_ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates CoordinateProjection
  InnerNorm Hom HomInner HomInnerCoordinates HomSpaceTopology EuclideanHomOperator
  EuclideanHomCompositionBound EuclideanStiefelInnerSplitting EuclideanRectangularAdjoint
  EuclideanGramDifferentialAlgebra.
From Menne2010 Require Import MultiplePoints MatchingMetric AffineMultiplePoints
  AffineSheetNorm AffineMatchingSlope AffineMetricSlope.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section AffineOperatorComparison.
Variables (R : realType) (n m Q : nat).
Local Notation EX := (R_n R n).
Local Notation EY := (R_n R m).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation C := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm P).
Local Notation NY := (inner_norm C).
Variables (values : 'I_Q -> EY) (linear : 'I_Q -> Hom EX EY).
Local Notation f := (menne_affine_multiple_point values linear).
Local Notation slope := (menne_affine_metric_slope values linear).
Local Notation op := (@euclidean_operator_norm R n m).
Local Notation hilbert := (hom_norm P C (@coordinate_basisP R n)).

Definition menne_affine_max_operator_norm := \big[Num.max/0]_i op (linear i).

Local Lemma sqrt_sum_uniform_bound (w : 'I_Q -> R) b :
  0 <= b -> (forall i, 0 <= w i <= b) ->
  Num.sqrt (\sum_i (w i)^+2) <= Num.sqrt (Q%:R) * b.
Proof.
move=> nonnegative_b bound.
have compare : \sum_i (w i)^+2 <= \sum_(i : 'I_Q) b^+2.
  apply: ler_sum=> i _; have /andP [nonnegative_i upper_i] := bound i.
  exact: lerXn2r nonnegative_i nonnegative_b upper_i.
apply: le_trans (ler_wsqrtr compare) _.
rewrite sumr_const card_ord -[b^+2 *+ Q]mulr_natr [b^+2 * _]mulrC.
by rewrite sqrtrM ?ler0n // sqrtr_sqr ger0_norm.
Qed.

Theorem menne_affine_slope_operator_comparison (a : EX) :
  ((menne_affine_max_operator_norm)%:E <= slope a <=
    (Num.sqrt (Q%:R) * menne_affine_max_operator_norm)%:E)%E.
Proof.
pose maximum := menne_affine_max_operator_norm.
have maximum0 : 0 <= maximum := bigmax_ge_id _ _ _ _.
have below_max i : op (linear i) <= maximum := le_bigmax _ _ i.
apply/andP; split.
- have /andP [slope0 slope_bound] := menne_affine_metric_slope_hilbert_upper values linear a.
  have finite : slope a \is a fin_num.
    rewrite (ge0_fin_numE slope0); exact: le_lt_trans slope_bound (ltry _).
  pose L := fine (slope a).
  have eq_slope : L%:E = slope a := fineK finite.
  have L0 : 0 <= L by move: slope0; rewrite -eq_slope lee_fin.
  have bound_slope : (slope a <= L%:E)%E by rewrite eq_slope.
  have global := (menne_affine_metric_slope_bound values linear a L0).1 bound_slope.
  have local : exists r : R, 0 < r /\ forall v : EX, NX v < r ->
      menne_matching_distance (f (a+v)) (f a) <= L * NX v.
    exact: (menne_affine_lipschitz_bound_at values linear a L0).2 global.
  have direction := @menne_affine_direction_bound_at R n m Q values linear a L local.
  rewrite -eq_slope lee_fin /menne_affine_max_operator_norm.
  apply/bigmax_leP; split; first exact: L0.
  move=> i _.
  apply: (@hom_operator_norm_least R EX EY _ _ P C n _ (@coordinate_basisP R n)
    (linear i) L L0)=> v.
  apply: le_trans _ (direction v).
  rewrite /menne_affine_direction_length -[leLHS](ger0_norm (inner_norm_nonnegative C (linear i v)))
    -sqrtr_sqr; apply: ler_wsqrtr.
  rewrite (bigD1 i) //= lerDl.
  by apply: sumr_ge0=> j _; exact: sqr_ge0.
- have bound0 : 0 <= Num.sqrt (Q%:R) * maximum := mulr_ge0 (sqrtr_ge0 _) maximum0.
  apply: (menne_affine_metric_slope_bound values linear a bound0).2=> x y.
  apply: le_trans (menne_affine_matching_upper values linear x y) _.
  rewrite -mulrA /menne_affine_direction_length.
  apply: sqrt_sum_uniform_bound; first exact: mulr_ge0 maximum0 (inner_norm_nonnegative P _).
  move=> i; apply/andP; split; first exact: inner_norm_nonnegative.
  apply: le_trans (@hom_operator_norm_bound R EX EY _ _ P C n _ (@coordinate_basisP R n)
    (linear i) (x-y)) _.
  change (op (linear i) * NX (x-y) <= maximum * NX (x-y)).
  by apply: ler_wpM2r; [exact: inner_norm_nonnegative | exact: below_max].
Qed.

Local Lemma hilbert_coefficients (d e : nat) (L : Hom (R_n R d) (R_n R e)) :
  (hom_norm (@euclidean_inner_productP R d) (@euclidean_inner_productP R e)
    (@coordinate_basisP R d) L)^+2 =
    \sum_(i < d) \sum_(j < e) (L (@coordinate_basis R d i) j)^+2.
Proof.
rewrite /hom_norm inner_norm_sqr.
change (hom_inner (@euclidean_inner_productP R d) (@euclidean_inner_productP R e)
  (@coordinate_basisP R d) L L =
  \sum_(i < d) \sum_(j < e) (L (@coordinate_basis R d i) j)^+2).
rewrite (hom_inner_orthonormal_sum _ _ _ (@coordinate_basisP R d)
  (@euclidean_coordinate_orthonormal_family R d)).
by apply: eq_bigr=> i _; rewrite /euclidean_inner_product; apply: eq_bigr=> j _; rewrite expr2.
Qed.

Local Lemma hilbert_target_dimension_bound (L : Hom EX EY) :
  hilbert L <= Num.sqrt (m%:R) * op L.
Proof.
pose adjoint := euclidean_rectangular_adjoint L.
have same : hilbert L = hom_norm C P (@coordinate_basisP R m) adjoint.
  apply: inner_norm_value; first exact: inner_norm_nonnegative.
  change ((hom_norm C P (@coordinate_basisP R m) adjoint)^+2 =
    hom_inner P C (@coordinate_basisP R n) L L).
  have square_L : hom_inner P C (@coordinate_basisP R n) L L = (hilbert L)^+2.
    by rewrite /hom_norm inner_norm_sqr.
  rewrite square_L !hilbert_coefficients [RHS]exchange_big.
  apply: eq_bigr=> j _; apply: eq_bigr=> i _.
  have h := euclidean_rectangular_adjoint_pairing L
    (@coordinate_basis R n i) (@coordinate_basis R m j).
  by rewrite euclidean_inner_symmetric !euclidean_inner_basis in h; rewrite h.
rewrite same -euclidean_hilbert_hom_normE.
apply: le_trans (euclidean_hilbert_le_dimension_operator_norm adjoint) _.
apply: ler_wpM2l; first exact: sqrtr_ge0.
exact: euclidean_adjoint_operator_bound L.
Qed.

Theorem menne_affine_hilbert_slope_comparison (a : EX) :
  ((menne_affine_seminorm linear)%:E <=
    (Num.sqrt (m%:R) * Num.sqrt (Q%:R))%:E * slope a)%E.
Proof.
have /andP [slope0 slope_bound] := menne_affine_metric_slope_hilbert_upper values linear a.
have finite : slope a \is a fin_num.
  rewrite (ge0_fin_numE slope0); exact: le_lt_trans slope_bound (ltry _).
pose L := fine (slope a).
have eq_slope : L%:E = slope a := fineK finite.
have L0 : 0 <= L by move: slope0; rewrite -eq_slope lee_fin.
have /andP [max_slope _] := menne_affine_slope_operator_comparison a.
have max_bound : menne_affine_max_operator_norm <= L by move: max_slope; rewrite -eq_slope lee_fin.
have coeff : (Num.sqrt (m%:R) * Num.sqrt (Q%:R)) * L =
    Num.sqrt (Q%:R) * (Num.sqrt (m%:R) * L) by ring.
rewrite -eq_slope -EFinM lee_fin coeff /menne_affine_seminorm.
apply: sqrt_sum_uniform_bound; first exact: mulr_ge0 (sqrtr_ge0 _) L0.
move=> i; apply/andP; split; first exact: inner_norm_nonnegative.
apply: le_trans (hilbert_target_dimension_bound (linear i)) _.
have op_le : op (linear i) <= L := le_trans (le_bigmax _ _ i) max_bound.
have root_nonnegative : 0 <= Num.sqrt (m%:R : R) := sqrtr_ge0 _.
exact (ler_wpM2l root_nonnegative op_le).
Qed.

End AffineOperatorComparison.
