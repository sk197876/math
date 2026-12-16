(** Whitney (1934), §12, pp. 71–72. Bound the Taylor coefficients
    of each finite order on a compact part of the closed set.
    Finite-order extension supplies continuous coefficient fields. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric Hom ContinuousMultilinearUP
  ContinuousMultilinearNorm ContinuousMultilinearSealed ContinuousMultilinearSymmetricNorm
  PolynomialFunctions PolynomialTaylor SymmetricOperatorNorm NormHigherSymmetricFormUP
  NormHigherDifferentialUnique NormClassHigherFields NormCompactFunctionBound
  HomeomorphismUP InnerOwnNormTopology WhitneyModulusUP WhitneyExtension.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InfiniteExtensionCoefficientBounds.
Variables (R : realType) (m : nat).
Local Notation E := (R_n R m).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Variables (Y : lmodType R) (NY : Y -> R) (hNY : is_real_norm NY).
Local Notation Z i := (@ContinuousMultilinear.space R i E Y N NY hN hNY).
Local Notation ev i := (@ContinuousMultilinear.evaluation R i E Y N NY hN hNY).
Local Notation ZN i := (@ContinuousMultilinear.norm R i E Y N NY hN hNY).
Local Notation hZ i := (ContinuousMultilinear.laws i hN hNY).
Local Notation coefficient := (polynomial_taylor_coefficient (K:=R)).
Local Notation opnorm := (symmetric_operator_norm hN.1 NY).

Theorem whitney_12_compact_coefficient_bound (A K : set X) q (P : X -> PolynomialFunction E Y) :
  K `<=` A -> compact K -> is_whitney_jet_family NY q P A ->
  exists C : R, 0 < C /\ forall a j, K a -> (j <= q)%N ->
    (opnorm (coefficient (P a) j a) <= C%:E)%E.
Proof.
move=> sub_K compact_K jet.
have [f [f_smooth extends]] := federer_3_1_14 hNY (fun j => hZ j) jet.
have [D [diff_D continuous_D]] := norm_class_higher_fields hN hNY (fun j => hZ j) f_smooth.
have norm_compact : @compact (real_norm_metric_space hN) K.
  have image := continuous_compact
    (continuous_subspaceT (homeomorphism_continuous (inner_own_norm_homeomorphism IP))) compact_K.
  by rewrite image_id in image.
have bound_one (j : 'I_q.+1) : exists M : R, 0 < M /\ forall a, K a -> ZN j (D j a) <= M.
  exact: (@norm_class_zero_compact_bounded R E (Z j) N (ZN j) hN
    (continuous_multilinear_norm_is_norm hNY (hZ j)) setT K (D j)
    norm_compact (subsetT K) (continuous_D j (leq_ord j))).
have [B bounds] := choice bound_one.
pose C := 1 + \sum_j B j.
have sum0 : 0 <= \sum_j B j by apply: sumr_ge0=> j _; exact: ltW (bounds j).1.
exists C; split.
  apply: lt_le_trans ltr01 _.
  by rewrite /C -{1}(addr0 (1:R)) lerD2l.
move=> a j Ka jq.
have [z [diff_z z_value]] := extends a (sub_K a Ka) j jq.
have same := norm_higher_differential_unique hN hNY (fun l => hZ l) diff_z (diff_D j jq a I).
have coefficient_norm : opnorm (coefficient (P a) j a) = (ZN j (D j a))%:E.
  apply: (continuous_multilinear_symmetric_norm hN hNY (hZ j))=> t.
  rewrite -same z_value; congr (_ _).
  by apply: eq_from_tnth=> l; rewrite tnth_mktuple ffunE.
rewrite coefficient_norm lee_fin.
pose jj := Ordinal (n:=q.+1) jq.
apply: le_trans ((bounds jj).2 a Ka) _.
rewrite /C (bigD1 jj) //= (addrC (B jj)) addrA.
rewrite -{1}(add0r (B jj)) lerD2r.
apply: addr_ge0; first exact: ler01.
by apply: sumr_ge0=> l _; exact: ltW (bounds l).1.
Qed.

End InfiniteExtensionCoefficientBounds.
